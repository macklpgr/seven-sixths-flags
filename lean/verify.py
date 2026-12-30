"""Compile the full import closure into a new directory and replay it."""
import os
import pathlib
import re
import subprocess
import tempfile

here = pathlib.Path(__file__).resolve().parent
approved = {"propext", "Classical.choice", "Quot.sound"}


def sources():
    order = {}
    def visit(name):
        if name in order or name.split(".")[0] in {"Lean", "Std", "Init", "Mathlib", "Batteries", "Aesop", "Qq"}:
            return
        path = here / (name.replace(".", "/") + ".lean")
        code = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", code):
            raise RuntimeError(f"Review {name}")
        for dep in re.findall(r"^(?:(?:public|meta) )*import (?:all )?([\w.]+)", code, re.M):
            visit(dep)
        order[name] = path
    visit("Audit")
    return order


def check_reports(output):
    expected = re.findall(r"^#print axioms ([\w.]+)$", (here / "Audit.lean").read_text(), re.M)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    if [name for name, _ in reports] != expected or not expected:
        raise RuntimeError("Unexpected or missing declaration report")
    for name, axioms in reports:
        if not set(axioms.split(", ")) <= approved:
            raise RuntimeError(f"Unexpected dependencies of {name}")
    print(f"Checked {len(expected)} axiom reports.", flush=True)


def verify():
    packages = here / ".lake/packages"
    if not (packages / "mathlib/.lake/build/lib/lean").is_dir():
        raise SystemExit("In the lean directory, run lake exe cache get first.")
    modules = sources()
    with tempfile.TemporaryDirectory(dir=here) as work:
        paths = [work] + [str(d/".lake/build/lib/lean") for d in sorted(packages.iterdir())]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")

        def run(*args, capture=False):
            result = subprocess.run(args, cwd=here, env=env, check=True, text=True,
                                    stdout=subprocess.PIPE if capture else None)
            return result.stdout

        run("lean", "--version")
        for name, src in modules.items():
            out = pathlib.Path(work) / src.relative_to(here).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            print("Building", name, flush=True)
            audit = run("lean", "-j1", "-R", here, "-o", out, src, capture=name=="Audit")
        print(f"Built {len(modules)} modules from source.")
        print(audit)
        check_reports(audit)
        # Module prefixes cover every compiled file, including the vendored libraries.
        roots = sorted({m.split(".")[0] for m in modules})
        run("leanchecker", "-v", *roots)
        print("Kernel replay passed")


if __name__ == "__main__":
    verify()
