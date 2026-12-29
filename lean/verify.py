"""Compile the modules from source in a fresh directory, then replay their proofs."""
import os
import pathlib
import re
import subprocess
import tempfile

here = pathlib.Path(__file__).resolve().parent
modules = (
    "Kalai/Exposed Kalai/Extremes Kalai/Finite Kalai/Diamond Kalai/Realization "
    "Kalai/Geometric Kalai/RealSupport extremal/Cone Geometry Walk Count Peel "
    "Lower Main Group Section Final Audit"
).split()
if __name__ == "__main__":
    packages = here / ".lake/packages"
    if not (packages / "mathlib/.lake/build/lib/lean").is_dir():
        raise SystemExit("In the lean directory, run lake exe cache get first.")
    with tempfile.TemporaryDirectory(dir=here) as work:
        paths = [work] + [str(d/".lake/build/lib/lean") for d in sorted(packages.iterdir())]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
        def run(*args, capture=False):
            result = subprocess.run(args, cwd=here, env=env, check=True, text=True,
                                    stdout=subprocess.PIPE if capture else None)
            return result.stdout
        run("lean", "--version")
        for name in modules:
            src = here / (name + ".lean")
            if re.search(r"\b(sorry|admit|axiom|native_decide)\b", src.read_text()):
                raise RuntimeError(str(src))
            out = pathlib.Path(work) / (name + ".olean")
            out.parent.mkdir(exist_ok=True)
            print("Building", name, flush=True)
            audit = run("lean", "-j1", "-R", here, "-o", out, src, capture=name=="Audit")
        print(audit)
        expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
        if audit.count(expected) != 13 or audit.count("depends on axioms:") != 13:
            raise RuntimeError("Unexpected axiom report")
        run("leanchecker", "-v", "Kalai", "extremal", *modules[8:])
        print("Kernel replay passed")
