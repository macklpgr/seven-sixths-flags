# A seven-sixths bound for flags of seven-polytopes

Mack Grenfell · 29 December 2026

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Standalone source archive](https://github.com/macklpgr/seven-sixths-flags/releases/download/v1.0.0/source.zip)

Let $N$ count the nonempty faces of a convex seven-polytope, including the polytope itself. A complete flag is a nested chain of faces of dimensions zero through six. Write $F$ for the number of complete flags and $f_{23}$ for the number of incident pairs of a polygon and a three-face.

**Theorem.** For every convex seven-polytope, $f_{23}=O(N^{7/6})$ and $F=O(N^{7/6})$. The constants are absolute.

The [earlier bound](https://github.com/macklpgr/flags-and-faces/blob/v1.1.0/paper/main.pdf) had exponent 4/3. [Bárány’s linear question](https://gilkalai.wordpress.com/wp-content/uploads/2017/05/imre.pdf#page=8) remains open in dimension seven. A [separate argument](https://github.com/macklpgr/flags-dimension-seven) gives a linear bound when every facet is simple.

## Proof

Four-step walks in the incidence graph have bounded multiplicity once the last step leaves a specified linear space. This controls incidences off a partitioning hypersurface. On the hypersurface, tangent hyperplanes identify groups that project to six-polytopes. A count inside four-dimensional sections bounds how often a pair of edges can contribute across these sections.

In a group with $j$ selected incidences on $M$ distinct edges and polygons, this gives $j^5 \\le 4{,}784{,}128 M^6$. The six-dimensional theorem gives $j\\le C_6 N$ separately. Multiplying before summing sixth roots gives the exponent 7/6 because the sum of the group sizes $M$ is linear in $N$.

## Reproduce the finite checks

Run from the repository root with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -B check/checks.py
```

Compare with [the recorded output](check/output.txt). The program constructs products of a polygon and a four-simplex. It uses exact integer row operations on homogeneous spans to count escaping walks and check the section estimates, both with all sides selected and with some sides omitted. The examples test the calculations. The general bound is proved in the paper.

## Partial Lean verification

The [audit output](lean/audit-output.txt) records the main declarations, thirteen axiom reports and the kernel replay. With Lean 4.37.1, Lake and Python installed, run

```sh
cd lean
lake exe cache get
python3 -B verify.py
```

The script builds all 18 modules in a fresh directory and runs leanchecker. The [manifest](lean/lake-manifest.json) pins Mathlib. The Kalai modules and extremal/Cone.lean are included from [flags-and-faces](https://github.com/macklpgr/flags-and-faces/tree/e3f4c868ffda933abaf38ad426de3c35ace6011e/lean) under the MIT licence.

- [Seven.both and Seven.points](lean/Main.lean) prove the four-step bound in a real realization of a graded lattice and instantiate it for exposed faces of finite homogeneous point sets in an open halfspace.
- [Seven.packed and Seven.charge](lean/Section.lean) check the multiplicity argument for fixed edges and the summation over second edges. The latter takes the planar section estimate as a hypothesis.
- [Seven.sectionPower and Seven.sevenSixths](lean/Final.lean) verify the arithmetic given explicit counting hypotheses. [Group.lean](lean/Group.lean) also contains an intermediate 6/5 estimate.

The partition, choice of tangent hyperplanes, recovery and projection, planar estimates, lower-dimensional inputs and construction of the counting data for a polytope remain outside this formalization. The complete seven-dimensional theorem has no end-to-end Lean verification here.

## Authorship and review

OpenAI Codex, directed by Mack Grenfell, developed the mathematics, wrote the paper and ran the checks. Three additional Codex agents independently reviewed the argument in the source notes. No person has checked the proofs. This preprint has not been peer reviewed. Please open an issue if you find a mistake or an earlier result.

The [code](LICENSE) is available under the MIT licence and the [paper](paper/LICENSE) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
