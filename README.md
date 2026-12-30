# A seven-sixths bound for flags of seven-polytopes

Mack Grenfell · 29 December 2026

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Standalone source archive](https://github.com/macklpgr/seven-sixths-flags/releases/download/v1.1.0/source.zip)

Let $N$ count the nonempty faces of a convex seven-polytope, including the polytope itself. A complete flag is a nested chain of faces of dimensions zero through six. Write $F$ for the number of complete flags and $f_{23}$ for the number of incident pairs of a polygon and a three-face.

**Theorem.** For every convex seven-polytope, $f_{23}=O(N^{7/6})$ and $F=O(N^{7/6})$. The constants are absolute.

The [earlier bound](https://github.com/macklpgr/flags-and-faces/blob/v1.1.0/paper/main.pdf) had exponent 4/3. [Bárány’s linear question](https://gilkalai.wordpress.com/wp-content/uploads/2017/05/imre.pdf#page=8) remains open in dimension seven. A [separate argument](https://github.com/macklpgr/flags-dimension-seven) gives a linear bound when every facet is simple.

[OnlyTheorems](https://onlytheorems.com/paper/seven-sixths-flags) · [Paper guide](https://mackgrenfell.com/maths/papers/seven-sixths-flags) · [First edition on Hexagon](https://hexagonmath.org/2612.11463v1)

## Proof

Four-step walks in the incidence graph have bounded multiplicity once the last step leaves a specified linear space. This controls incidences off a partitioning hypersurface. On the hypersurface, tangent hyperplanes identify groups that project to six-polytopes. A count inside four-dimensional sections bounds how often a pair of edges can contribute across these sections.

In a group with $j$ selected incidences on $M$ distinct edges and polygons, this gives $j^5 \\le 4{,}784{,}128 M^6$. The six-dimensional theorem gives $j\\le C_6 N$ separately. Multiplying before summing sixth roots gives the exponent 7/6 because the sum of the group sizes $M$ is linear in $N$.

## Reproduce the finite checks

Run from the repository root with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -B check/checks.py
```

Compare with [the recorded output](check/output.txt). The program constructs products of a polygon and a four-simplex. It uses exact integer row operations on homogeneous spans to count escaping walks and check the section estimates, both with all sides selected and with some sides omitted. It also projects prisms through a vertex, through an exterior point and along a direction at infinity. One example has a projected side whose full lift is only an edge. The examples test the calculations. The general bound is proved in the paper.

## Lean verification

This development branch checks the same argument against [flags-and-faces v1.2.0](https://github.com/macklpgr/flags-and-faces/releases/tag/v1.2.0). The PDF and release links above belong to [the published edition](https://github.com/macklpgr/seven-sixths-flags/tree/v1.1.0), which used the earlier dependency. The exponent and the missing inequality have not changed.

[Seven.convexSevenOfFive](lean/Polytope.lean) takes the ordinary convex hull statement [SixFlags.FivePolygons](lean/Six/Homogeneous.lean). The imported theorem `SixFlags.Cubic.configuration_iff` proves the equivalence to the homogeneous version. Both the ordinary and the homogeneous theorems here use $C_6=10^{17}$.

[Seven.convexSeven](lean/Polytope.lean) starts with a finite convex hull of affine dimension seven in a finite-dimensional real normed space. It proves

$$ f_{23}^6 \le K N^7 \qquad\text{and}\qquad F^6 \le K N^7, $$

where $K$ is `Seven.boundConstant (64^4)`. The ambient dimension can exceed seven. The definition of $N$ includes the whole polytope and excludes the empty face.

**One mathematical hypothesis remains.** [SixFlags.Cubic.ConfigurationBound](lean/Six/Exposure.lean) says that every finite configuration of exposed vertices at height one spanning six linear dimensions has at most four times as many exposed rank-three faces as rank-two faces. In affine terms this is $f_2\le 4f_1$ for five-polytopes. The [written proof](https://github.com/macklpgr/flags-and-faces/blob/v1.1.0/paper/main.pdf) is the all-polygons case of Theorem 3. The formal proof uses the inequality both for the edge figures and in the six-dimensional theorem.

The [first version](https://github.com/macklpgr/seven-sixths-flags/releases/tag/v1.0.0) ended at the counting hypotheses of [Seven.sevenSixths](lean/Final.lean). Version 1.1.0 constructs the data and proves those hypotheses.

- [Seven.partitionFour](lean/Polytope.lean) derives a polynomial partition from Borsuk–Ulam. [Seven.partition](lean/Partition.lean) charges the exceptional incidences and chooses a line for each three-face, including at singular zeros.
- [Seven.recovery](lean/Recovery.lean) bounds the losses when recovering a line from two sides. [Seven.project](lean/Lift.lean) and [Seven.projectedSides](lean/Sides.lean) construct and count the projection.
- [Seven.selectedSides](lean/Selected.lean) proves the section estimate and the fifth-power bound for polygons with at least three quarters of their sides selected. [Seven.oneGroup](lean/Descend.lean) combines that bound with the six-dimensional cap.
- [Seven.flagReduction](lean/FlagReduction.lean) passes from incidences to flags. [Seven.realized](lean/Polytope.lean) combines the counts, and [Seven.toPolytope](lean/Intrinsic.lean) transfers the result to ordinary convex hulls.

### Reproduce the proof check

With Lean 4.37.1, Lake and Python 3 installed, run

```sh
cd lean
lake exe cache get
python3 -B verify.py
```

The [manifest](lean/lake-manifest.json) pins Mathlib. The script compiles the 90 modules in the import closure into a fresh directory, prints definitions and statements, checks 47 axiom reports and then runs `leanchecker` on the rebuilt modules. The [recorded output](lean/audit-output.txt) separates the axiom reports from kernel replay. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The five-dimensional inequality is an explicit argument of the theorem.

The modules in `lean/Kalai`, `lean/Five`, `lean/Six`, `lean/geometry` and `lean/extremal` come from [flags-and-faces at 268acd8](https://github.com/macklpgr/flags-and-faces/tree/268acd812f71c81277f132ec465f9571812d65b7/lean) under the MIT licence. The [Tau Ceti contributors’ proof of Borsuk–Ulam](lean/TauCeti/README.md) is adapted from revision `3b8e3a1` under [Apache 2.0](lean/TauCeti/LICENSE).

## Authorship and review

OpenAI Codex, directed by Mack Grenfell, developed the mathematics, wrote the paper and ran the checks. Three additional Codex agents independently reviewed the argument in the source notes. A further Codex review covered the revised reduction. No person has checked the proofs. This preprint has not been peer reviewed. Please open an issue if you find a mistake or an earlier result.

Except for the Tau Ceti files, the [code](LICENSE) is available under the MIT licence and the [paper](paper/LICENSE) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
