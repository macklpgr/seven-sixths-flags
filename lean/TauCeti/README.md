# Borsuk–Ulam and Tucker’s lemma

Copyright © 2026 The Tau Ceti contributors. The code in this directory is distributed under the [Apache License 2.0](LICENSE).

These three modules come from [Tau Ceti, revision `3b8e3a1a5e2eba91c26ce3194549ead045dc29af`](https://github.com/TauCetiProject/TauCeti/tree/3b8e3a1a5e2eba91c26ce3194549ead045dc29af). The original uses Lean 4.38.0-rc2. This copy targets Lean 4.37.1 and the Mathlib revision pinned in [the manifest](../lake-manifest.json).

* [Flag.lean](Combinatorics/Tucker/Flag.lean) includes the single lemma `even_card_of_subset_pair` from the same revision of [Data/Finset/Card.lean](https://github.com/TauCetiProject/TauCeti/blob/3b8e3a1a5e2eba91c26ce3194549ead045dc29af/TauCeti/Data/Finset/Card.lean). Local proofs count incidences in both orders and compare the parity of a sum with the number of odd terms.
* [Lattice.lean](Combinatorics/Tucker/Lattice.lean) is unchanged.
* [BorsukUlam.lean](Topology/BorsukUlam.lean) writes the antipodal map explicitly. The proof of compactness uses the coordinate bound on the cross-polytope, avoiding dependencies on volume and gauge theory.

[Topology.lean](../Topology.lean) applies `TauCeti.borsuk_ulam` to a continuous odd map. The coincidence of its values at antipodal points gives a zero.
