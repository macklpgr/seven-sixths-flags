import Intersections
import Corners

noncomputable section
open scoped Classical
open Finset Kalai

namespace Seven

/-- Lemma 2. The only conditions on the selection are incidence
and the fraction of sides selected on each polygon. -/
theorem selectedSides {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {g : Grading L 7} (r : g.Realization E)
    (A B : Finset L) (R : L → L → Prop)
    (hA : ∀ x ∈ A, g.rk x = 3) (hB : ∀ a ∈ B, g.rk a = 2)
    (ord : ∀ x a, R x a → a ≤ x)
    (dense : ∀ x ∈ A, 3*(under g 2 x).card ≤ 4*(down B R x).card) :
    (edgeSet A B R).card ^ 5 ≤ 4784128*(B.card+A.card)^6 :=
  lemmaTwo r A B R hA hB ord (sectionEstimate r A B R hA hB ord dense)

end Seven
