import Kalai.Realization
import Kalai.Geometric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Polytope realizations, polarity and Cartesian products. -/
noncomputable section
open Module Finset
open scoped Classical
namespace Kalai.Grading.Realization

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ} {g : Grading L r}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (h : g.Realization E)

def dual : g.dual.Realization (Module.Dual ℝ E) where
  vec x := h.form (OrderDual.ofDual x)
  form y := Module.Dual.eval ℝ E (h.vec (OrderDual.ofDual y))
  nn x y := h.nn (OrderDual.ofDual y) (OrderDual.ofDual x)
  zero x y := h.zero (OrderDual.ofDual y) (OrderDual.ofDual x)
  dim := by rw [Subspace.dual_finrank_eq,h.dim]

end Kalai.Grading.Realization

namespace Kalai.Exposed
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (v : ι → E) [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]

def realization {r : ℕ} (hr : rank v ⊤ = r) :
    (grading v hr).Realization ↥(space v ⊤) := by
  choose f nn zero using fun X : Face v => X.property
  let w (i : ι) : ↥(space v ⊤) := ⟨v i,mem_space v (X:=⊤) (Set.mem_univ _)⟩
  refine { vec := fun x => ∑ i ∈ x.val.toFinset, w i
           form := fun y => (f y).domRestrict _
           nn := ?_,zero := ?_,dim := hr }
  · intro x y
    rw [map_sum]
    exact sum_nonneg fun i _ => nn y i
  · intro x y
    rw [map_sum]
    change (∑ i ∈ x.val.toFinset,f y (v i))=0 ↔ _
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => nn y i)]
    simp only [Set.mem_toFinset,← zero]
    exact ⟨fun h _ e => h _ e,fun h _ e => h e⟩
end Kalai.Exposed
