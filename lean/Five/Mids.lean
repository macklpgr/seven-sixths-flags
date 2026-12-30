import Five.Sparse
import Kalai.RealSupport

/-! Middle elements in diamond intervals of a rank-six lattice. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace Barany

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}

def mids (a b : L) := univ.filter (fun x => a < x ∧ x < b)

omit [BoundedOrder L] in
@[simp] theorem mid_iff {a b x : L} : x ∈ mids a b ↔ a < x ∧ x < b := by
  simp [mids]

theorem mid_count {a b : L} (hab : a ≤ b) (hr : g.rk b = g.rk a + 2) :
    (mids a b).card = 2 := by
  obtain ⟨x,y,ne,e⟩ := g.diamond hab hr
  refine card_eq_two.mpr ⟨x,y,ne,?_⟩
  ext z
  rw [mid_iff,← Set.mem_Ioo,e]
  simp

theorem mid_rank {a b x : L} (h : x ∈ mids a b)
    (hr : g.rk b = g.rk a + 2) : g.rk x = g.rk a + 1 := by
  have l := g.strict (mid_iff.mp h).1
  have u := g.strict (mid_iff.mp h).2
  omega

theorem mid_join {a b x y : L} (hx : x ∈ mids a b) (hy : y ∈ mids a b)
    (ne : x ≠ y) (hr : g.rk b = g.rk a + 2) : x ⊔ y = b := by
  have rx := mid_rank hx hr
  have ry := mid_rank hy hr
  have h : x < x ⊔ y := le_sup_left.lt_of_not_ge
    (fun e => ne (g.eq_rank (le_sup_right.trans e) (ry.trans rx.symm)).symm)
  exact g.cover h (sup_le (mid_iff.mp hx).2.le (mid_iff.mp hy).2.le) (by omega)
end Barany
