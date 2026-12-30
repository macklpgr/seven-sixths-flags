import DualMarks
import Projection

/-! Sides with a rank-two lift lie between two bad facets.
The order embedding of full lifts is essential here. -/
noncomputable section
open scoped Classical
open Finset Module Kalai SixFlags.Sweep
open Barany (mids mid_iff)
namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 8} {r : g.Realization E} {z : Submodule ℝ E}

theorem projectedSides (P : Projection r z) (Y : P.Q) (ry : P.grading.rk Y = 3)
    (hy : z ≤ plane r (P.lift Y)) :
    (under P.grading 2 Y).card ≤
      (under g 3 (P.lift Y)).card + 3*(badFacets r z (P.lift Y)).card := by
  let T := P.lift Y
  have rt : g.rk T = 4 := by unfold T; rw [P.rank,ry,ite_eq_left hy]
  let S := (under P.grading 2 Y).image P.lift
  have spec (e) (he : e ∈ S) :
      e ≤ T ∧ (g.rk e = 3 ∨ (g.rk e = 2 ∧ mids e T ⊆ badFacets r z T)) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨rx,xy⟩ := mem_under.mp hx
    refine ⟨P.lift.monotone xy,?_⟩
    by_cases h : z ≤ plane r (P.lift x)
    · left; rw [P.rank,rx,ite_eq_left h]
    have ex : g.rk (P.lift x) = 2 := by rw [P.rank,rx,ite_eq_right h]
    refine .inr ⟨ex,?_⟩
    intro b hb
    obtain ⟨xb,bt⟩ := mid_iff.mp hb
    have := g.strict xb
    have := g.strict bt
    have rb : g.rk b = 3 := by omega
    refine mem_filter.mpr ⟨mem_under.mpr ⟨rb,bt.le⟩,?_⟩
    intro zb
    obtain ⟨a,ea⟩ := P.descend b zb
    have ra := P.rank a
    rw [ea,ite_eq_left zb,rb] at ra
    have lt : x < a := P.lift.lt_iff_lt.mp (ea.symm ▸ xb)
    have := P.grading.strict lt
    omega
  let D := S.filter (fun e => g.rk e = 2)
  have sub : D ⊆ under g 2 T := fun e he =>
    mem_under.mpr ⟨(mem_filter.mp he).2,(spec _ (mem_filter.mp he).1).1⟩
  have bad := edgeLimit r rt (badFacets r z T) (filter_subset _ _) D sub
    (fun e he => ((spec _ (mem_filter.mp he).1).2.resolve_left
      (by rw [(mem_filter.mp he).2]; decide)).2)
  have cover : S ⊆ under g 3 T ∪ D := by
    intro e he
    rcases spec e he with ⟨et,h|h⟩
    · exact mem_union_left _ (mem_under.mpr ⟨h,et⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,h.1⟩)
  have q := (card_le_card cover).trans (card_union_le _ _)
  rw [show S.card = _ from card_image_of_injective _ P.lift.injective] at q
  exact q.trans (Nat.add_le_add_left bad _)

end Seven
