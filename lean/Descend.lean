import Sides
import Recovery
import Lift
import FlagReduction
import Selected

/-! A group of incidences in the original seven-polytope. The density
test uses an upper bound on all projected sides so the selection can be
defined before the projection is chosen. -/
noncomputable section
open scoped Classical
open Finset Module Kalai SixFlags.Sweep
namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 8} (r : g.Realization E)

def eligible (z : Submodule ℝ E) :=
  (layer g 3).filter (fun b => z ≤ plane r b ∧ z ∈ linesAt r b)

def denseRow (z : Submodule ℝ E) (T : L) : Prop :=
  3*((under g 3 T).card + 3*(badFacets r z T).card) ≤ 4*(kept r z T).card

def rowCount (z : Submodule ℝ E) (T : L) :=
  if denseRow r z T then (kept r z T).card else 0

def groupSize (z : Submodule ℝ E) (A : Finset L) := (eligible r z).card + A.card
def groupCount (z : Submodule ℝ E) (A : Finset L) := ∑ T ∈ A, rowCount r z T

omit [FiniteDimensional ℝ E] in
theorem rowBound (T : L) (z : Submodule ℝ E) :
    (under g 3 T).card ≤ rowCount r z T +
      4*((under g 3 T).card - (kept r z T).card) + 9*(badFacets r z T).card := by
  unfold rowCount denseRow
  split <;> omega

theorem oneGroup (p : SixFlags.PolygonInequality) (z : Submodule ℝ E)
    (A : Finset L) (ha : ∀ T ∈ A, g.rk T = 4 ∧ z ≤ plane r T) (rz : finrank ℝ z = 1) :
    groupCount r z A ≤ Six.constant * (Fintype.card L - 1) ∧
    groupCount r z A ^ 5 ≤ 4784128 * groupSize r z A ^ 6 := by
  let B := eligible r z
  let X := A.filter (denseRow r z)
  have cnt : groupCount r z A = ∑ T ∈ X, (kept r z T).card := by
    simp only [X,groupCount,rowCount,sum_filter]
  have row (T : L) : down B (fun t b => b ≤ t) T = kept r z T := by
    ext b
    simp only [B,eligible,down,kept,under,mem_filter]
    tauto
  rcases B.eq_empty_or_nonempty with emp|⟨b,hb⟩
  · simp only [cnt,← row,emp,down,filter_empty,card_empty,sum_const_zero,zero_pow
      (by decide : (5 : ℕ) ≠ 0),Nat.zero_le,and_self]
  obtain ⟨a,c,he⟩ := lineWitness r b z (mem_filter.mp hb).2.2
  let P := project r z rz a c he
  let U := univ.filter (fun y : P.Q => P.lift y ∈ X)
  let V := univ.filter (fun x : P.Q => P.lift x ∈ B)
  let R : P.Q → P.Q → Prop := fun y x => x ≤ y
  have ux (y) (hy : y ∈ U) := mem_filter.mp (show P.lift y ∈ X from (mem_filter.mp hy).2)
  have hU (y) (hy : y ∈ U) : P.grading.rk y = 3 := by
    obtain ⟨rt,zt⟩ := ha _ (ux y hy).1
    rw [P.rank,ite_eq_left zt] at rt
    omega
  have hV (x) (hx : x ∈ V) : P.grading.rk x = 2 := by
    obtain ⟨hb,zb,_⟩ := mem_filter.mp (show P.lift x ∈ B from (mem_filter.mp hx).2)
    have rb := mem_layer.mp hb
    rw [P.rank,ite_eq_left zb] at rb
    omega
  have degree (y : P.Q) : (down V R y).card = (kept r z (P.lift y)).card := by
    rw [← row]
    apply card_bij (fun x _ => P.lift x)
    · intro x hx
      obtain ⟨hx,xy⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,P.lift.monotone xy⟩
    · exact fun _ _ _ _ h => P.lift.injective h
    · intro u hu
      obtain ⟨hu,uy⟩ := mem_filter.mp hu
      obtain ⟨x,ex⟩ := P.descend u (mem_filter.mp hu).2.1
      subst u
      exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,P.lift.le_iff_le.mp uy⟩,rfl⟩
  have dense (y) (hy : y ∈ U) : 3*(under P.grading 2 y).card ≤ 4*(down V R y).card := by
    rw [degree]
    exact (Nat.mul_le_mul_left 3 (projectedSides P y (hU y hy) (ha _ (ux y hy).1).2)).trans
      (ux y hy).2
  have total : (edgeSet U V R).card = groupCount r z A := by
    rw [cnt]
    have split : (edgeSet U V R).card = ∑ y ∈ U, (down V R y).card := by
      simp only [edgeSet,down,card_filter,sum_product]
    rw [split]
    apply sum_bij (fun y _ => P.lift y)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ e => P.lift.injective e
    · intro T ht
      obtain ⟨y,ey⟩ := P.descend T (ha _ (mem_filter.mp ht).1).2
      subst T
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
    · exact fun y _ => degree y
  have su : U.card ≤ A.card := card_le_card_of_injOn P.lift (fun y h => (ux y h).1)
      P.lift.injective.injOn
  have sv : V.card ≤ B.card := card_le_card_of_injOn P.lift
      (fun x h => (mem_filter.mp h).2) P.lift.injective.injOn
  have ord : ∀ x b, R x b → b ≤ x := fun _ _ h => h
  rw [← total]
  exact ⟨(sixCap P.real p U V R hU hV ord).trans (Nat.mul_le_mul_left _ P.size),
    (selectedSides P.real U V R hU hV ord dense).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add sv su) 6))⟩

end Seven
