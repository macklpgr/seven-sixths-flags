import Geometry
noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module
namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {g : Grading L d} (r : g.Realization E)

def options (C : Finset L) (x z : L) :=
  C.filter (fun a => a ≤ x ∧ plane r x ⊓ plane r z ≤ plane r a)

theorem few (C : Finset L) (x z : L) {k : ℕ} (hc : ∀ i ∈ C, g.rk i = k)
    (rx : g.rk x = k+1) (rz : g.rk z = k+1)
    (dim : finrank ℝ (plane r x ⊔ plane r z : Submodule ℝ E) ≤ k+3) :
    (options r C x z).card ≤ 2 := by
  apply atMostTwo r _ (plane r x ⊓ plane r z) (plane r x) inf_le_left _ k
  · exact fun i hi => hc i (mem_filter.mp hi).1
  · exact fun i hi => on_plane r (mem_filter.mp hi).2.1
  · exact fun i hi => le_trans (mem_filter.mp hi).2.2 (plane_zero r le_rfl)
  · have h := finrank_sup_add_finrank_inf_eq (plane r x) (plane r z)
    rw [plane_rank,plane_rank,rx,rz] at h
    rw [plane_rank,rx]
    omega

theorem decode {x y z a b : L} {k : ℕ}
    (rx : g.rk x = k+1) (ry : g.rk y = k+1) (rz : g.rk z = k+1)
    (ra : g.rk a = k) (rb : g.rk b = k)
    (ax : a ≤ x) (ay : a ≤ y) (by' : b ≤ y) (bz : b ≤ z)
    (n : x ≠ y) (m : a ≠ b) (escape : ¬plane r z ≤ plane r x ⊔ plane r y) :
    finrank ℝ (plane r x ⊔ plane r z : Submodule ℝ E) = k+3 ∧
    plane r x ⊓ plane r z = plane r a ⊓ plane r b := by
  have h := step_rank r rx ry ra ax ay n
  have j : plane r x ⊔ plane r y < plane r x ⊔ plane r z := by
    have sy := span_two r ry ra rb ay by' m
    refine (sup_le le_sup_left ?_).lt_of_not_ge (fun l => escape (le_sup_right.trans l))
    rw [← sy]
    exact sup_le ((plane_le r ax).trans le_sup_left) ((plane_le r bz).trans le_sup_right)
  have t := finrank_lt_finrank_of_lt j
  have u := finrank_sup_add_finrank_inf_eq (plane r x) (plane r z)
  have v := finrank_sup_add_finrank_inf_eq (plane r a) (plane r b)
  rw [plane_rank,plane_rank,rx,rz] at u
  rw [span_two r ry ra rb ay by' m,plane_rank,plane_rank,plane_rank,ry,ra,rb] at v
  have l := inf_le_inf (plane_le r ax) (plane_le r bz)
  have w := finrank_mono l
  exact ⟨by omega, (eq_of_le_of_finrank_le l (by omega)).symm⟩

theorem unique_mid {x y a b : L} {k : ℕ}
    (rx : g.rk x = k+1) (ry : g.rk y = k+1) (ra : g.rk a = k) (rb : g.rk b = k)
    (ax : a ≤ x) (ay : a ≤ y) (bx : b ≤ x) (by' : b ≤ y) (m : a ≠ b) :
    x = y := by
  have le : a ⊔ b ≤ x := sup_le ax bx
  have s : a < a ⊔ b := le_sup_left.lt_of_not_ge
    (fun p => peer (rb.trans ra.symm) m.symm (le_sup_right.trans p))
  have := g.strict s
  have := g.strict.monotone le
  exact (g.eq_rank le (by omega)).symm.trans (g.eq_rank (sup_le ay by') (by omega))

variable (A B : Finset L) (R : L → L → Prop)

def edgeSet := (A ×ˢ B).filter (fun p => R p.1 p.2)
def up (a : L) := A.filter (fun x => R x a)
def down (x : L) := B.filter (fun a => R x a)
def finish (x y b : L) :=
  (up A R b).filter (fun z => ¬plane r z ≤ plane r x ⊔ plane r y)

theorem many_finish {k : ℕ} (hA : ∀ i ∈ A, g.rk i = k+1)
    (hB : ∀ i ∈ B, g.rk i = k) (ord : ∀ x a, R x a → a ≤ x)
    {x y a b : L} (hx : x ∈ A) (hy : y ∈ A) (ha : a ∈ B) (hb : b ∈ B)
    (ax : R x a) (ay : R y a) (by' : R y b) (n : x ≠ y) :
    (up A R b).card ≤ (finish r A R x y b).card + 2 := by
  let W := plane r x ⊔ plane r y
  let D := (up A R b).filter (fun z => plane r z ≤ W)
  have dW := step_rank r (hA x hx) (hA y hy) (hB a ha) (ord _ _ ax) (ord _ _ ay) n
  have h : D.card ≤ 2 := by
    apply atMostTwo r _ (plane r b) W ((plane_le r (ord _ _ by')).trans le_sup_right) _ (k+1)
    · exact fun i hi => hA i (mem_filter.mp (mem_filter.mp hi).1).1
    · exact fun i hi => (mem_filter.mp hi).2 (on_plane r le_rfl)
    · exact fun i hi => plane_zero r (ord _ _ (mem_filter.mp (mem_filter.mp hi).1).2)
    · rw [plane_rank,hB b hb]
      exact dW.le
  have m : D.card + (finish r A R x y b).card = (up A R b).card :=
    card_filter_add_card_filter_not (fun z => plane r z ≤ W)
  omega
end Seven
