import Six.Matching
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {e h t z r x y : L}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem cover_one (ht : t ∈ slice g e 3 h) :
    (if P g t then 1 else 0) + numQ g t h ≤ 1 + (numQ g t h - 1) := by
  split
  next pt =>
    have n : numQ g t h = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,qx⟩ := mem_filter.mp hx
      exact never (mem.mp ht).1 (mem.mp hx).1 (mem.mp hx).2.1 pt qx
    omega
  omega

theorem cover_bound (re : g.rk e = 2) (h : L) :
    numP g e h + 2*numQ g e h ≤ (slice g e 3 h).card + excessQ g e h := by
  have w := sum_le_sum (s:=slice g e 3 h) (fun _ ht => cover_one ht)
  rw [sum_add_distrib,sum_add_distrib,qEnds re,← card_filter,sum_const,smul_eq_mul,mul_one] at w
  exact w

theorem mark_bound (re : g.rk e = 2) (rh : g.rk h = 6) :
    2*numP g e h + 2*numQ g e h ≤
      (slice g e 5 h).card + 8*delta g e h + 6*adj g e h + 4*excessQ g e h := by
  have s := sum_le_sum (s:=slice g e 5 h) (fun _ hz => (facet_pay re hz).2)
  rw [sum_add_distrib,sum_add_distrib,paySum rh,pSum rh,kqSum rh] at s
  have w := bonus_le re rh
  have q := matchLoss g e h
  omega
