import Six.Zero
import extremal.CellFlags
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {e h t z r x y : L}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem side_eq (re : g.rk e = 2) (rh : g.rk h = 6) :
    delta g e h + 3*(slice g e 5 h).card = 2*(slice g e 4 h).card := by
  have k := countPairs g e h 4 5
  have l (r) (hr : r ∈ slice g e 4 h) : (slice g r 5 h).card = 2 :=
    two (mem.mp hr).2.2 (by rw [(mem.mp hr).1]) rh
  rw [sum_const_nat l,Nat.mul_comm] at k
  rw [k,delta,Nat.mul_comm 3,← smul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro z hz
  rw [Nat.sub_add_cancel]
  have rz := (mem.mp hz).1
  rw [← polygon (by rw [re] : g.rk e + 1 = 3) rz]
  exact three (mem.mp hz).2.1 (by rw [re]) rz

theorem zero_local (hc : cost g e h = 0) (re : g.rk e = 2) (rh : g.rk h = 6) :
    ∀ z ∈ slice g e 5 h, numP g e z + kq g e h z = pay g e z + bonus g e h z := by
  have s := sum_le_sum (s:=slice g e 5 h) (fun _ hz => (facet_pay re hz).2)
  apply (sum_eq_sum_iff_of_le (fun z hz => (facet_pay re hz).2)).mp
  rw [sum_add_distrib,sum_add_distrib,paySum rh,pSum rh,kqSum rh]
  rw [sum_add_distrib,sum_add_distrib,paySum rh,pSum rh,kqSum rh] at s
  have w := bonus_le re rh
  have q := matchLoss g e h
  unfold cost waste at hc
  omega

theorem zero_opp (hc : cost g e h = 0) (re : g.rk e = 2) (rh : g.rk h = 6)
    (ht : t ∈ slice g e 3 h) (pt : P g t) : ∃ z ∈ slice g t 5 h, cut g e z := by
  have w : (∑ z ∈ slice g e 5 h, bonus g e h z) = numP g e h := by
    have s := sum_le_sum (s:=slice g e 5 h) (fun _ hz => (facet_pay re hz).2)
    rw [sum_add_distrib,sum_add_distrib,paySum rh,pSum rh,kqSum rh] at s
    have w := bonus_le re rh
    have q := matchLoss g e h
    unfold cost waste at hc
    omega
  rw [bonusSum,numP,card_filter] at w
  have l (x) (hx : x ∈ slice g e 3 h) :
      (if P g x then ((slice g x 5 h).filter (prize g e h)).card else 0) ≤
      if P g x then 1 else 0 := by
    split
    next px =>
      apply card_le_one.mpr
      intro u hu v hv
      exact winner_kept re rh hx px (mem_filter.mp hu).1 (mem_filter.mp hv).1
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
    exact le_rfl
  have eq := (sum_eq_sum_iff_of_le l).mp w t ht
  simp only [ite_eq_left pt] at eq
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((slice g t 5 h).filter (prize g e h)).card)
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  obtain ⟨r,hr⟩ := card_pos.mp pz.2
  exact ⟨z,hz,r,mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩⟩

theorem zero_match (hc : cost g e h = 0) (re : g.rk e = 2)
    (ht : t ∈ slice g e 3 h) (pt : ¬P g t) : numQ g t h = 1 := by
  have ce := cover_bound re h
  unfold cost uncovered at hc
  have w := sum_eq_sum_iff_of_le (s:=slice g e 3 h) (fun _ hx => cover_one hx)
  have eq : numP g e h + 2*numQ g e h = (slice g e 3 h).card + excessQ g e h := by omega
  have q := w.mp (by
    rw [sum_add_distrib,sum_add_distrib,qEnds re,← card_filter,sum_const,smul_eq_mul,mul_one]
    exact eq) t ht
  rw [ite_eq_right pt] at q
  have ne : excessQ g e h = 0 := by omega
  have dn : numQ g t h - 1 = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ne t ht
  omega

theorem exact_of_zero (real : g.Realization E) (re : g.rk e = 2) (rh : g.rk h = 6)
    (eh : e ≤ h) (hc : cost g e h = 0) : Exact g e h := by
  refine ⟨slice_euler real re rh eh,?_,?_,fun _ ht pt => zero_match hc re ht pt,?_,
    fun _ ht pt => zero_opp hc re rh ht pt⟩
  · intro z hz
    have u : delta g e h = 0 := by unfold cost at hc; omega
    have d : (slice g e 4 z).card - 3 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp u z hz
    have rz := (mem.mp hz).1
    have l : 3 ≤ (slice g e 3 z).card := three (mem.mp hz).2.1 (by omega) rz
    rw [polygon (by rw [re] : g.rk e + 1 = 3) rz] at l
    change 3 ≤ (slice g e 4 z).card at l
    omega
  · intro r hr
    have u : adj g e h = 0 := by unfold cost at hc; omega
    have d : numP g e r - 1 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp u r hr
    change numP g e r ≤ 1
    omega
  · intro z hz
    have w := zero_local hc re rh z hz
    by_cases n : 0 < numP g e z
    · exact Or.inl (card_pos.mp n)
    unfold pay at w
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < kq g e h z)
    exact Or.inr ⟨r,mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩⟩

theorem exceptional_size (real : g.Realization E) : ExceptionSize g := by
  intro e h re rh eh bad
  have pos : cost g e h ≠ 0 := fun eq => bad (exact_of_zero real re rh eh eq)
  have eu := slice_euler real re rh eh
  have s := side_eq re rh
  have a := sum_le_sum (s:=slice g e 5 h) (fun _ hz => (facet_pay re hz).1)
  rw [pSum rh,paySum rh] at a
  have c := cover_bound re h
  have k := mark_bound re rh
  unfold cost waste uncovered at *
  omega

end SixFlags.Local
