import Main
noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module
namespace Seven

variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 7} (r : g.Realization E)

def inside (A : Finset L) (W : Submodule ℝ E) := A.filter fun x => plane r x ≤ W

/-- In a fixed four-space K through a, at most two of the polygons
in the star of a are contained. The four-space need not support a face. -/
theorem smallFlat (A : Finset L) (a : L) (K : Submodule ℝ E)
    (ra : g.rk a = 2) (ak : plane r a ≤ K) (rk : finrank ℝ K = 4)
    (inc : ∀ x ∈ A, a ≤ x) (rx : ∀ x ∈ A, g.rk x = 3) :
    (inside r A K).card ≤ 2 := by
  apply atMostTwo r _ (plane r a) K ak _ 3
  · exact fun x h => rx x (mem_filter.mp h).1
  · exact fun x h => (mem_filter.mp h).2 (on_plane r le_rfl)
  · exact fun x h => plane_zero r (inc _ (mem_filter.mp h).1)
  · rw [plane_rank,ra,rk]

/-- Sections containing a fixed pair of skew edge spans. A is the set of
polygons at the first edge a, S is any finite list of rich sections through both.
The sum is at most three times the degree at a. -/
theorem packed (A : Finset L) (a c : L) (S : Finset (Submodule ℝ E))
    (ra : g.rk a = 2) (rc : g.rk c = 2)
    (skew : plane r a ⊓ plane r c = ⊥)
    (inc : ∀ x ∈ A, a ≤ x) (rx : ∀ x ∈ A, g.rk x = 3)
    (sub : ∀ W ∈ S, plane r a ⊔ plane r c ≤ W)
    (rk : ∀ W ∈ S, finrank ℝ W = 5)
    (rich : ∀ W ∈ S, 3 ≤ (inside r A W).card) :
    ∑ W ∈ S, (inside r A W).card ≤ 3*A.card := by
  let K := plane r a ⊔ plane r c
  have dim : finrank ℝ K = 4 := by
    have h := finrank_sup_add_finrank_inf_eq (plane r a) (plane r c)
    rw [skew,finrank_bot,plane_rank,plane_rank,ra,rc] at h
    unfold K
    omega
  have few := smallFlat r A a K ra le_sup_left dim inc rx
  let free (W : Submodule ℝ E) := (inside r A W).filter fun x => ¬ plane r x ≤ K
  have rich' : ∀ W ∈ S, (inside r A W).card ≤ 3*(free W).card := by
    intro W hw
    have h := rich W hw
    have e := card_filter_add_card_filter_not (s:=inside r A W) (fun x => plane r x ≤ K)
    have le : ((inside r A W).filter (fun x => plane r x ≤ K)).card ≤ 2 := by
      apply le_trans _ few
      apply card_le_card
      exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    unfold free
    omega
  have recover : ∀ W ∈ S, ∀ x ∈ free W, K ⊔ plane r x = W := by
    intro W hw x hx
    have h := mem_filter.mp hx
    have lt : K < K ⊔ plane r x := le_sup_left.lt_of_not_ge (fun u => h.2 (le_sup_right.trans u))
    have f := finrank_lt_finrank_of_lt lt
    apply eq_of_le_of_finrank_le (sup_le (sub W hw) (mem_filter.mp h.1).2)
    rw [rk W hw]
    change 5 ≤ finrank ℝ (K ⊔ plane r x : Submodule ℝ E)
    omega
  have inj : (S.sigma (α:=fun _ => L) free).card ≤ A.card := by
    apply card_le_card_of_injOn (fun p => p.2)
    · rintro ⟨W,x⟩ h
      exact (mem_filter.mp (mem_filter.mp (mem_sigma.mp h).2).1).1
    · rintro ⟨W,x⟩ h ⟨V,y⟩ t e
      change x = y at e
      subst y
      obtain ⟨hw,hx⟩ := mem_sigma.mp h
      obtain ⟨hv,hy⟩ := mem_sigma.mp t
      have he := (recover W hw x hx).symm.trans (recover V hv x hy)
      cases he
      rfl
  rw [card_sigma] at inj
  apply (sum_le_sum rich').trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ inj

/-- Sum over second edges. The section bound from planarity and the
lower bound for polygon lengths are supplied as the hypothesis sec. -/
theorem charge (A B : Finset L) (a : L) (S : Finset (Submodule ℝ E))
    (U : Submodule ℝ E → Finset L) (h : Submodule ℝ E → ℕ)
    (d j : ℕ)
    (ra : g.rk a = 2) (rb : ∀ c ∈ B, g.rk c = 2)
    (skew : ∀ W ∈ S, ∀ c ∈ U W, plane r a ⊓ plane r c = ⊥)
    (inc : ∀ x ∈ A, a ≤ x) (rx : ∀ x ∈ A, g.rk x = 3)
    (sub : ∀ W ∈ S, plane r a ≤ W)
    (inW : ∀ W ∈ S, ∀ c ∈ U W, plane r c ≤ W)
    (inB : ∀ W ∈ S, U W ⊆ B)
    (rk : ∀ W ∈ S, finrank ℝ W = 5)
    (rich : ∀ W ∈ S, 3 ≤ (inside r A W).card)
    (sec : ∀ W ∈ S, j*h W ≤ 12*d*(U W).card) :
    j * ∑ W ∈ S, (inside r A W).card * h W ≤ 36*d*B.card*A.card := by
  let k := fun W => (inside r A W).card
  have one : ∀ c ∈ B, ∑ W ∈ S, (if c ∈ U W then k W else 0) ≤ 3*A.card := by
    intro c hc
    rw [← sum_filter]
    rcases (S.filter fun W => c ∈ U W).eq_empty_or_nonempty with emp|⟨V,hv⟩
    · simp [emp]
    apply packed r A a c _ ra (rb c hc)
      (skew V (mem_filter.mp hv).1 c (mem_filter.mp hv).2) inc rx
    · intro W hw
      exact sup_le (sub _ (mem_filter.mp hw).1) (inW _ (mem_filter.mp hw).1 c (mem_filter.mp hw).2)
    · exact fun W hw => rk W (mem_filter.mp hw).1
    · exact fun W hw => rich W (mem_filter.mp hw).1
  have all := sum_le_sum one
  rw [sum_comm,sum_const,smul_eq_mul] at all
  have per : ∀ W ∈ S, j*(k W*h W) ≤ 12*d*∑ c ∈ B, if c ∈ U W then k W else 0 := by
    intro W hw
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inB _ hw),sum_const,smul_eq_mul]
    apply le_trans _ (show 12*d*(U W).card*k W = 12*d*((U W).card*k W) from mul_assoc _ _ _).le
    rw [← mul_assoc, mul_comm (j*k W), ← mul_assoc, mul_comm (h W) j]
    exact Nat.mul_le_mul_right _ (sec W hw)
  rw [mul_sum]
  apply (sum_le_sum per).trans
  rw [← Finset.mul_sum]
  apply (Nat.mul_le_mul_left _ all).trans
  exact le_of_eq (by ring)

end Seven
