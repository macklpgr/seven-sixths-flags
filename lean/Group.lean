import Main

/-! The aggregation step, using integer bounds throughout. -/
noncomputable section
open scoped Classical
open Kalai Finset Module
namespace Seven

theorem fifthThreshold (N : ℕ) (pos : 0 < N) :
    ∃ t : ℕ, 0 < t ∧ N ≤ t^5 ∧ t^5 ≤ 32*N := by
  have ex : ∃ t : ℕ, N ≤ t^5 := ⟨N,Nat.le_self_pow (by decide) _⟩
  let t := Nat.find ex
  have ht : N ≤ t^5 := Nat.find_spec ex
  have tp : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at ht
    simp at ht
    omega
  refine ⟨t,tp,ht,?_⟩
  by_cases eq : t = 1
  · rw [eq,one_pow]; omega
  have prev : (t - 1)^5 < N := lt_of_not_ge (Nat.find_min ex (m:=t-1) (by change t-1 < t; omega))
  calc
    t^5 ≤ (2*(t-1))^5 := Nat.pow_le_pow_left (by omega) _
    _ = 32*((t-1)^5) := by rw [mul_pow]; rfl
    _ ≤ 32*N := Nat.mul_le_mul_left _ prev.le

theorem groupCharge (i m n t C : ℕ) (pt : 0 < t) (pc : 0 < C)
    (cap : i ≤ C*t^5)
    (walk : i ≤ 16*(m+n) ∨ i^4 ≤ 4096*m^2*n^3) :
    i ≤ 16*C*t*(m+n) := by
  rcases walk with small|large
  · exact small.trans (Nat.mul_le_mul_right _ (by nlinarith [show 1 ≤ C*t from Nat.mul_pos pc pt]))
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Nat.zero_le _)
  have hm : m^2 ≤ (m+n)^2 := Nat.pow_le_pow_left (by omega) _
  have hn : n^3 ≤ (m+n)^3 := Nat.pow_le_pow_left (by omega) _
  have hc : C ≤ C^5 := Nat.le_self_pow (by decide) _
  calc
    i^5 = i^4*i := by ring
    _ ≤ 4096*m^2*n^3*(C*t^5) := Nat.mul_le_mul large cap
    _ ≤ 16^5*(m+n)^2*(m+n)^3*(C^5*t^5) := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hm) hn) (Nat.mul_le_mul_right _ hc)
    _ = _ := by ring

/-- The cap follows on paper by projecting along the line for that group.
The discarded-incidence estimate uses the polynomial partition and planar argument.
The two sums are controlled by recovery from two polygon edges and uniqueness at T. -/
theorem grouped {L E Z : Type} [Lattice L] [BoundedOrder L]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    {g : Grading L d} (r : g.Realization E)
    (S : Finset Z) (A B : Z → Finset L) (R : Z → L → L → Prop)
    (hA : ∀ z ∈ S, ∀ x ∈ A z, g.rk x = 4)
    (hB : ∀ z ∈ S, ∀ a ∈ B z, g.rk a = 3)
    (ord : ∀ z ∈ S, ∀ x a, R z x a → a ≤ x)
    (N F I C D : ℕ) (pos : 0 < N) (pc : 0 < C)
    (sumA : ∑ z ∈ S, (A z).card ≤ N) (sumB : ∑ z ∈ S, (B z).card ≤ 66*N)
    (cap : ∀ z ∈ S, (edgeSet (A z) (B z) (R z)).card ≤ C*N)
    (loss : ∀ t : ℕ, N ≤ t^5 →
      I ≤ 2 * (∑ z ∈ S, (edgeSet (A z) (B z) (R z)).card) + D*N*t)
    (reduction : F ≤ 10368*I) :
    F^5 ≤ 32 * (10368*(2144*C + D))^5 * N^6 := by
  obtain ⟨t,pt,ht,ts⟩ := fifthThreshold N pos
  have per : ∀ z ∈ S, (edgeSet (A z) (B z) (R z)).card ≤
      16*C*t*((B z).card + (A z).card) := by
    intro z hz
    exact groupCharge _ _ _ _ _ pt pc ((cap z hz).trans (Nat.mul_le_mul_left _ ht))
      (consecutive r _ _ _ (k:=3) (hA z hz) (hB z hz) (ord z hz))
  have ss := sum_le_sum per
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at ss
  have ss' := ss.trans (Nat.mul_le_mul_left _ (Nat.add_le_add sumB sumA))
  have final : F ≤ 10368*(2144*C+D)*N*t := by
    apply reduction.trans
    apply (Nat.mul_le_mul_left _ ((loss t ht).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ss') _))).trans
    exact le_of_eq (by ring)
  calc
    F^5 ≤ (10368*(2144*C+D)*N*t)^5 := Nat.pow_le_pow_left final _
    _ = (10368*(2144*C+D)*N)^5 * t^5 := mul_pow _ _ _
    _ ≤ (10368*(2144*C+D)*N)^5 * (32*N) := Nat.mul_le_mul_left _ ts
    _ = _ := by ring
end Seven
