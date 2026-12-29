import Group
import Section
noncomputable section
open scoped Classical
open Finset
namespace Seven

/-- The incidence estimate for one group. K counts intersecting ordered
pairs of large polygons, b counts the triples comprising such a pair and
a side, and w counts escaping four-step walks. The sum of the rich-section
charges is encoded in heavy. Multiplication by j clears the denominator
from the choice d = j/(4M). -/
theorem sectionPower (m n j K b w heavy : ℕ)
    (count : 16*(m+n) < j →
      j*K ≤ 8*(m+n)*b ∧
      b ≤ 2*m*n + heavy ∧
      j*heavy ≤ 36*(4*(m+n))*m*j ∧
      j^4 ≤ 1024*(m+n)^3*w ∧ w ≤ 4*K) :
    j^5 ≤ 4784128*(m+n)^6 := by
  by_cases big : 16*(m+n) < j
  · obtain ⟨s,t,u,v,q⟩ := count big
    have pos := Nat.zero_lt_of_lt big
    have h : heavy ≤ 36*(4*(m+n))*m :=
      Nat.le_of_mul_le_mul_right (by rw [mul_comm heavy]; exact u) pos
    have bt : b ≤ 146*(m+n)^2 := by
      apply (t.trans (Nat.add_le_add_left h _)).trans
      nlinarith [Nat.zero_le (m*n),Nat.zero_le (n^2)]
    calc
      j^5 = j^4*j := by ring
      _ ≤ 1024*(m+n)^3*w*j := Nat.mul_le_mul_right _ v
      _ ≤ 1024*(m+n)^3*(4*K)*j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q)
      _ = 4096*(m+n)^3*(j*K) := by ring
      _ ≤ 4096*(m+n)^3*(8*(m+n)*(146*(m+n)^2)) :=
        Nat.mul_le_mul_left _ (s.trans (Nat.mul_le_mul_left _ bt))
      _ = _ := by ring
  · calc
      j^5 ≤ (16*(m+n))^5 := Nat.pow_le_pow_left (le_of_not_gt big) _
      _ = 16^5*(m+n)^5 := mul_pow _ _ _
      _ ≤ 4784128*(m+n)^6 := Nat.mul_le_mul (by decide) (by
        rcases (m+n).eq_zero_or_pos with h|h
        · rw [h]; decide
        · rw [show 6=5+1 from rfl,pow_succ]
          exact Nat.le_mul_of_pos_right _ h)

theorem sixthThreshold (N : ℕ) (pos : 0 < N) :
    ∃ t : ℕ, 0 < t ∧ N ≤ t^6 ∧ t^6 ≤ 64*N := by
  have ex : ∃ t : ℕ, N ≤ t^6 := ⟨N,Nat.le_self_pow (by decide) _⟩
  let t := Nat.find ex
  have ht : N ≤ t^6 := Nat.find_spec ex
  have tp : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at ht
    simp at ht
    omega
  refine ⟨t,tp,ht,?_⟩
  by_cases eq : t = 1
  · rw [eq,one_pow]; omega
  have prev : (t - 1)^6 < N := lt_of_not_ge (Nat.find_min ex (m:=t-1) (by change t-1 < t; omega))
  calc
    t^6 ≤ (2*(t-1))^6 := Nat.pow_le_pow_left (by omega) _
    _ = 64*((t-1)^6) := by rw [mul_pow]; rfl
    _ ≤ 64*N := Nat.mul_le_mul_left _ prev.le

/-- Integer version with explicit external inputs, including the partition
error and the six-dimensional cap. No dependence on the number of groups. -/
theorem sevenSixths {Z : Type} (S : Finset Z) (M j : Z → ℕ)
    (N F I bad loss C D : ℕ)
    (pos : 0 < N)
    (err : ∀ t : ℕ, N ≤ t^6 → bad ≤ D*N*t)
    (recover : 100*loss ≤ 1500*bad + I)
    (keep : I ≤ (∑ z ∈ S, j z) + 4*loss + 9*bad)
    (size : ∑ z ∈ S, M z ≤ 179701*N)
    (cap : ∀ z ∈ S, j z ≤ C*N)
    (per : ∀ z ∈ S, j z ^ 5 ≤ 4784128*(M z)^6)
    (reduction : F ≤ 10368*I) :
    F^6 ≤ 64*(10368*(2*4784128*C*179701+72*D))^6*N^7 := by
  obtain ⟨t,_,ht,ts⟩ := sixthThreshold N pos
  have each : ∀ z ∈ S, j z ≤ 4784128*C*t*M z := by
    intro z hz
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (Nat.zero_le _)
    have hc : (4784128*C) ≤ (4784128*C)^6 := Nat.le_self_pow (by decide) _
    calc
      j z ^ 6 = j z ^ 5 * j z := by ring
      _ ≤ 4784128*M z^6*(C*N) := Nat.mul_le_mul (per z hz) (cap z hz)
      _ = 4784128*C*N*M z^6 := by ring
      _ ≤ (4784128*C)^6*t^6*M z^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc ht)
      _ = _ := by rw [← mul_pow,← mul_pow]
  have sum := sum_le_sum each
  rw [← Finset.mul_sum] at sum
  have agg := sum.trans (Nat.mul_le_mul_left _ size)
  have bound : I ≤ 2*(∑ z ∈ S, j z) + 72*bad := by omega
  have main : F ≤ 10368*(2*4784128*C*179701+72*D)*N*t := by
    apply reduction.trans
    apply (Nat.mul_le_mul_left _ (bound.trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ agg) (Nat.mul_le_mul_left _ (err t ht))))).trans
    exact le_of_eq (by ring)
  apply (Nat.pow_le_pow_left main 6).trans
  rw [mul_pow _ t]
  apply (Nat.mul_le_mul_left _ ts).trans
  exact le_of_eq (by ring)

end Seven
