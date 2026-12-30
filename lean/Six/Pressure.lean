import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The selective planar estimate and the five-dimensional shadow estimate
force most nontriangles to have a tetrahedral link. All counts are integral. -/
noncomputable section
open Finset
namespace Six

structure Table (α : Type) where
  faces : Finset α
  p : α → ℕ
  d : α → ℕ
  z : α → ℕ
  H : ℕ
  bad : ℕ

namespace Table
variable {α : Type} (x : Table α)
def L := ∑ i ∈ x.faces, x.p i
def K := 4 * ∑ i ∈ x.faces, if x.p i > 3 ∧ x.d i = 4 then x.p i else 0
def A := ∑ i ∈ x.faces, x.p i * x.d i
def D := ∑ i ∈ x.faces, if x.p i > 3 then x.d i else 0
def beta := ∑ i ∈ x.faces, (x.p i - 3) * (x.d i - 4)
def cross := ∑ i ∈ x.faces, (x.p i - 3) * x.z i
def waste := ∑ i ∈ x.faces, if x.p i > 3 then x.p i * (x.d i - 4) else 0
def price (p d : ℕ) := if d = 4 then 5 * ((p-6)*d) else 4 * ((p-6)*d)

structure Laws (N I : ℕ) : Prop where
  count : x.faces.card ≤ N
  rows : ∀ i ∈ x.faces, 3 ≤ x.p i ∧ 4 ≤ x.d i ∧ x.z i + 12 ≤ 3 * x.d i
  incidence : ∑ i ∈ x.faces, x.d i = I
  euler : x.A ≤ 2*x.H + 2*I ∧ 2*x.H + 2*I ≤ x.A + 4*N
  shadow : x.H + 6*x.faces.card ≤ 4*x.L + 6*N
  long : (∑ i ∈ x.faces, price (x.p i) (x.d i)) + x.bad ≤ 5*x.H
  marked : (∑ i ∈ x.faces, if x.p i > 3 then x.p i * x.d i else 0) ≤ x.H + 6*x.D

private theorem point (p d : ℕ) (hd : 4 ≤ d) :
    20*p ≤ price p d + 120 := by
  unfold price
  split
  next h => subst d; omega
  next h =>
    have := Nat.mul_le_mul_left (p-6) (show 5 ≤ d by omega)
    omega

variable {x} {N I : ℕ}
theorem pressure (h : x.Laws N I) :
    x.bad ≤ 120*N ∧ 4*x.L ≤ x.H + 24*N := by
  have q := sum_le_sum (s:=x.faces) (fun i hi => point (x.p i) (x.d i) (h.rows i hi).2.1)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at q
  have l := h.long
  have c := h.count
  have a := h.shadow
  unfold L at *
  omega

theorem discard (h : x.Laws N I) (d : x.D ≤ 240*N) :
    x.waste ≤ 1452*N := by
  have q := sum_le_sum (s:=x.faces) (fun i hi =>
    show (if x.p i > 3 then x.p i * (x.d i - 4) else 0) + 4*x.p i ≤
       (if x.p i > 3 then x.p i * x.d i else 0) + 12 from by
      have b := (h.rows i hi).2.1
      split
      · have e := Nat.mul_add (x.p i) (x.d i - 4) 4
        rw [Nat.sub_add_cancel b] at e
        omega
      · omega)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at q
  have c := h.count
  have a := h.shadow
  have b := h.marked
  unfold L at a
  unfold waste
  omega

theorem evaluate (h : x.Laws N I) :
    x.A + 12*x.faces.card = 3*I + 4*x.L + x.beta := by
  rw [← h.incidence]
  unfold A L beta
  rw [Nat.mul_comm 12, ← sum_const_nat (s:=x.faces) (m:=12) (f:=fun _ => 12) (fun _ _ => rfl),
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hp,hd,_⟩ := h.rows i hi
  have a := Nat.mul_add (x.p i - 3) (x.d i - 4) 4
  rw [Nat.sub_add_cancel hd] at a
  have b := Nat.add_mul (x.p i - 3) 3 (x.d i)
  rw [Nat.sub_add_cancel hp] at b
  omega

theorem costs (h : x.Laws N I) :
    x.beta ≤ x.waste ∧ x.cross ≤ 3*x.beta ∧
    x.K ≤ 4*x.L ∧ 4*x.L ≤ x.K + 4*x.waste + 12*N := by
  refine ⟨sum_le_sum ?_,?_,?_,?_⟩
  · intro i hi
    split
    · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
  · unfold cross beta
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h1 := (h.rows i hi).2.2
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => by split <;> omega)
  · have q := sum_le_sum (s:=x.faces) (fun i hi =>
      show x.p i ≤ (if x.p i > 3 ∧ x.d i = 4 then x.p i else 0) +
       (if x.p i > 3 then x.p i * (x.d i - 4) else 0) + 3 from by
        have b := (h.rows i hi).2.1
        split
        · omega
        next h' =>
          split
          · have := Nat.mul_le_mul_left (x.p i) (show 1 ≤ x.d i - 4 by omega)
            omega
          · omega)
    rw [sum_add_distrib,sum_add_distrib,sum_const, smul_eq_mul] at q
    have := h.count
    unfold K L waste
    omega
end Table
end Six
