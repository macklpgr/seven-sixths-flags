import Tangent

/-! Polynomial bisection in four variables from discrete homogeneous
ham sandwich. Tensor Lagrange interpolation gives the independent
coordinates for the lift. -/
noncomputable section
open scoped Classical
open Finset Module
namespace Seven
open Cut

/-- Homogeneous ham sandwich for a finite family of point sets.
The map v need not be injective, so repeated images carry multiplicity. -/
def Halfspace : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (S : J → Finset Cut.P) (v : Cut.P → I → ℝ),
    Fintype.card J < Fintype.card I →
    ∃ a : I → ℝ, a ≠ 0 ∧ ∀ j,
      2*((S j).filter (fun p => (∑ i, a i * v p i) < 0)).card ≤ (S j).card ∧
      2*((S j).filter (fun p => 0 < (∑ i, a i * v p i))).card ≤ (S j).card

namespace Cut
private theorem productExpr {I : Type} (s : Finset I) (t : I → Expr) (h : ∀ i, (t i).deg ≤ 1) :
    ∃ f : Expr, f.deg ≤ s.card ∧ ∀ p, f.val p = ∏ i ∈ s, (t i).val p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 1,le_rfl,by simp [Expr.val]⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,eq⟩ := ih
    refine ⟨.times (t i) f,?_,?_⟩
    · rw [Expr.deg,card_insert_of_notMem hi,add_comm s.card]
      exact Nat.add_le_add (h i) hf
    · intro p
      rw [Expr.val,eq,prod_insert hi]

private theorem linearExpr {I : Type} (s : Finset I) (t : I → Expr) (a : I → ℝ) (n : ℕ)
    (h : ∀ i, (t i).deg ≤ n) :
    ∃ f : Expr, f.deg ≤ n ∧ ∀ p, f.val p = ∑ i ∈ s, a i * (t i).val p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 0,Nat.zero_le _,by simp [Expr.val]⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,eq⟩ := ih
    refine ⟨.plus (.times (.const (a i)) (t i)) f,?_,?_⟩
    · simp only [Expr.deg,zero_add]
      exact max_le (h i) hf
    · intro p
      rw [Expr.val,Expr.val,Expr.val,eq,sum_insert hi]

private abbrev Grid (d : ℕ) := Fin 4 → Fin d

variable {d : ℕ}

private def point (x : Grid d) : P :=
  ∑ i : Fin 4, ((x i).val : ℝ) • (LinearMap.proj i : D →ₗ[ℝ] ℝ)

private theorem point_val (x : Grid d) (i : Fin 4) :
    point x (Pi.single i 1) = ((x i).val : ℝ) := by
  simp [point,LinearMap.sum_apply,Pi.single_apply]

private def factor (x : Grid d) (p : Fin 4 × Fin d) : Expr :=
  if x p.1 = p.2 then .const 1 else
    .times (.plus (.coord (Pi.single p.1 1)) (.const (-p.2.val : ℝ)))
      (.const ((((x p.1).val : ℝ) - (p.2.val : ℝ))⁻¹))

private theorem basisExpr (x : Grid d) : ∃ f : Expr, f.deg ≤ 4*d ∧
    ∀ y : Grid d, f.val (point y) = if x = y then 1 else 0 := by
  obtain ⟨f,df,h⟩ := productExpr univ (factor x) (by
    intro i
    unfold factor
    split <;> simp [Expr.deg])
  refine ⟨f,by simpa [Fintype.card_prod] using df,?_⟩
  intro y
  rw [h]
  split
  next e =>
    subst y
    apply prod_eq_one
    rintro ⟨i,j⟩ _
    unfold factor
    split
    · rfl
    next ne =>
      have nz : ((x i).val : ℝ) - (j.val : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (fun he => ne (Fin.ext (Nat.cast_injective he)))
      simp only [Expr.val,point_val,← sub_eq_add_neg]
      exact mul_inv_cancel₀ nz
  next ne =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply prod_eq_zero (mem_univ (i,y i))
    simp [factor,hi,Expr.val,point_val]

end Cut

/-- A degree at most 4d expression simultaneously bisects fewer than d⁴
sets in the chart, and evaluates nontrivially at a point of the grid. -/
theorem polynomialBisect (h : Halfspace) :
    ∀ (d : ℕ) (F : Finset (Finset Cut.P)), F.card < d^4 →
    ∃ f : Cut.Expr, f.deg ≤ 4*d ∧ (∃ q, f.val q ≠ 0) ∧ ∀ S ∈ F,
      2*(S.filter (fun p => f.val p < 0)).card ≤ S.card ∧
      2*(S.filter (fun p => 0 < f.val p)).card ≤ S.card := by
  intro d F small
  choose t ht te using fun x : Grid d => basisExpr x
  have size : Fintype.card ↥F < Fintype.card (Grid d) := by
    simpa [Grid,Fintype.card_fun] using small
  obtain ⟨a,nz,cut⟩ := h (fun S : ↥F => S.val) (fun p x => (t x).val p) size
  obtain ⟨f,df,fe⟩ := linearExpr univ t a (4*d) ht
  refine ⟨f,df,?_,?_⟩
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
    refine ⟨point x,?_⟩
    rw [fe]
    simpa [te] using hx
  · intro S hs
    simp only [fe]
    exact cut ⟨S,hs⟩

end Seven
