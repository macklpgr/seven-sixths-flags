import Six.Support
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Limits of support forms

The condition of at most one positive direction is closed under entrywise
limits. For a nonzero image of a null vector the orthogonal hyperplane
still has nonpositive square. This allows a support vector to be linear
on some cones when passing from a global kernel to the link kernels.
-/

open Finset Matrix Filter
open scoped Topology
namespace SixFlags.Stress
variable {I : Type*} [Fintype I] {M : Matrix I I ℝ}

/-- Each vector of positive square has a nonpositive orthogonal complement. -/
def OnePositive (M : Matrix I I ℝ) : Prop :=
  ∀ p : I → ℝ, 0 < p ⬝ᵥ M *ᵥ p → ∀ x : I → ℝ, x ⬝ᵥ M *ᵥ p = 0 → x ⬝ᵥ M *ᵥ x ≤ 0

namespace OnePositive

/-- Checking the primitive inequality at one positive vector suffices. -/
theorem of_primitive (sym : M.IsSymm) {h : I → ℝ} (pos : 0 < h ⬝ᵥ M *ᵥ h)
    (neg : ∀ y : I → ℝ, y ⬝ᵥ M *ᵥ h = 0 → y ⬝ᵥ M *ᵥ y ≤ 0) : OnePositive M := by
  intro p hp x orth
  let a := p ⬝ᵥ M *ᵥ h
  let b := x ⬝ᵥ M *ᵥ h
  have an : a ≠ 0 := by
    intro zero
    have estimate := support_cauchy sym pos neg p
    change p ⬝ᵥ M *ᵥ p ≤ a^2 / _ at estimate
    rw [zero,zero_pow (by decide : 2 ≠ 0),zero_div] at estimate
    exact hp.not_ge estimate
  have proj : (a • x - b • p) ⬝ᵥ M *ᵥ h = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm a b)
  have test := neg _ proj
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, sym.dotProduct_mulVec_comm (x := p) (y := x), orth,
    mul_zero, sub_zero] at test
  by_contra! positive
  have n := mul_pos (sq_pos_of_ne_zero an) positive
  have z := mul_nonneg (sq_nonneg b) hp.le
  linarith only [test,n,z]

/-- A division-free inequality stable under limits. -/
theorem cross (one : OnePositive M) {p : I → ℝ} (hp : 0 < p ⬝ᵥ M *ᵥ p) (x : I → ℝ) :
    (x ⬝ᵥ M *ᵥ x) * (p ⬝ᵥ M *ᵥ p) ≤ (x ⬝ᵥ M *ᵥ p) * (p ⬝ᵥ M *ᵥ x) := by
  let c := (x ⬝ᵥ M *ᵥ p) / (p ⬝ᵥ M *ᵥ p)
  have eq : (x - c • p) ⬝ᵥ M *ᵥ p = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hp.ne', sub_self]
  have neg := one p hp _ eq
  rw [mulVec_sub,dotProduct_sub,mulVec_smul,dotProduct_smul,eq,smul_zero,sub_zero,
    sub_dotProduct,smul_dotProduct,smul_eq_mul] at neg
  apply (le_div_iff₀ hp).mp
  rw [← div_mul_eq_mul_div]
  exact sub_nonpos.mp neg

variable {α : Type*} {l : Filter α} {N : α → Matrix I I ℝ}

theorem tendsto_pair (lim : ∀ i j, Tendsto (fun a => N a i j) l (𝓝 (M i j))) (x y : I → ℝ) :
    Tendsto (fun a => x ⬝ᵥ N a *ᵥ y) l (𝓝 (x ⬝ᵥ M *ᵥ y)) := by
  simp only [mulVec,dotProduct]
  refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
  exact tendsto_finsetSum _ fun j _ => (lim i j).mul tendsto_const_nhds

/-- Entrywise limits preserve the primitive inequalities, including in
the presence of a kernel of increased dimension. -/
theorem of_tendsto [l.NeBot]
    (lim : ∀ i j, Tendsto (fun a => N a i j) l (𝓝 (M i j)))
    (one : ∀ᶠ a in l, OnePositive (N a)) : OnePositive M := by
  intro p hp x orth
  have pos := (tendsto_pair lim p p).eventually (lt_mem_nhds hp)
  have le : (x ⬝ᵥ M *ᵥ x) * (p ⬝ᵥ M *ᵥ p) ≤ (x ⬝ᵥ M *ᵥ p) * (p ⬝ᵥ M *ᵥ x) := by
    apply le_of_tendsto_of_tendsto ((tendsto_pair lim x x).mul (tendsto_pair lim p p))
      ((tendsto_pair lim x p).mul (tendsto_pair lim p x))
    exact (one.and pos).mono fun a ha => ha.1.cross ha.2 x
  rw [orth, zero_mul] at le
  exact nonpos_of_mul_nonpos_left le hp

theorem closed : IsClosed {M : Matrix I I ℝ | OnePositive M} := by
  apply isClosed_iff_forall_filter.mpr
  intro M F ne sub conv
  have one : ∀ᶠ a in F, OnePositive a := le_principal_iff.mp sub
  apply of_tendsto (N := id) _ one
  intro i j
  have ev : Continuous (fun A : Matrix I I ℝ => A i j) := continuous_id.matrix_elem i j
  exact (ev.tendsto M).mono_left conv

/-- An isotropic vector orthogonal to a positive vector is in the kernel.
Against any test vector, the square after adding a multiple of the
isotropic vector is affine in that multiple and bounded above. -/
theorem kernel (one : OnePositive M) (sym : M.IsSymm) {p x : I → ℝ}
    (hp : 0 < p ⬝ᵥ M *ᵥ p) (orth : x ⬝ᵥ M *ᵥ p = 0) (zero : x ⬝ᵥ M *ᵥ x = 0) :
    M *ᵥ x = 0 := by
  refine dotProduct_eq_zero _ fun y => ?_
  rw [dotProduct_comm]
  by_contra ne
  let bound := (y ⬝ᵥ M *ᵥ p)^2 / (p ⬝ᵥ M *ᵥ p)
  let c := (bound - y ⬝ᵥ M *ᵥ y + 1) / (2 * (y ⬝ᵥ M *ᵥ x))
  have test := support_cauchy sym hp (one p hp) (y + c • x)
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, sym.dotProduct_mulVec_comm (x := x) (y := y),
    orth, zero, mul_zero, add_zero] at test
  have eq : c * (2 * (y ⬝ᵥ M *ᵥ x)) = bound - y ⬝ᵥ M *ᵥ y + 1 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ne)
  unfold bound at eq
  linarith only [test,eq]

theorem nonpos (one : OnePositive M) (sym : M.IsSymm) {p x : I → ℝ}
    (hp : 0 ≤ p ⬝ᵥ M *ᵥ p) (reg : M *ᵥ p ≠ 0) (orth : x ⬝ᵥ M *ᵥ p = 0) :
    x ⬝ᵥ M *ᵥ x ≤ 0 := by
  rcases hp.eq_or_lt with z|pos
  · by_contra! positive
    exact reg (one.kernel sym positive (sym.dotProduct_mulVec_comm.trans orth) z.symm)
  exact one p pos x orth

/-- A kernel vector propagates to every positively weighted summand on
which the support vector has positive square. The other active summands
need only nonnegative square and a nonzero image of the support. -/
theorem propagate {J : Type*} [Fintype J] {B : J → Matrix I I ℝ} {a : J → ℝ}
    {p : I → ℝ} (expand : M = ∑ i, a i • B i)
    (sym : ∀ i, (B i).IsSymm) (one : ∀ i, OnePositive (B i))
    (nn : ∀ i, 0 ≤ a i)
    (reg : ∀ i, 0 < a i → B i *ᵥ p ≠ 0)
    (sq : ∀ i, 0 < a i → 0 ≤ p ⬝ᵥ B i *ᵥ p)
    (orth : ∀ x, M *ᵥ x = 0 → ∀ i, x ⬝ᵥ B i *ᵥ p = 0)
    {x : I → ℝ} (zero : M *ᵥ x = 0) (i : J) (ai : 0 < a i) (pi : 0 < p ⬝ᵥ B i *ᵥ p) :
    B i *ᵥ x = 0 := by
  have each (j : J) : a j * (x ⬝ᵥ B j *ᵥ x) ≤ 0 := by
    rcases (nn j).eq_or_lt with eq|pos
    · rw [← eq,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos pos.le
      ((one j).nonpos (sym j) (sq j pos) (reg j pos) (orth x zero j))
  have eq : x ⬝ᵥ M *ᵥ x = 0 := by rw [zero,dotProduct_zero]
  rw [expand,sum_mulVec,dotProduct_sum] at eq
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul] at eq
  have hit := (sum_eq_zero_iff_of_nonpos (fun j _ => each j)).mp eq i (mem_univ i)
  exact (one i).kernel (sym i) pi (orth x zero i) ((mul_eq_zero.mp hit).resolve_left ai.ne')

end OnePositive
end SixFlags.Stress
