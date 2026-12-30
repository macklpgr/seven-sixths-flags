import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The support matrix induction

The local reverse Cauchy inequalities imply that a connected support
matrix has at most one positive direction. Solving a single equation
for the weighted graph Laplacian also gives the equality case on the
primitive subspace.
-/

open Finset Matrix
namespace SixFlags.Stress
variable {I : Type*} [Fintype I] {M : Matrix I I ℝ} {h : I → ℝ}

/-- Solve on the complement of a one-dimensional kernel. The proof
adds the rank-one matrix with columns proportional to the null vector. -/
private theorem solve_orthogonal {L : Matrix I I ℝ} (sym : L.IsSymm) (lh : L *ᵥ h = 0)
    (ker : ∀ y, L *ᵥ y = 0 → ∃ c : ℝ, y = c • h) {b : I → ℝ} (hb : h ⬝ᵥ b = 0) :
    ∃ y, L *ᵥ y = b := by
  let A := L + vecMulVec h h
  have applyA (y) : A *ᵥ y = L *ᵥ y + (h ⬝ᵥ y) • h := by
    rw [show A = L + vecMulVec h h from rfl, add_mulVec, vecMulVec_mulVec]
    congr 1
    ext i
    exact mul_comm _ _
  have remove (y) (hy : h ⬝ᵥ A *ᵥ y = 0) : h ⬝ᵥ y = 0 := by
    rw [applyA, dotProduct_add, sym.dotProduct_mulVec_comm, lh, dotProduct_zero,
        zero_add, dotProduct_smul, smul_eq_mul, mul_eq_zero, dotProduct_self_eq_zero] at hy
    rcases hy with hy | rfl
    · exact hy
    exact zero_dotProduct _
  have inj : Function.Injective A.mulVecLin := by
    intro y z eq
    have sub : A *ᵥ (y - z) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr eq
    have ort := remove (y - z) (by rw [sub, dotProduct_zero])
    rw [applyA, ort, zero_smul, add_zero] at sub
    obtain ⟨c, hc⟩ := ker _ sub
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    calc
      (y - z) ⬝ᵥ (y - z) = (c • h) ⬝ᵥ (y - z) := congrArg (· ⬝ᵥ (y - z)) hc
      _ = 0 := by rw [smul_dotProduct, ort, smul_zero]
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective inj b
  rw [mulVecLin_apply] at hy
  have ort := remove y (by rw [hy]; exact hb)
  rw [applyA, ort, zero_smul, add_zero] at hy
  exact ⟨y, hy⟩

variable [DecidableEq I]

/-- Graph energy in the coordinates given by a positive vector. Each
undirected edge occurs twice. No restriction is made on the diagonal. -/
theorem support_energy (sym : M.IsSymm) (hp : ∀ i, 0 < h i) (x : I → ℝ) :
    2 * (x ⬝ᵥ (diagonal (fun i => (M *ᵥ h) i / h i) - M) *ᵥ x) =
      ∑ i, ∑ j, M i j * h i * h j * (x i / h i - x j / h j)^2 := by
  let a := fun i j => x i * (M i j * h j / h i * x i)
  have diag : x ⬝ᵥ diagonal (fun i => (M *ᵥ h) i / h i) *ᵥ x = ∑ i, ∑ j, a i j := by
    rw [dotProduct]
    simp_rw [mulVec_diagonal]
    simp only [mulVec, dotProduct, div_eq_mul_inv, sum_mul, mul_sum, a]
  have pair (i j) :
      M i j * h i * h j * (x i / h i - x j / h j)^2 =
        a i j + a j i - 2 * (x i * (M i j * x j)) := by
    unfold a
    rw [sym.apply i j]
    have hi := (hp i).ne'
    have hj := (hp j).ne'
    field_simp
    ring
  rw [sub_mulVec, dotProduct_sub, diag]
  simp_rw [pair, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [show (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j from sum_comm]
  simp only [mulVec, dotProduct]
  ring

private theorem support_laplacian (sym : M.IsSymm) (off : ∀ i j, i ≠ j → 0 ≤ M i j)
    (conn : ∀ f : I → ℝ, (∀ i j, 0 < M i j → f i = f j) → ∃ c, ∀ i, f i = c)
    (hp : ∀ i, 0 < h i) (x : I → ℝ) :
    let L := diagonal (fun i => (M *ᵥ h) i / h i) - M
    0 ≤ x ⬝ᵥ L *ᵥ x ∧ (x ⬝ᵥ L *ᵥ x = 0 → ∃ c : ℝ, x = c • h) := by
  intro L
  let q := fun i j => M i j * h i * h j * (x i / h i - x j / h j)^2
  have nn (i j) : 0 ≤ q i j := by
    by_cases eq : i = j
    · simp [q, eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (off i j eq) (hp i).le) (hp j).le) (sq_nonneg _)
  have row (i) : 0 ≤ ∑ j, q i j := sum_nonneg fun j _ => nn i j
  have e : 2 * (x ⬝ᵥ L *ᵥ x) = ∑ i, ∑ j, q i j := support_energy sym hp x
  constructor
  · linarith [show 0 ≤ ∑ i, ∑ j, q i j from sum_nonneg fun i _ => row i]
  intro eq
  rw [eq, mul_zero] at e
  have rows := (sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp e.symm
  have same (i j) (ij : 0 < M i j) : x i / h i = x j / h j := by
    have z := (sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp (rows i (mem_univ i)) j (mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left
      (mul_pos (mul_pos ij (hp i)) (hp j)).ne'))
  obtain ⟨c, hc⟩ := conn (fun i => x i / h i) same
  exact ⟨c, funext fun i => (div_eq_iff (hp i).ne').mp (hc i)⟩

/-- The support matrix is negative definite modulo its kernel on the
hyperplane orthogonal to the support vector in its own form. The last
inequality in the hypotheses is the sum of the local link inequalities. -/
theorem support_induction (sym : M.IsSymm) (off : ∀ i j, i ≠ j → 0 ≤ M i j)
    (conn : ∀ f : I → ℝ, (∀ i j, 0 < M i j → f i = f j) → ∃ c, ∀ i, f i = c)
    (hp : ∀ i, 0 < h i) (mp : ∀ i, 0 < (M *ᵥ h) i)
    (bound : ∀ f : I → ℝ, f ⬝ᵥ M *ᵥ f ≤ ∑ i, h i * ((M *ᵥ f) i)^2 / (M *ᵥ h) i)
    (x : I → ℝ) (prim : x ⬝ᵥ M *ᵥ h = 0) :
    x ⬝ᵥ M *ᵥ x ≤ 0 ∧ (x ⬝ᵥ M *ᵥ x = 0 ↔ M *ᵥ x = 0) := by
  let D := diagonal (fun i => (M *ᵥ h) i / h i)
  let L := D - M
  have ds : D.IsSymm := isSymm_diagonal _
  have dh : D *ᵥ h = M *ᵥ h := by
    ext i
    rw [show D = diagonal _ from rfl, mulVec_diagonal, div_mul_cancel₀ _ (hp i).ne']
  have lh : L *ᵥ h = 0 := by rw [show L = D - M from rfl, sub_mulVec, dh, sub_self]
  have ker (y) (hy : L *ᵥ y = 0) : ∃ c : ℝ, y = c • h :=
    (support_laplacian sym off conn hp y).2 (by change y ⬝ᵥ L *ᵥ y = 0; rw [hy, dotProduct_zero])
  have ort : h ⬝ᵥ D *ᵥ x = 0 := by rw [ds.dotProduct_mulVec_comm, dh, prim]
  obtain ⟨y, hy⟩ := solve_orthogonal (ds.sub sym) lh ker ort
  -- Writing z = y - x gives My = Dz and Lz = Mx.
  let z := y - x
  have yz : M *ᵥ y = D *ᵥ z := by
    rw [sub_mulVec] at hy
    rw [show z = y - x from rfl, mulVec_sub]
    rw [← hy, sub_sub_cancel]
  have zx : L *ᵥ z = M *ᵥ x := by
    rw [show z = y - x from rfl, mulVec_sub, hy, sub_mulVec, sub_sub_cancel]
  have yb : y ⬝ᵥ M *ᵥ y ≤ z ⬝ᵥ M *ᵥ y := by
    apply (bound y).trans_eq
    rw [dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [yz]
    simp only [D, mulVec_diagonal]
    have hi := (hp i).ne'
    have mi := (mp i).ne'
    field_simp
  have xy : x ⬝ᵥ M *ᵥ y ≤ 0 := by
    rw [show z = y - x from rfl, sub_dotProduct] at yb
    linarith
  have key : x ⬝ᵥ M *ᵥ x + z ⬝ᵥ L *ᵥ z ≤ 0 := by
    rw [zx, show z = y - x from rfl, sub_dotProduct,
        sym.dotProduct_mulVec_comm (x := y)]
    linarith
  have nn : 0 ≤ z ⬝ᵥ L *ᵥ z := (support_laplacian sym off conn hp z).1
  refine ⟨by linarith, ?_, fun hx => by rw [hx, dotProduct_zero]⟩
  intro hx
  have zero : z ⬝ᵥ L *ᵥ z = 0 := by linarith
  obtain ⟨c, hc⟩ := (support_laplacian sym off conn hp z).2 zero
  rw [← zx, hc, mulVec_smul, lh, smul_zero]

omit [DecidableEq I] in
/-- Pass from the primitive inequality on a link to its reverse Cauchy
inequality by subtracting a multiple of the support vector. -/
theorem support_cauchy (sym : M.IsSymm) (pos : 0 < h ⬝ᵥ M *ᵥ h)
    (neg : ∀ f : I → ℝ, f ⬝ᵥ M *ᵥ h = 0 → f ⬝ᵥ M *ᵥ f ≤ 0) (x : I → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ (x ⬝ᵥ M *ᵥ h)^2 / (h ⬝ᵥ M *ᵥ h) := by
  let c := (x ⬝ᵥ M *ᵥ h) / (h ⬝ᵥ M *ᵥ h)
  have prim : (x - c • h) ⬝ᵥ M *ᵥ h = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ pos.ne', sub_self]
  have a := neg _ prim
  rw [mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, prim, smul_zero, sub_zero] at a
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sym.dotProduct_mulVec_comm (x := h)] at a
  rw [sq, ← div_mul_eq_mul_div]
  exact sub_nonpos.mp a

/-- Link forms pulled back to coordinates on the whole fan, including
zero rows for unused rays. The two identities express restriction of a
single support factor and expansion of the other by its ray values. -/
structure SupportLinks (M : Matrix I I ℝ) (h : I → ℝ) (B : I → Matrix I I ℝ) : Prop where
  symmetric : ∀ i, (B i).IsSymm
  restrict : ∀ i, B i *ᵥ h = M i
  expand : M = ∑ i, h i • B i
  primitive : ∀ i (x : I → ℝ), x ⬝ᵥ B i *ᵥ h = 0 →
    x ⬝ᵥ B i *ᵥ x ≤ 0 ∧ (x ⬝ᵥ B i *ᵥ x = 0 ↔ B i *ᵥ x = 0)

variable {B : I → Matrix I I ℝ}

namespace SupportLinks
omit [DecidableEq I]

theorem pairing (links : SupportLinks M h B) (i : I) (x : I → ℝ) :
    x ⬝ᵥ B i *ᵥ h = (M *ᵥ x) i := by
  rw [links.restrict, dotProduct_comm]
  rfl

theorem decompose (links : SupportLinks M h B) (x : I → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ i, h i * (x ⬝ᵥ B i *ᵥ x) := by
  rw [links.expand, sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem bound (links : SupportLinks M h B) (hp : ∀ i, 0 < h i)
    (mp : ∀ i, 0 < (M *ᵥ h) i) (x : I → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ ∑ i, h i * ((M *ᵥ x) i)^2 / (M *ᵥ h) i := by
  rw [links.decompose]
  apply sum_le_sum
  intro i _
  have pos : 0 < h ⬝ᵥ B i *ᵥ h := by rw [links.pairing]; exact mp i
  rw [mul_div_assoc, ← links.pairing, ← links.pairing]
  exact mul_le_mul_of_nonneg_left
    (support_cauchy (links.symmetric i) pos (fun y hy => (links.primitive i y hy).1) x) (hp i).le

/-- A null vector restricts to a null vector on every link. -/
theorem kernel_iff (links : SupportLinks M h B) (hp : ∀ i, 0 < h i) (x : I → ℝ) :
    M *ᵥ x = 0 ↔ ∀ i, B i *ᵥ x = 0 := by
  constructor
  · intro hx
    have localNeg (i) := links.primitive i x (by rw [links.pairing, hx]; rfl)
    have zero := links.decompose x
    rw [hx, dotProduct_zero] at zero
    have rows := (sum_eq_zero_iff_of_nonpos
      (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i).le (localNeg i).1)).mp zero.symm
    exact fun i => (localNeg i).2.mp ((mul_eq_zero.mp (rows i (mem_univ i))).resolve_left
      (hp i).ne')
  intro hx
  rw [links.expand, sum_mulVec]
  simp only [smul_mulVec, hx, smul_zero, sum_const_zero]

end SupportLinks

theorem support_of_links (sym : M.IsSymm) (off : ∀ i j, i ≠ j → 0 ≤ M i j)
    (conn : ∀ f : I → ℝ, (∀ i j, 0 < M i j → f i = f j) → ∃ c, ∀ i, f i = c)
    (hp : ∀ i, 0 < h i) (mp : ∀ i, 0 < (M *ᵥ h) i)
    (links : SupportLinks M h B) (x : I → ℝ) (prim : x ⬝ᵥ M *ᵥ h = 0) :
    x ⬝ᵥ M *ᵥ x ≤ 0 ∧ (x ⬝ᵥ M *ᵥ x = 0 ↔ M *ᵥ x = 0) :=
  support_induction sym off conn hp mp (links.bound hp mp) x prim

end SixFlags.Stress
