import Six.Trace
import Six.Inertia

/-! Local quadratic pairings and the five-dimensional vanishing argument. -/

noncomputable section
open Finset Module
open scoped Classical Matrix
namespace SixFlags.Trace.Shell
open Stress
variable {I M : Type} [Fintype I] [Fintype M] (A : Shell I M)

def row (i : I) (y z : M → ℝ) := ∑ s, A.w s * A.x i s * y s * z s

theorem row_symm (i : I) (y z : M → ℝ) : A.row i y z = A.row i z y :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem row_pair (i j k : I) (y : M → ℝ) :
    A.row i y (A.x j * A.x k) = A.pairing y i j k := by
  unfold row pairing
  exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring

theorem row_quad (i : I) (y : M → ℝ) (f : I → ℝ) (j : I) :
    A.row i y (eval A.x f * A.x j) = ∑ k, f k * A.pairing y k i j := by
  simp only [row,eval,pairing,Pi.mul_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem extend_pair (u v : M → ℝ) (a : ℝ) (i : I)
    (eq : ∀ j k, A.pairing u i j k = a * A.pairing v i j k)
    {z : M → ℝ} (hz : z ∈ quads A.x) : A.row i u z = a * A.row i v z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,k,rfl⟩ := hx
    rw [row_pair,row_pair,eq]
  | zero => simp [row]
  | add x y _ _ hx hy =>
    unfold row at *
    simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hy]
  | smul c x _ hx =>
    have l (t : M → ℝ) : A.row i t (c • x) = c * A.row i t x := by
      unfold row
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
    rw [l,l,hx,mul_left_comm]

theorem silent (i : I) (y : M → ℝ) (h : ∀ j k, A.pairing y i j k = 0)
    {z : M → ℝ} (hz : z ∈ quads A.x) : A.row i y z = 0 := by
  simpa using A.extend_pair y y 0 i (by simp [h]) hz

/-- A center can contribute a multiple of the stress dual to a pair
of higher rays. Orthogonality to that single pair makes its energy zero. -/
theorem center (i a b : I) {y : M → ℝ} (hy : y ∈ quads A.x)
    (van : A.pairing y i a b = 0)
    (prop : ∃ c, ∀ j k, A.pairing y i j k = c * A.pairing (A.x a * A.x b) i j k) :
    A.row i y y = 0 := by
  obtain ⟨c,hc⟩ := prop
  rw [A.extend_pair _ _ _ _ hc hy,row_symm,row_pair,van,mul_zero]

def Primitive (h : I → ℝ) (W : Cube I) :=
  ∀ i j, ∑ k, h k * W k i j = 0

theorem total_zero {h : I → ℝ} {y : M → ℝ} (hy : y ∈ quads A.x)
    (p : Primitive h (A.pairing y)) :
    ∑ i, h i * A.row i y y = 0 := by
  suffices ∀ z ∈ quads A.x, ∑ i, h i * A.row i y z = 0 from this y hy
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,k,rfl⟩ := hz
    simp only [row_pair,p j k]
  | zero => simp [row]
  | add x z _ _ hx hz =>
    unfold row at *
    simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hz,add_zero]
  | smul c x _ hx =>
    have l (i) : h i * A.row i y (c • x) = c * (h i * A.row i y x) := by
      simp only [row,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [l,← mul_sum,hx,mul_zero]

abbrev Star (i : I) := {s : M // A.x i s ≠ 0}

def restrict (i : I) (y : M → ℝ) : A.Star i → ℝ := fun s => y s.val

def weights (i : I) : A.Star i → ℝ := fun s => A.w s * A.x i s

theorem localize (i : I) (y z : M → ℝ) :
    A.row i y z = B (A.weights i) (A.restrict i y) (A.restrict i z) := by
  unfold row
  let S := univ.filter fun s => A.x i s ≠ 0
  have l (s) : s ∈ S ↔ A.x i s ≠ 0 := by simp [S]
  rw [← sum_subset (subset_univ S),sum_subtype S l]
  · rfl
  intro s _ n
  simp [not_ne_iff.mp (mt (l s).mpr n)]

/-- A four-dimensional support form on the link. Its linear columns
span U, and T is multiplication by h on a parametrization of those columns. -/
structure Link (h : I → ℝ) (i : I) where
  J : Type
  finite : Fintype J
  U : Submodule ℝ (A.Star i → ℝ)
  T : (J → ℝ) →ₗ[ℝ] (A.Star i → ℝ)
  matrix : Matrix J J ℝ
  lift : J → ℝ
  linear : ∀ u ∈ U, ∃ f : I → ℝ, u = A.restrict i (eval A.x f)
  mult : ∀ v, ∃ f : I → ℝ, T v = A.restrict i (eval A.x h * eval A.x f)
  gram : ∀ f, B (A.weights i) (T f) (T f) = f ⬝ᵥ matrix *ᵥ f
  prim : ∀ f, f ⬝ᵥ matrix *ᵥ lift = 0 →
    f ⬝ᵥ matrix *ᵥ f ≤ 0 ∧ (f ⬝ᵥ matrix *ᵥ f = 0 ↔ matrix *ᵥ f = 0)
  index : (univ.filter fun s => A.weights i s < 0).card + finrank ℝ matrix.mulVecLin.ker + 1 ≤
    finrank ℝ U + Fintype.card J

theorem product_mem (f g : I → ℝ) : eval A.x f * eval A.x g ∈ quads A.x := by
  have e : eval A.x f * eval A.x g =
      ∑ i, ∑ j, (f i * g j) • (A.x i * A.x j) := by
    funext s
    simp only [eval,Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (quad_mem A.x i j)

theorem orthogonal (i : I) (f : I → ℝ) {y : M → ℝ} (hy : y ∈ quads A.x) :
    A.row i y (eval A.x f) = 0 := by
  have l (j : I) : A.row i y (A.x j) = 0 := by
    unfold row
    apply Eq.trans _ (A.low hy i j)
    exact sum_congr rfl fun _ _ => by ring
  have e : A.row i y (eval A.x f) = ∑ j, f j * A.row i y (A.x j) := by
    simp only [row,eval,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp [e,l]

theorem primitive_pair (i : I) (f : I → ℝ) {y : M → ℝ} {h : I → ℝ}
    (p : Primitive h (A.pairing y)) :
    A.row i y (eval A.x h * eval A.x f) = 0 := by
  have e : A.row i y (eval A.x h * eval A.x f) =
      ∑ j, f j * A.row i y (eval A.x h * A.x j) := by
    simp only [row,eval,Pi.mul_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  exact sum_eq_zero fun j _ => by rw [row_quad,p,mul_zero]

theorem link_positive (unit : ∃ f, eval A.x f = 1) {h : I → ℝ} {i : I}
    (D : A.Link h i) {y : M → ℝ} (hy : y ∈ quads A.x) (p : Primitive h (A.pairing y)) :
    0 ≤ A.row i y y ∧ (A.row i y y = 0 → ∀ j k, A.pairing y i j k = 0) := by
  let _ := D.finite
  have o (u) (hu : u ∈ D.U) (z) (hz : z ∈ quads A.x) :
      B (A.weights i) (A.restrict i z) u = 0 := by
    obtain ⟨f,rfl⟩ := D.linear u hu
    rw [← localize,A.orthogonal _ _ hz]
  have iso (u) (hu : u ∈ D.U) (v) (hv : v ∈ D.U) : B (A.weights i) u v = 0 := by
    obtain ⟨f,rfl⟩ := D.linear u hu
    obtain ⟨g,hg⟩ := unit
    apply o v hv
    simpa only [hg,mul_one] using A.product_mem f g
  have orth (u) (hu : u ∈ D.U) (v) : B (A.weights i) u (D.T v) = 0 := by
    obtain ⟨f,e⟩ := D.mult v
    rw [e,B_comm]
    exact o u hu _ (A.product_mem h f)
  have ot (v) : B (A.weights i) (A.restrict i y) (D.T v) = 0 := by
    obtain ⟨f,e⟩ := D.mult v
    rw [e,← localize,A.primitive_pair i f p]
  have z := support_inertia (A.weights i) D.U D.T D.matrix D.lift
    (fun s => mul_ne_zero (A.nz s.val) s.property) iso orth D.gram D.prim D.index
    (A.restrict i y) (fun u hu => o u hu _ hy) ot
  rw [A.localize]
  refine ⟨z.1,fun e j k => ?_⟩
  rw [← row_pair,row_symm,localize]
  exact o _ (z.2.mp e) _ (quad_mem _ _ _)

/-- The vanishing principle. The three alternatives are for vertices,
polygon centers and higher-dimensional centers, respectively. -/
theorem vanish_vertex (unit : ∃ f, eval A.x f = 1) {h : I → ℝ}
    (hp : ∀ i, 0 < h i) {W : Cube I} (b : A.Balanced W) (sup : A.supported univ W)
    (p : Primitive h W)
    (localData : ∀ i, Nonempty (A.Link h i) ∨
      (∃ a b c, W i a b = 0 ∧ ∀ j k, W i j k = c * A.pairing (A.x a * A.x b) i j k) ∨
      (∀ j k, W i j k = 0)) (i : I) (link : A.Link h i) : ∀ j k, W i j k = 0 := by
  obtain ⟨y,hy,rfl⟩ := A.represent b sup
  have nn (v : I) (_ : v ∈ (univ : Finset I)) : 0 ≤ h v * A.row v y y := by
    apply mul_nonneg (hp _).le
    rcases localData v with d|⟨a,b,c,eq,pr⟩|zero
    · exact (A.link_positive unit (Classical.choice d) hy p).1
    · exact (A.center v a b hy eq ⟨c,pr⟩).ge
    exact (A.silent v y zero hy).ge
  have z := (sum_eq_zero_iff_of_nonneg nn).mp (A.total_zero hy p) i (mem_univ _)
  exact (A.link_positive unit link hy p).2 ((mul_eq_zero.mp z).resolve_left (hp i).ne')

end SixFlags.Trace.Shell
