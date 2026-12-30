import Six.Chambers
import Six.Moments
import Mathlib.LinearAlgebra.Determinant

/-!
# The scalar cancellation at a chamber wall

Keep the same interior vector in every homogeneous basis. Replacing
the ray outside the wall by the generic vector gives the same six
columns in both chambers up to permutation. Cramer's rule then gives
the absolute determinant relation, and the opposite signs give the
cancellation of the two localized terms.
-/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Chambers
open Cubic Trace

variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E]
  (r : g.Realization E) (B : Basis (Fin 6) ℝ E)

section Determinants
variable {ι : Type} [DecidableEq ι] [Fintype ι] (b c : Basis ι ℝ E)

/- Keep the numerical determinant of six columns out of definitional
reduction. The equation below identifies the positive number uniquely. -/
private theorem volume_exists : ∃ v : ℝ, v = |b.det c| ∧ 0 < v :=
  ⟨_,rfl,abs_pos.mpr (b.isUnit_det c).ne_zero⟩

def absDet := (volume_exists b c).choose

theorem absDet_eq : absDet b c = |b.det c| := (volume_exists b c).choose_spec.1

theorem absDet_pos : 0 < absDet b c := (volume_exists b c).choose_spec.2

private theorem replace_det (i : ι) (z : E) :
    b.det (Function.update (⇑c) i z) = b.det c * c.coord i z := by
  have e : Basis.mk c.linearIndependent c.span_eq.ge = c := by
    ext k
    rw [Basis.coe_mk]
  have h := b.det_smul_mk_coord_eq_det_update c.linearIndependent c.span_eq.ge i
  rw [e] at h
  exact (LinearMap.congr_fun h z).symm

private theorem volume_perm (v : ι → E) (p : Equiv.Perm ι) :
    |b.det (v ∘ p)| = |b.det v| := by
  rw [AlternatingMap.map_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e|e <;>
    rw [e,Units.smul_def] <;> simp

theorem displacement (a : Basis ι ℝ E) (i j : ι) (z : E)
    (p : Equiv.Perm ι)
    (eq : Function.update (⇑c) i z = Function.update (⇑a) j z ∘ p) :
    absDet b c * |c.coord i z| = absDet b a * |a.coord j z| := by
  rw [absDet_eq,absDet_eq,← abs_mul,← abs_mul,← replace_det,← replace_det,eq,volume_perm]

end Determinants

/-- Homogeneous volume, relative to an arbitrary fixed ambient basis. -/
def volume (s : Chamber g) : ℝ := absDet B (basis r s)

theorem volume_pos (s : Chamber g) : 0 < volume r B s := absDet_pos _ _

private theorem replace_perm (s t : Chamber g) (i j : Fin 6) (z : E)
    (matchRay : ∀ k, k ≠ i → ∃ l, l ≠ j ∧ ray s k = ray t l) :
    ∃ p : Equiv.Perm (Fin 6), Function.update (⇑(basis r s)) i z =
      Function.update (⇑(basis r t)) j z ∘ p := by
  have pick (k) : ∃ l, (k = i ↔ l = j) ∧ (k ≠ i → ray s k = ray t l) := by
    by_cases h : k = i
    · exact ⟨j,by simp [h]⟩
    obtain ⟨l,ne,eq⟩ := matchRay k h
    exact ⟨l,by simp [h,ne,eq]⟩
  choose f hit keep using pick
  have inj : Function.Injective f := by
    intro k l eq
    by_cases h : k = i
    · exact h.trans ((hit l).mpr (eq.symm.trans ((hit k).mp h))).symm
    have hl : l ≠ i := fun e => h ((hit k).mpr (eq.trans ((hit l).mp e)))
    exact ray_injective s ((keep k h).trans ((congrArg (ray t) eq).trans (keep l hl).symm))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),funext fun k => ?_⟩
  change Function.update (⇑(basis r s)) i z k = Function.update (⇑(basis r t)) j z (f k)
  rw [Function.update_apply,Function.update_apply]
  by_cases h : k = i
  · rw [ite_eq_left h,ite_eq_left ((hit k).mp h)]
  rw [ite_eq_right h,ite_eq_right ((hit k).not.mp h),basis_at,basis_at,keep k h]

variable [Fintype L]

def weight (z : E) (s : Chamber g) : ℝ :=
  (volume r B s * ∏ k ∈ raysAt (x r z) s, x r z k s)⁻¹

theorem weight_ne (z : E) (s : Chamber g) : weight r B z s ≠ 0 :=
  inv_ne_zero (mul_ne_zero (volume_pos r B s).ne'
    (prod_ne_zero_iff.mpr fun _ h => (mem_filter.mp h).2))

private theorem wall_term (z : E) (s : Chamber g) (i : L) (D : Finset L) (hi : i ∉ D)
    (hs : raysAt (x r z) s = insert i D) :
    weight r B z s * (∏ k ∈ D, x r z k s) = (volume r B s * x r z i s)⁻¹ := by
  have nz : (∏ k ∈ D, x r z k s) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k hk
    have m : k ∈ raysAt (x r z) s := by rw [hs]; exact mem_insert_of_mem hk
    exact (mem_filter.mp m).2
  rw [weight,hs,prod_insert hi,← mul_assoc,mul_inv,inv_mul_cancel_right₀ nz]

theorem wall_volume {z : E} (gen : Generic r z) (s t : Chamber g) (i j : L) (D : Finset L)
    (hj : j ∉ D) (hs : raysAt (x r z) s = insert i D)
    (ht : raysAt (x r z) t = insert j D) :
    volume r B s * |x r z i s| = volume r B t * |x r z j t| := by
  have mem (u : Chamber g) (a : L) : a ∈ raysAt (x r z) u ↔ live u a := by
    simp only [raysAt,mem_filter,mem_univ,true_and,x_ne r gen]
  obtain ⟨a,ha,rfl⟩ := (mem s i).mp (by rw [hs]; exact mem_insert_self _ _)
  obtain ⟨b,hb,rfl⟩ := (mem t j).mp (by rw [ht]; exact mem_insert_self _ _)
  obtain ⟨p,eq⟩ := replace_perm r s t a b z (by
    intro k ka
    by_cases top : k = 5
    · subst k
      exact ⟨5,hb.symm,rfl⟩
    have m := (mem s (ray s k)).mpr ⟨k,top,rfl⟩
    rw [hs,mem_insert] at m
    have md := m.resolve_left (fun e => ka (ray_injective s e))
    have mt : ray s k ∈ raysAt (x r z) t := by rw [ht]; exact mem_insert_of_mem md
    obtain ⟨l,_,e⟩ := (mem t _).mp mt
    refine ⟨l,?_,e.symm⟩
    intro lb
    subst l
    exact hj (e.symm ▸ md))
  rw [x_at,x_at,ite_eq_right ha,ite_eq_right hb]
  exact displacement B (basis r s) (basis r t) a b z p eq

/-- The two scalar terms of WallCancellation, with the negatively
oriented extra coordinate written first. -/
theorem wall_cancel {z : E} (gen : Generic r z) (s t : Chamber g) (i j : L) (D : Finset L)
    (hi : i ∉ D) (hj : j ∉ D)
    (hs : raysAt (x r z) s = insert i D) (ht : raysAt (x r z) t = insert j D)
    (neg : x r z i s < 0) (pos : 0 < x r z j t) :
    weight r B z s * (∏ k ∈ D, x r z k s) + weight r B z t * (∏ k ∈ D, x r z k t) = 0 := by
  have eq := wall_volume r B gen s t i j D hj hs ht
  rw [abs_of_neg neg,abs_of_pos pos,mul_neg] at eq
  rw [wall_term r B z s i D hi hs,wall_term r B z t j D hj ht,← eq,inv_neg,add_neg_cancel]

end SixFlags.Chambers
