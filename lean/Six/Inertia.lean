import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset Module
namespace SixFlags.Stress
variable {I : Type} [Fintype I]

/-- Diagonal localization pairing on the set of maximal cones. -/
def B (w x y : I → ℝ) : ℝ := ∑ i, w i * x i * y i

theorem B_comm (w x y : I → ℝ) : B w x y = B w y x := by
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem B_add_left (w x y z : I → ℝ) :
    B w (x + y) z = B w x z + B w y z := by
  simp only [B, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem B_add_right (w x y z : I → ℝ) :
    B w x (y + z) = B w x y + B w x z := by
  simp only [B, Pi.add_apply, mul_add, sum_add_distrib]

private theorem B_on_positive (w : I → ℝ) (hw : ∀ i, w i ≠ 0)
    (x : I → ℝ) (vanish : ∀ i, w i < 0 → x i = 0) :
    0 ≤ B w x x ∧ (B w x x = 0 → x = 0) := by
  have nn (i) (_ : i ∈ (univ : Finset I)) : 0 ≤ w i * x i * x i := by
    rcases lt_or_ge (w i) 0 with h|h
    · rw [vanish i h,mul_zero]
    rw [mul_assoc]
    exact mul_nonneg h (mul_self_nonneg _)
  refine ⟨sum_nonneg nn,fun h => funext fun i => ?_⟩
  have eq := (sum_eq_zero_iff_of_nonneg nn).mp h i (mem_univ i)
  simpa [mul_eq_zero,hw i] using eq

/-- An isotropic space and an orthogonal negative space exhaust the
negative coordinates. Projection to those coordinates gives a square
injective map, so we can cancel them for any test vector. This version
allows a linear parametrization of the negative space. -/
theorem diagonal_inertia_map {D : Type} [AddCommGroup D] [Module ℝ D]
    [FiniteDimensional ℝ D] (w : I → ℝ) (U : Submodule ℝ (I → ℝ))
    (T : D →ₗ[ℝ] (I → ℝ)) (hw : ∀ i, w i ≠ 0)
    (iso : ∀ x ∈ U, ∀ y ∈ U, B w x y = 0)
    (neg : ∀ d, d ≠ 0 → B w (T d) (T d) < 0)
    (orth : ∀ x ∈ U, ∀ d, B w x (T d) = 0)
    (index : (univ.filter fun i => w i < 0).card ≤ finrank ℝ U + finrank ℝ D)
    (y : I → ℝ) (oU : ∀ x ∈ U, B w y x = 0) (oT : ∀ d, B w y (T d) = 0) :
    0 ≤ B w y y ∧ (B w y y = 0 ↔ y ∈ U) := by
  let P : (U × D) →ₗ[ℝ] ({i // w i < 0} → ℝ) :=
    { toFun := fun z i => z.1.val i + T z.2 i
      map_add' := by
        intro a b
        ext i
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, Pi.add_apply]
        ring
      map_smul' := by
        intro c a
        ext i
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
          map_smul, Pi.smul_apply, RingHom.id_apply, smul_add] }
  have nonpos (d) : B w (T d) (T d) ≤ 0 := by
    by_cases e : d = 0
    · simp [e,B]
    exact (neg d e).le
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨u,d⟩ h
    have h0 := LinearMap.mem_ker.mp h
    obtain ⟨hn,he⟩ := B_on_positive w hw (u.val + T d)
      (fun i hi => congrFun h0 ⟨i,hi⟩)
    have eq : B w (u.val + T d) (u.val + T d) = B w (T d) (T d) := by
      rw [B_add_left,B_add_right,B_add_right,iso _ u.property _ u.property,
        orth _ u.property,B_comm w (T d),orth _ u.property,zero_add,zero_add,zero_add]
    rw [eq] at hn he
    have ed : d = 0 := Classical.byContradiction fun hne => (neg d hne).not_ge hn
    have eu := he (le_antisymm (nonpos d) hn)
    rw [ed,map_zero,add_zero] at eu
    change (u,d) = (0,0)
    exact Prod.ext (Subtype.ext eu) ed
  have dim : finrank ℝ (U × D) = finrank ℝ ({i // w i < 0} → ℝ) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    rw [finrank_prod,finrank_pi,Fintype.card_subtype]
    exact index
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨⟨u,d⟩,eq⟩ := onto (fun i => -y i)
  obtain ⟨hn,he⟩ := B_on_positive w hw (y + (u.val + T d)) (by
    intro i hi
    have e : u.val i + T d i = -y i := congrFun eq ⟨i,hi⟩
    rw [Pi.add_apply,Pi.add_apply,e,add_neg_cancel])
  have norm : B w (y + (u.val + T d)) (y + (u.val + T d)) = B w y y + B w (T d) (T d) := by
    simp only [B_add_left,B_add_right,iso _ u.property _ u.property,
      oU _ u.property,oT,orth _ u.property,B_comm w u.val y,B_comm w (T d) y,
      B_comm w (T d) u.val,zero_add,add_zero]
  rw [norm] at hn he
  refine ⟨by linarith [nonpos d],⟨fun h => ?_,fun h => iso _ h _ h⟩⟩
  have ed : d = 0 := by
    by_contra hne
    linarith [neg d hne]
  have e := he (by linarith [nonpos d])
  rw [ed,map_zero,add_zero] at e
  rw [eq_neg_of_add_eq_zero_left e]
  exact U.neg_mem u.property

theorem diagonal_inertia (w : I → ℝ) (U N : Submodule ℝ (I → ℝ))
    (hw : ∀ i, w i ≠ 0) (iso : ∀ x ∈ U, ∀ y ∈ U, B w x y = 0)
    (neg : ∀ x ∈ N, x ≠ 0 → B w x x < 0)
    (orth : ∀ x ∈ U, ∀ y ∈ N, B w x y = 0)
    (index : (univ.filter fun i => w i < 0).card = finrank ℝ U + finrank ℝ N)
    (y : I → ℝ) (oU : ∀ x ∈ U, B w y x = 0) (oN : ∀ x ∈ N, B w y x = 0) :
    0 ≤ B w y y ∧ (B w y y = 0 ↔ y ∈ U) :=
  diagonal_inertia_map w U N.subtype hw iso
    (fun d ne => neg d d.property fun e => ne (Subtype.ext e))
    (fun x hx d => orth x hx d d.property) index.le y oU (fun d => oN d d.property)

open scoped Matrix

private theorem negative_domain {J : Type} [Fintype J]
    (M : Matrix J J ℝ) (h : J → ℝ)
    (prim : ∀ f, f ⬝ᵥ M *ᵥ h = 0 →
      f ⬝ᵥ M *ᵥ f ≤ 0 ∧ (f ⬝ᵥ M *ᵥ f = 0 ↔ M *ᵥ f = 0)) :
    ∃ D : Submodule ℝ (J → ℝ),
      Fintype.card J ≤ finrank ℝ M.mulVecLin.ker + finrank ℝ D + 1 ∧
      ∀ f ∈ D, f ≠ 0 → f ⬝ᵥ M *ᵥ f < 0 := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl M.mulVecLin.ker
  let l : (J → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x ⬝ᵥ M *ᵥ h
      map_add' := fun x y => add_dotProduct x y (M *ᵥ h)
      map_smul' := fun c x => smul_dotProduct c x (M *ᵥ h) }
  refine ⟨W ⊓ l.ker,?_,?_⟩
  · have dim := Submodule.finrank_add_eq_of_isCompl hW
    have lk := l.finrank_range_add_finrank_ker
    have lr := Submodule.finrank_le l.range
    have add := Submodule.finrank_sup_add_finrank_inf_eq W l.ker
    have bound := Submodule.finrank_le (W ⊔ l.ker)
    rw [finrank_self] at lr
    rw [finrank_pi] at dim lk bound
    omega
  intro f hf ne
  obtain ⟨fw,fk⟩ := Submodule.mem_inf.mp hf
  have p := prim f (LinearMap.mem_ker.mp fk)
  apply lt_of_le_of_ne p.1
  intro e
  have zero : f ∈ M.mulVecLin.ker := LinearMap.mem_ker.mpr (p.2.mp e)
  exact ne (Submodule.disjoint_def.mp hW.disjoint f zero fw)

/-- Pass from the signature estimate for a support matrix to positivity
on primitive classes. For a four-dimensional fan on n rays, the dimension
test reads 2(n-4) + 4 + 1 ≤ (n-3) + n. -/
theorem support_inertia {J : Type} [Fintype J]
    (w : I → ℝ) (U : Submodule ℝ (I → ℝ))
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (M : Matrix J J ℝ) (h : J → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (iso : ∀ x ∈ U, ∀ y ∈ U, B w x y = 0)
    (orth : ∀ x ∈ U, ∀ f, B w x (T f) = 0)
    (gram : ∀ f, B w (T f) (T f) = f ⬝ᵥ M *ᵥ f)
    (prim : ∀ f, f ⬝ᵥ M *ᵥ h = 0 →
      f ⬝ᵥ M *ᵥ f ≤ 0 ∧ (f ⬝ᵥ M *ᵥ f = 0 ↔ M *ᵥ f = 0))
    (index : (univ.filter fun i => w i < 0).card + finrank ℝ M.mulVecLin.ker + 1 ≤
      finrank ℝ U + Fintype.card J)
    (y : I → ℝ) (oU : ∀ x ∈ U, B w y x = 0) (oT : ∀ f, B w y (T f) = 0) :
    0 ≤ B w y y ∧ (B w y y = 0 ↔ y ∈ U) := by
  obtain ⟨D,dim,neg⟩ := negative_domain M h prim
  have size : (univ.filter fun i => w i < 0).card ≤ finrank ℝ U + finrank ℝ D := by
    omega
  refine diagonal_inertia_map w U (T.domRestrict D) hw iso ?_
    (fun x hx d => orth x hx d.val) size y oU (fun d => oT d.val)
  intro d ne
  rw [LinearMap.domRestrict_apply,gram]
  exact neg d.val d.property fun e => ne (Subtype.ext e)

end SixFlags.Stress
