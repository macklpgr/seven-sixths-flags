import Six.Determinant
import Six.Stars
import Six.Strict

/-! The five-dimensional localization data on the actual chambers. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Chambers
open Cubic Trace Spokes
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6} [Fintype L]
  {E : Type} [AddCommGroup E] [Module ℝ E] (r : g.Realization E)
  {h : L → ℝ} {q : Chamber g → Dual ℝ E} {z : E}

theorem walls (B : Basis (Fin 6) ℝ E) (S : Strict r h q) (gen : Generic r z)
    (inj : Function.Injective (o q z)) : WallCancellation (x r z) (weight r B z) 4 := by
  intro D dim meet
  obtain ⟨s,t,i,j,ne,adj,hi,hj,hs,ht,l,p⟩ := two_sides r S gen inj dim meet
  exact ⟨s,t,ne,adj,wall_cancel r B gen s t i j D hi hj hs ht l p⟩

def shell (B : Basis (Fin 6) ℝ E) (S : Strict r h q) (gen : Generic r z)
    (inj : Function.Injective (o q z)) : Shell L (Chamber g) where
  x := x r z
  w := weight r B z
  nz := weight_ne r B z
  o := o q z
  inj := inj
  size := size r gen
  sep := S.sep r gen
  earlier := S.earlier r gen
  forms := forms r
  const := fun _ => const r z
  coord := coord r gen
  four := four_of_walls (walls r B S gen inj) (size r gen) (forms r)
    (fun _ => const r z) (coord r gen)

structure Valid (A : Shell L (Chamber g)) : Prop where
  col : ∀ s i, A.x i s ≠ 0 ↔ live s i
  linear : A.forms = forms r
  sign : ∀ s, 0 < A.w s * ∏ i ∈ raysAt A.x s, A.x i s

theorem valid_shell (B : Basis (Fin 6) ℝ E) (S : Strict r h q) (gen : Generic r z)
    (inj : Function.Injective (o q z)) : Valid r (shell r B S gen inj) := by
  refine ⟨x_ne r gen,rfl,fun s => ?_⟩
  change 0 < weight r B z s * ∏ i ∈ raysAt (x r z) s, x r z i s
  have ne : (∏ i ∈ raysAt (x r z) s, x r z i s) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ m => (mem_filter.mp m).2
  rw [weight,mul_inv,inv_mul_cancel_right₀ ne]
  exact inv_pos.mpr (volume_pos _ _ _)

theorem valid_exists [FiniteDimensional ℝ E] : ∃ A, Valid r A := by
  obtain ⟨h,q,S⟩ := strict_exists r
  obtain ⟨z,gen,inj,_⟩ := S.generic r ∅
  exact ⟨_,valid_shell r (finBasisOfFinrankEq ℝ E r.dim) S gen inj⟩

variable {r} {A : Shell L (Chamber g)} (V : Valid r A)
include V

theorem Valid.actual : Actual r (A.relabel (labels g)) where
  live_col s i := V.col s (labels g i)
  linear := by
    rintro _ ⟨f,hf,rfl⟩
    rw [V.linear] at hf
    obtain ⟨l,_,eq⟩ := hf
    exact ⟨l,fun i => eq _⟩
  spatial l hl := by
    refine ⟨fun i => l (point r i),?_,rfl⟩
    rw [V.linear]
    exact ⟨l,hl,fun i => rfl⟩

theorem Valid.unit : ∃ f, eval A.x f = 1 := by
  rcases isEmpty_or_nonempty (Chamber g) with empty|nonemp
  · exact ⟨0,funext fun i => isEmptyElim i⟩
  obtain ⟨s⟩ := nonemp
  have ne := (V.col s (ray s 0)).mpr ⟨0,by decide,rfl⟩
  obtain ⟨f,hf,one,fz⟩ := A.coord s _ ne
  obtain ⟨c,hc⟩ := A.const f hf
  have cn : c ≠ 0 := by
    rw [← hc s,eval,sum_eq_single (ray s 0),one,one_mul]
    · exact ne
    · intro i _ h
      by_cases zi : A.x i s = 0
      · simp [zi]
      simp [fz i zi h]
    simp
  refine ⟨c⁻¹ • f,funext fun t => ?_⟩
  simp only [eval,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  exact (congrArg (c⁻¹ * ·) (hc t)).trans (inv_mul_cancel₀ cn)

end SixFlags.Chambers
