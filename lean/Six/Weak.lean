import Six.FanData
import Six.LocalIndex
import Six.Derivative
import Six.Restriction

/-!
# Support forms on a coarser fan

The link matrix on a relabelled star is a principal submatrix of the
second power of the support column, localized at the chosen ray.
Perturbing a coarse support by a positive multiple of a strict one lets
us pass the primitive inequality to the coarse fan.
-/

noncomputable section
open scoped Classical Matrix Topology
open Finset Module Kalai Filter
namespace SixFlags.Trace.Shell
open Stress
variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M] (A : Shell I M)

theorem eval_relabel (e : J ≃ I) (h : I → ℝ) :
    eval (A.relabel e).x (h ∘ e) = eval A.x h :=
  funext fun s => e.sum_comp (fun i => h i * A.x i s)

theorem unit_relabel (e : J ≃ I) (unit : ∃ f, eval A.x f = 1) :
    ∃ f, eval (A.relabel e).x f = 1 := by
  obtain ⟨f,hf⟩ := unit
  exact ⟨f ∘ e,(A.eval_relabel e f).trans hf⟩

theorem sign_relabel (e : J ≃ I) (sign : ∀ s, 0 < A.w s * ∏ i ∈ raysAt A.x s, A.x i s) :
    ∀ s, 0 < (A.relabel e).w s * ∏ j ∈ raysAt (A.relabel e).x s, (A.relabel e).x j s := by
  intro s
  have eq : (∏ j ∈ raysAt (A.relabel e).x s, (A.relabel e).x j s) =
      ∏ i ∈ raysAt A.x s, A.x i s := by
    simp only [raysAt,prod_filter]
    exact e.prod_comp (fun i => if A.x i s ≠ 0 then A.x i s else 1)
  rw [eq]
  exact sign s

theorem gram_relabel (e : J ≃ I) (i : J) (h : I → ℝ) :
    (A.relabel e).gram i (h ∘ e) =
      (A.mat {e i} h 2).submatrix (fun j : (A.relabel e).Adj i => e j.val)
        (fun k : (A.relabel e).Adj i => e k.val) := by
  ext j k
  rw [gram, Matrix.of_apply, ← (A.relabel e).localize, A.eval_relabel,
    Matrix.submatrix_apply, mat, Matrix.of_apply]
  refine sum_congr rfl fun s _ => ?_
  simp only [Pi.mul_apply,mass,prod_singleton,relabel]
  ring

theorem link_relabel (e : J ≃ I) (i : J) (h : I → ℝ)
    (active : Nonempty (A.Star (e i))) (unit : ∃ f, eval A.x f = 1)
    (sign : ∀ s, 0 < A.w s * ∏ j ∈ raysAt A.x s, A.x j s)
    (one : OnePositive (A.mat {e i} h 2))
    (ker : finrank ℝ ((A.relabel e).gram i (h ∘ e)).mulVecLin.ker ≤ 4)
    (p : (A.relabel e).Adj i → ℝ)
    (pos : 0 < p ⬝ᵥ (A.relabel e).gram i (h ∘ e) *ᵥ p) :
    Nonempty ((A.relabel e).Link (h ∘ e) i) := by
  have index : OnePositive ((A.relabel e).gram i (h ∘ e)) := by
    rw [A.gram_relabel]
    exact one.submatrix _
  apply (A.relabel e).link_of_gram i _ active (A.unit_relabel e unit)
    (A.sign_relabel e sign) ker p
  intro x orth
  refine ⟨index p pos x orth,index.kernel ((A.relabel e).gram_symm i _) pos orth,?_⟩
  intro hx
  rw [hx,dotProduct_zero]

theorem mat_tendsto (D : Finset I) (h k : I → ℝ) (n : ℕ) (i j : I) :
    Tendsto (fun t : ℝ => A.mat D (h + t • k) n i j) (𝓝[>] 0) (𝓝 (A.mat D h n i j)) := by
  have cont : Continuous (fun t : ℝ => A.mat D (h + t • k) n i j) := by
    simp only [mat,Matrix.of_apply,mass,eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine continuous_finsetSum _ fun s _ => Continuous.mul (Continuous.mul
      (continuous_const.mul (Continuous.pow ?_ n)) continuous_const) continuous_const
    exact continuous_finsetSum _ fun _ _ =>
      (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
  simpa using (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto

end SixFlags.Trace.Shell

namespace SixFlags.Chambers
open Cubic Trace Stress
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] {r : g.Realization E}
  {h k : L → ℝ} {q u : Chamber g → Dual ℝ E}

theorem Coarse.perturb (c : Coarse r h q) (S : Strict r k u) {t : ℝ} (ht : 0 < t) :
    Strict r (h + t • k) (q + t • u) := by
  intro s
  simp only [Pi.add_apply,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  refine ⟨by rw [(c s).1,(S s).1,mul_zero,add_zero],fun i hi => ?_⟩
  obtain ⟨le,eq⟩ := (c s).2 i hi
  obtain ⟨le',eq'⟩ := (S s).2 i hi
  refine ⟨add_le_add le (mul_le_mul_of_nonneg_left le' ht.le),?_,?_⟩
  · intro hit
    by_contra outside
    have lt := lt_of_le_of_ne le' (mt eq'.mp outside)
    exact (add_lt_add_of_le_of_lt le (mul_lt_mul_of_pos_left lt ht)).ne hit
  intro hit
  rw [eq.mpr (.inl hit),eq'.mpr hit]

/-- The limiting support may be linear across a former wall. Only the
non-strict index bound is passed to the limit. -/
theorem Coarse.onePositive [Fintype L] {A : Shell L (Chamber g)} (c : Coarse r h q)
    {D : Finset L} {n : ℕ}
    (strict : ∀ h' q', Strict r h' q' → OnePositive (A.mat D h' n)) :
    OnePositive (A.mat D h n) := by
  obtain ⟨k,u,S⟩ := strict_exists r
  refine OnePositive.of_tendsto (N := fun t : ℝ => A.mat D (h + t • k) n)
    (A.mat_tendsto D h k n) ?_
  exact eventually_mem_nhdsWithin.mono fun t ht => strict _ _ (c.perturb S ht)

end SixFlags.Chambers
