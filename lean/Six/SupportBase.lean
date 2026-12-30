import Six.Inertia
import Six.Support

/-!
# The planar base case

On a two-dimensional fan the two extreme cones of the shell order are
the only positive terms in the localization pairing. A constant column
and a positive support column exhaust this positive index. Every
primitive column therefore has nonpositive square, with equality
precisely for constant columns.
-/
noncomputable section
open Finset Matrix Module
namespace SixFlags.Stress
variable {I S : Type} [Fintype I] [Fintype S]

private theorem base_smul (w x y : S → ℝ) (a b : ℝ) :
    B (-w) (a • x) (b • y) = -(a * b * B w x y) := by
  simp only [B, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun s _ => by ring

private theorem base_square (w x : S → ℝ) : B (-w) x x = -B w x x := by
  simpa using base_smul w x x 1 1

/-- Linear forms give constant columns. On a planar fan these are all
the null vectors. -/
theorem plane_primitive (w : S → ℝ) (T : (I → ℝ) →ₗ[ℝ] (S → ℝ)) (M : Matrix I I ℝ)
    (h : I → ℝ) (hw : ∀ s, w s ≠ 0)
    (index : (univ.filter fun s => 0 < w s).card ≤ 2)
    (zero : B w 1 1 = 0) (linear : ∀ f, B w 1 (T f) = 0)
    (gram : ∀ f g, B w (T f) (T g) = f ⬝ᵥ M *ᵥ g)
    (pos : 0 < h ⬝ᵥ M *ᵥ h)
    (f : I → ℝ) (prim : f ⬝ᵥ M *ᵥ h = 0) :
    f ⬝ᵥ M *ᵥ f ≤ 0 ∧ (f ⬝ᵥ M *ᵥ f = 0 ↔ ∃ a : ℝ, T f = a • (1 : S → ℝ)) := by
  let U := Submodule.span ℝ ({1} : Set (S → ℝ))
  let R := LinearMap.toSpanSingleton ℝ (S → ℝ) (T h)
  have hne : (1 : S → ℝ) ≠ 0 := by
    intro e
    have z : T h = 0 := by rw [← one_mul (T h), e, zero_mul]
    rw [← gram, z] at pos
    simp [B] at pos
  have dims : (univ.filter fun s => (-w) s < 0).card ≤ finrank ℝ U + finrank ℝ ℝ := by
    rw [show finrank ℝ U = 1 from finrank_span_singleton hne, finrank_self]
    simpa only [Pi.neg_apply, neg_lt_zero] using index
  have iso (x) (hx : x ∈ U) (y) (hy : y ∈ U) : B (-w) x y = 0 := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [base_smul, zero, mul_zero, neg_zero]
  have neg (a : ℝ) (ha : a ≠ 0) : B (-w) (R a) (R a) < 0 := by
    change B (-w) (a • T h) (a • T h) < 0
    rw [base_smul, gram, neg_lt_zero]
    exact mul_pos (mul_self_pos.mpr ha) pos
  have orth (x) (hx : x ∈ U) (a) : B (-w) x (R a) = 0 := by
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
    change B (-w) (b • 1) (a • T h) = 0
    rw [base_smul, linear, mul_zero, neg_zero]
  have ou (x) (hx : x ∈ U) : B (-w) (T f) x = 0 := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [B_comm, ← one_smul ℝ (T f), base_smul, linear, mul_zero, neg_zero]
  have or' (a) : B (-w) (T f) (R a) = 0 := by
    change B (-w) (T f) (a • T h) = 0
    rw [← one_smul ℝ (T f), base_smul, gram, prim, mul_zero, neg_zero]
  have ans := diagonal_inertia_map (-w) U R
    (fun s => neg_ne_zero.mpr (hw s)) iso neg orth dims (T f) ou or'
  rw [base_square, gram, neg_eq_zero, neg_nonneg] at ans
  exact ⟨ans.1, ans.2.trans (Submodule.mem_span_singleton.trans
    (exists_congr fun _ => eq_comm))⟩

/-- Base of the support induction, with the matrix formulation of the
equality case. The proof works on a pullback from the link as well. -/
theorem support_plane (w : S → ℝ) (T : (I → ℝ) →ₗ[ℝ] (S → ℝ)) (M : Matrix I I ℝ)
    (h : I → ℝ) (hw : ∀ s, w s ≠ 0)
    (index : (univ.filter fun s => 0 < w s).card ≤ 2)
    (zero : B w 1 1 = 0) (linear : ∀ f, B w 1 (T f) = 0)
    (gram : ∀ f g, B w (T f) (T g) = f ⬝ᵥ M *ᵥ g)
    (pos : 0 < h ⬝ᵥ M *ᵥ h)
    (f : I → ℝ) (prim : f ⬝ᵥ M *ᵥ h = 0) :
    f ⬝ᵥ M *ᵥ f ≤ 0 ∧ (f ⬝ᵥ M *ᵥ f = 0 ↔ M *ᵥ f = 0) := by
  obtain ⟨le, eq⟩ := plane_primitive w T M h hw index zero linear gram pos f prim
  refine ⟨le, ?_, fun mf => by rw [mf, dotProduct_zero]⟩
  intro z
  obtain ⟨a, ha⟩ := eq.mp z
  refine dotProduct_eq_zero _ fun y => ?_
  rw [dotProduct_comm, ← gram, ha, B_comm]
  have e := base_smul w 1 (T y) a 1
  rw [one_smul, linear, mul_zero, neg_zero] at e
  simpa [B] using e

/-- The global forms are determined by their values on one maximal cone.
The coordinate test asks only for a dual basis on the cone. -/
theorem determined_on_cone (F : Submodule ℝ (I → ℝ)) (s : Finset I)
    (dim : finrank ℝ F ≤ s.card)
    (coord : ∀ i ∈ s, ∃ f ∈ F, f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0)
    {x y : I → ℝ} (hx : x ∈ F) (hy : y ∈ F) (same : ∀ i ∈ s, x i = y i) : x = y := by
  classical
  let ev : F →ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun v i => v.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have onto : Function.Surjective ev := by
    intro z
    choose f hf one zero using (fun i : ↥s => coord i.val i.property)
    refine ⟨⟨∑ i : ↥s, z i • f i, Submodule.sum_mem _ fun i _ => F.smul_mem (z i) (hf i)⟩, ?_⟩
    ext j
    change (∑ i : ↥s, z i • f i) j.val = z j
    rw [Finset.sum_apply, sum_eq_single j]
    · rw [Pi.smul_apply, one, smul_eq_mul, mul_one]
    · intro i _ ne
      rw [Pi.smul_apply, zero i j.val j.property (fun eq => ne (Subtype.ext eq.symm)), smul_zero]
    · simp
  have eq : finrank ℝ F = finrank ℝ (↥s → ℝ) := by
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective onto)
    rw [finrank_pi, Fintype.card_coe]
    exact dim
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr onto
  exact congrArg Subtype.val (inj (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (funext fun i => same i.val i.property))

/-- Glue local forms along the positive edges. The intersection of two
adjacent stars contains a maximal cone, so a compatible choice of forms
agrees everywhere by connectedness. -/
theorem SupportLinks.kernel_le {M : Matrix I I ℝ} {h : I → ℝ} {C : I → Matrix I I ℝ}
    (links : SupportLinks M h C) (hp : ∀ i, 0 < h i)
    (conn : ∀ f : I → ℝ, (∀ i j, 0 < M i j → f i = f j) → ∃ c, ∀ i, f i = c)
    (F : Submodule ℝ (I → ℝ)) (star : I → Set I) (self : ∀ i, i ∈ star i)
    (localForm : ∀ i x, C i *ᵥ x = 0 → ∃ f ∈ F, ∀ k ∈ star i, f k = x k)
    (overlap : ∀ i j, i ≠ j → 0 < M i j →
      ∃ s : Finset I, (∀ k ∈ s, k ∈ star i ∩ star j) ∧ finrank ℝ F ≤ s.card ∧
        ∀ k ∈ s, ∃ f ∈ F, f k = 1 ∧ ∀ l ∈ s, l ≠ k → f l = 0) :
    M.mulVecLin.ker ≤ F := by
  intro x hx
  rcases isEmpty_or_nonempty I with emp | nonemp
  · rw [show x = 0 from funext fun i => isEmptyElim i]
    exact F.zero_mem
  obtain ⟨a⟩ := nonemp
  have null := (links.kernel_iff hp x).mp (LinearMap.mem_ker.mp hx)
  choose f hf agree using (fun i => localForm i x (null i))
  have same (i j : I) (ij : 0 < M i j) : f i = f j := by
    by_cases e : i = j
    · rw [e]
    obtain ⟨s, both, dim, coord⟩ := overlap i j e ij
    exact determined_on_cone F s dim coord (hf i) (hf j) fun k hk =>
      (agree i k (both k hk).1).trans (agree j k (both k hk).2).symm
  have eq : f a = x := by
    ext k
    obtain ⟨c,hc⟩ := conn (fun i => f i k) (fun i j hij => congrFun (same i j hij) k)
    exact ((hc a).trans (hc k).symm).trans (agree k k (self k))
  exact eq ▸ hf a

end SixFlags.Stress
