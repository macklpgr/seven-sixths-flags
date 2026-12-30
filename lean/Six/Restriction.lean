import Six.Limit

/-!
# Restriction to active rays

Positive index descends to any principal submatrix. Conversely, if the
selected columns span the image of a symmetric matrix, the restricted
form detects both its positive index and the kernel relations among the
selected columns. This allows support induction on the active rays.
-/

noncomputable section
open Finset Matrix
open scoped Classical
namespace SixFlags.Stress
variable {I J : Type*} [Fintype I] [Fintype J] {M : Matrix I I ℝ}

/-- Extension by zero for an injection. For a general map, sum the
entries over each fiber. -/
def pushVec (e : J → I) (x : J → ℝ) : I → ℝ := fun i => ∑ j, if e j = i then x j else 0

omit [Fintype I] in
theorem pushVec_at {e : J → I} (inj : Function.Injective e) (x : J → ℝ) (j : J) :
    pushVec e x (e j) = x j := by
  simp [pushVec,inj.eq_iff]

omit [Fintype I] in
theorem pushVec_outside (e : J → I) (x : J → ℝ) {i : I} (out : i ∉ Set.range e) :
    pushVec e x i = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (fun eq => out ⟨j,eq⟩)

omit [Fintype I] in
theorem pushVec_of_support {e : J → I} (inj : Function.Injective e) {x : I → ℝ}
    (out : ∀ i, i ∉ Set.range e → x i = 0) : pushVec e (x ∘ e) = x := by
  ext i
  by_cases mem : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := mem
    exact pushVec_at inj _ _
  rw [pushVec_outside _ _ mem,out _ mem]

theorem pushVec_dot (e : J → I) (x : J → ℝ) (y : I → ℝ) :
    pushVec e x ⬝ᵥ y = x ⬝ᵥ (y ∘ e) := by
  simp only [dotProduct,pushVec,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp

theorem submatrix_mul_push (M : Matrix I I ℝ) (e : J → I) (x : J → ℝ) :
    M.submatrix e e *ᵥ x = (M *ᵥ pushVec e x) ∘ e := by
  ext j
  change (M (e j) ∘ e) ⬝ᵥ x = M (e j) ⬝ᵥ pushVec e x
  rw [dotProduct_comm, ← pushVec_dot, dotProduct_comm]

theorem submatrix_pair (M : Matrix I I ℝ) (e : J → I) (x y : J → ℝ) :
    x ⬝ᵥ M.submatrix e e *ᵥ y = pushVec e x ⬝ᵥ M *ᵥ pushVec e y := by
  rw [pushVec_dot,submatrix_mul_push]

theorem OnePositive.submatrix (one : OnePositive M) (e : J → I) :
    OnePositive (M.submatrix e e) := by
  intro p hp x orth
  rw [submatrix_pair] at hp orth ⊢
  exact one _ hp _ orth

/-- If the selected columns span the image, a kernel relation between
the restricted columns holds in the entire matrix as well. -/
theorem submatrix_kernel (sym : M.IsSymm) (e : J → I)
    (cover : ∀ x, ∃ y, M *ᵥ x = M *ᵥ pushVec e y) (y : J → ℝ) :
    M.submatrix e e *ᵥ y = 0 ↔ M *ᵥ pushVec e y = 0 := by
  constructor
  · intro ker
    refine dotProduct_eq_zero _ fun x => ?_
    obtain ⟨v,hv⟩ := cover x
    rw [dotProduct_comm, sym.dotProduct_mulVec_comm, hv,
      sym.dotProduct_mulVec_comm, ← submatrix_pair, ker, dotProduct_zero]
  intro ker
  rw [submatrix_mul_push,ker]
  rfl

/-- A positive direction among the selected rays is also enough to
detect their kernel relations, even without a spanning hypothesis. -/
theorem OnePositive.submatrix_kernel_of_pos (one : OnePositive M) (sym : M.IsSymm)
    (e : J → I) {p : J → ℝ} (pos : 0 < p ⬝ᵥ M.submatrix e e *ᵥ p) (y : J → ℝ) :
    M.submatrix e e *ᵥ y = 0 ↔ M *ᵥ pushVec e y = 0 := by
  constructor
  · intro ker
    rw [submatrix_pair] at pos
    apply one.kernel sym pos
    · rw [sym.dotProduct_mulVec_comm,← submatrix_pair,ker,dotProduct_zero]
    rw [← submatrix_pair,ker,dotProduct_zero]
  intro ker
  rw [submatrix_mul_push,ker]
  rfl

theorem OnePositive.of_submatrix (sym : M.IsSymm) (e : J → I)
    (cover : ∀ x, ∃ y, M *ᵥ x = M *ᵥ pushVec e y)
    (one : OnePositive (M.submatrix e e)) : OnePositive M := by
  have pair (x y : I → ℝ) (a b : J → ℝ)
      (hx : M *ᵥ x = M *ᵥ pushVec e a) (hy : M *ᵥ y = M *ᵥ pushVec e b) :
      x ⬝ᵥ M *ᵥ y = a ⬝ᵥ M.submatrix e e *ᵥ b := by
    rw [hy,sym.dotProduct_mulVec_comm,hx,sym.dotProduct_mulVec_comm,submatrix_pair]
  intro p pos x orth
  obtain ⟨b,hb⟩ := cover p
  obtain ⟨a,ha⟩ := cover x
  rw [pair p p b b hb hb] at pos
  rw [pair x p a b ha hb] at orth
  rw [pair x x a a ha ha]
  exact one b pos a orth

omit [Fintype I] in
theorem pushVec_finset (S : Finset I) {x : I → ℝ} (outside : ∀ i, i ∉ S → x i = 0) :
    pushVec (fun j : ↥S => j.val) (fun j => x j.val) = x :=
  pushVec_of_support Subtype.val_injective fun i hi =>
    outside i (fun mem => hi ⟨⟨i,mem⟩,rfl⟩)

/-- In a support induction, rays with zero coefficients need not be
included in the positive graph. It suffices that the active columns
span the image and that the support hypotheses hold there. -/
theorem OnePositive.of_active (sym : M.IsSymm) (S : Finset I) (nonempty : S.Nonempty)
    (B : I → Matrix I I ℝ) (h a : I → ℝ)
    (cover : ∀ x, ∃ y : I → ℝ, (∀ i, i ∉ S → y i = 0) ∧ M *ᵥ x = M *ᵥ y)
    (outside : ∀ i, i ∉ S → a i = 0) (pos : ∀ i ∈ S, 0 < a i)
    (replace : M *ᵥ a = M *ᵥ h) (expand : M = ∑ i, a i • B i)
    (bs : ∀ i ∈ S, (B i).IsSymm) (one : ∀ i ∈ S, OnePositive (B i))
    (restrict : ∀ i ∈ S, B i *ᵥ a = M i) (mh : ∀ i ∈ S, 0 < (M *ᵥ h) i)
    (off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ M i j)
    (conn : ∀ f : ↥S → ℝ, (∀ i j : ↥S, 0 < M i.val j.val → f i = f j) →
      ∃ c, ∀ i, f i = c) :
    OnePositive M := by
  let e := fun i : ↥S => i.val
  let N := M.submatrix e e
  let p := fun i : ↥S => a i.val
  let C := fun i : ↥S => (B i.val).submatrix e e
  have ns : N.IsSymm := sym.submatrix e
  have np (i : ↥S) : 0 < (N *ᵥ p) i := by
    rw [show N = M.submatrix e e from rfl, submatrix_mul_push,
      show pushVec e p = a from pushVec_finset S outside, replace]
    exact mh _ i.property
  have pp (i : ↥S) : 0 < p i := pos _ i.property
  have nn (i j : ↥S) (ne : i ≠ j) : 0 ≤ N i j :=
    off _ i.property _ j.property (fun eq => ne (Subtype.ext eq))
  have row (i : ↥S) : C i *ᵥ p = N i := by
    rw [show C i = (B i.val).submatrix e e from rfl,submatrix_mul_push,
        show pushVec e p = a from pushVec_finset S outside,restrict i.val i.property]
    rfl
  have sum : N = ∑ i : ↥S, p i • C i := by
    have restricted : M = ∑ i : ↥S, a i.val • B i.val := by
      rw [expand,← sum_subset (subset_univ S) (f := fun i => a i • B i)
        (fun i _ n => by rw [outside _ n,zero_smul])]
      exact sum_subtype S (fun _ => Iff.rfl) (fun i => a i • B i)
    ext j k
    simp only [N,restricted,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply]
    rfl
  have cs (i : ↥S) : (C i).IsSymm := (bs _ i.property).submatrix e
  have links : SupportLinks N p C := by
    refine ⟨cs,row,sum,?_⟩
    intro i x orth
    have ci : OnePositive (C i) := (one _ i.property).submatrix e
    have cp : 0 < p ⬝ᵥ C i *ᵥ p := by
      rw [row,dotProduct_comm]
      exact np i
    exact ⟨ci p cp x orth,ci.kernel (cs i) cp orth,fun hx => by rw [hx,dotProduct_zero]⟩
  have lift : ∀ x, ∃ y, M *ᵥ x = M *ᵥ pushVec e y := by
    intro x
    obtain ⟨y,hy,eq⟩ := cover x
    exact ⟨fun i => y i.val,by rw [show pushVec e (fun i => y i.val) = y from
      pushVec_finset S hy,eq]⟩
  have posN : 0 < p ⬝ᵥ N *ᵥ p := by
    obtain ⟨i,hi⟩ := nonempty
    exact sum_pos (fun j _ => mul_pos (pp j) (np j)) ⟨⟨i,hi⟩,mem_univ _⟩
  exact of_submatrix sym e lift (of_primitive ns posN
    (fun x hx => (support_of_links ns nn conn pp np links x hx).1))

end SixFlags.Stress
