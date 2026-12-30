import Six.Signs
import Six.Links
import Six.Moments

/-!
# The support form on a star

Deleting the fixed ray leaves four active coordinates. A shell order
on the whole fan restricts to an order on this star. Count the negative
weights there, using all restricted linear columns for the isotropic
space and the adjacent columns for the support matrix.
-/

noncomputable section
open Finset Module
open scoped Classical Matrix
namespace SixFlags.Trace.Shell
open Stress
variable {I M : Type} [Fintype I] [Fintype M] (A : Shell I M)

abbrev Adj (i : I) := {j : I // j ≠ i ∧ ∃ s, A.x i s ≠ 0 ∧ A.x j s ≠ 0}

def column (i : I) (j : A.Adj i) := A.restrict i (A.x j.val)

def gram (i : I) (h : I → ℝ) : Matrix (A.Adj i) (A.Adj i) ℝ :=
  Matrix.of fun j k => B (A.weights i)
    (A.restrict i (eval A.x h * A.x j.val))
    (A.restrict i (eval A.x h * A.x k.val))

theorem gram_symm (i : I) (h : I → ℝ) : (A.gram i h).IsSymm := by
  ext j k
  exact B_comm _ _ _

def linearColumns (i : I) : (I → ℝ) →ₗ[ℝ] (A.Star i → ℝ) where
  toFun f := A.restrict i (eval A.x f)
  map_add' f g := by ext; simp only [restrict,eval,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c f := by
    ext
    simp only [restrict,eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

theorem column_mem (i : I) (j : A.Adj i) : A.column i j ∈ (A.linearColumns i).range := by
  refine ⟨fun k => if k = j.val then 1 else 0,?_⟩
  ext s
  change eval A.x _ s.val = A.x j.val s.val
  simp [eval]

theorem constant_mem (unit : ∃ f, eval A.x f = 1) (i : I) :
    (1 : A.Star i → ℝ) ∈ (A.linearColumns i).range := by
  obtain ⟨f,hf⟩ := unit
  exact ⟨f,show A.restrict i (eval A.x f) = 1 by rw [hf]; rfl⟩

def products (i : I) (h : I → ℝ) : (A.Adj i → ℝ) →ₗ[ℝ] (A.Star i → ℝ) where
  toFun f := ∑ j : A.Adj i, f j • A.restrict i (eval A.x h * A.x j.val)
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply,smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul]

theorem products_lift (i : I) (h : I → ℝ) (f : A.Adj i → ℝ) :
    ∃ g : I → ℝ, A.products i h f = A.restrict i (eval A.x h * eval A.x g) := by
  let g : I → ℝ := fun k => ∑ j : A.Adj i, if j.val = k then f j else 0
  refine ⟨g,funext fun s => ?_⟩
  have eq : eval A.x g s.val = ∑ j : A.Adj i, f j * A.x j.val s.val := by
    simp only [eval,g,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp
  change (∑ j : A.Adj i, f j • A.restrict i (eval A.x h * A.x j.val)) s =
    eval A.x h s.val * eval A.x g s.val
  rw [eq,mul_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem products_gram (i : I) (h : I → ℝ) (f g : A.Adj i → ℝ) :
    B (A.weights i) (A.products i h f) (A.products i h g) = f ⬝ᵥ A.gram i h *ᵥ g := by
  let v := fun j : A.Adj i => A.restrict i (eval A.x h * A.x j.val)
  change B (A.weights i) (∑ j, f j • v j) (∑ j, g j • v j) =
    ∑ j, f j * (∑ k, B (A.weights i) (v j) (v k) * g k)
  simp only [B,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun s _ => by ring

/-- The active link rays are the old active rays with the center removed. -/
theorem column_rays (i : I) (s : A.Star i) :
    (raysAt (A.column i) s).map (Function.Embedding.subtype _) =
      (raysAt A.x s.val).erase i := by
  ext j
  rw [mem_map,mem_erase]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k.property.1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩⟩
  rintro ⟨ne,hj⟩
  have nz := (mem_filter.mp hj).2
  exact ⟨⟨j,ne,s.val,s.property,nz⟩,mem_filter.mpr ⟨mem_univ _,nz⟩,rfl⟩

theorem column_size (i : I) (s : A.Star i) :
    (posRays (A.column i) s).card + (negRays (A.column i) s).card = 4 := by
  have e := congrArg Finset.card (A.column_rays i s)
  rw [card_map,card_erase_of_mem (show i ∈ raysAt A.x s.val from mem_filter.mpr ⟨mem_univ _,s.property⟩),
      raysAt_card,raysAt_card,A.size] at e
  exact e

theorem column_product (i : I) (s : A.Star i) :
    A.weights i s * (∏ j ∈ raysAt (A.column i) s, A.column i j s) =
      A.w s.val * ∏ j ∈ raysAt A.x s.val, A.x j s.val := by
  have e := mul_prod_erase (raysAt A.x s.val) (fun j => A.x j s.val)
    (mem_filter.mpr ⟨mem_univ i,s.property⟩)
  rw [← A.column_rays i s,prod_map] at e
  rw [weights,mul_assoc,← e]
  rfl

/-- A localized product with four nonzero coordinates is negative as a
weight precisely for an odd number of coordinates of either sign. -/
private theorem parity {J S : Type} [Fintype J] (x : J → S → ℝ) (s : S) (w : ℝ)
    (size : (posRays x s).card + (negRays x s).card = 4)
    (sign : 0 < w * ∏ i ∈ raysAt x s, x i s) :
    w < 0 ↔ (posRays x s).card = 1 ∨ (posRays x s).card = 3 := by
  let P := posRays x s
  let N := negRays x s
  have union : raysAt x s = P ∪ N := by
    ext i
    simp only [raysAt,P,N,posRays,negRays,mem_filter,mem_union,mem_univ,true_and]
    exact ne_iff_lt_or_gt.trans or_comm
  have dis : Disjoint P N := disjoint_left.mpr fun _ p n =>
    (mem_filter.mp p).2.not_gt (mem_filter.mp n).2
  have pos : 0 < ∏ j ∈ P, x j s := prod_pos fun j hj => (mem_filter.mp hj).2
  have neg : 0 < ∏ j ∈ N, -x j s := prod_pos fun j hj => neg_pos.mpr (mem_filter.mp hj).2
  rw [union,prod_union dis] at sign
  rw [prod_neg] at neg
  have factor : 0 < w * (-1 : ℝ)^N.card *
      ((∏ j ∈ P, x j s) * ∏ j ∈ N, x j s)^2 := by
    apply lt_of_lt_of_eq (mul_pos sign (mul_pos pos neg))
    ring
  have test := pos_of_mul_pos_left factor (sq_nonneg _)
  change w < 0 ↔ P.card = 1 ∨ P.card = 3
  change P.card + N.card = 4 at size
  have options : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 ∨ N.card = 3 ∨ N.card = 4 := by omega
  rcases options with e|e|e|e|e <;> rw [e] at test size <;> norm_num at test
  · exact iff_of_false test.not_gt (by omega)
  · exact iff_of_true test (by omega)
  · exact iff_of_false test.not_gt (by omega)
  · exact iff_of_true test (by omega)
  exact iff_of_false test.not_gt (by omega)

theorem column_sign (sign : ∀ s, 0 < A.w s * ∏ j ∈ raysAt A.x s, A.x j s)
    (i : I) (s : A.Star i) :
    A.weights i s < 0 ↔ (posRays (A.column i) s).card = 1 ∨
      (posRays (A.column i) s).card = 3 :=
  parity _ _ _ (A.column_size i s) (by rw [A.column_product]; exact sign _)

/-- A separating ray for two chambers of the star is distinct from i
and is itself a ray of the link. -/
theorem column_sep (i : I) (s t : A.Star i) (lt : A.o s.val < A.o t.val) :
    (∃ j ∈ posRays (A.column i) t, A.column i j s = 0) ∧
    (∃ j ∈ negRays (A.column i) s, A.column i j t = 0) := by
  obtain ⟨⟨j,hj,zj⟩,⟨k,hk,zk⟩⟩ := A.sep s.val t.val lt
  have ji : j ≠ i := fun e => s.property (e ▸ zj)
  have ki : k ≠ i := fun e => t.property (e ▸ zk)
  exact ⟨⟨⟨j,ji,t.val,t.property,hj.ne'⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,zj⟩,
    ⟨k,ki,s.val,s.property,hk.ne⟩,mem_filter.mpr ⟨mem_univ _,hk⟩,zk⟩

theorem star_first (i : I) (active : Nonempty (A.Star i)) :
    ∃ s : A.Star i, posRays (A.column i) s = ∅ := by
  obtain ⟨s,_,least⟩ := univ.exists_min_image (fun t : A.Star i => A.o t.val) univ_nonempty
  refine ⟨s,eq_empty_of_forall_notMem fun j hj => ?_⟩
  have p : 0 < A.x j.val s.val := (mem_filter.mp hj).2
  obtain ⟨t,lt,rest⟩ := A.earlier _ _ p
  exact lt.not_ge (least ⟨t,rest i j.property.1.symm s.property⟩ (mem_univ _))

/-- The fourth moments force a second chamber on every wall. If the
deleted coordinate is negative, separation places that chamber later. -/
theorem later (s : M) (j : I) (neg : A.x j s < 0) :
    ∃ t, A.o s < A.o t ∧ ∀ k, k ≠ j → A.x k s ≠ 0 → A.x k t ≠ 0 := by
  let D := (raysAt A.x s).erase j
  have size : D.card = 4 := by
    have live : j ∈ raysAt A.x s := mem_filter.mpr ⟨mem_univ _,neg.ne⟩
    rw [show D = (raysAt A.x s).erase j from rfl,card_erase_of_mem live,raysAt_card,A.size]
  have cancel : ∑ t, A.w t * (∏ k ∈ D, A.x k t) = 0 := by
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,e⟩ := card_eq_four.mp size
    apply Eq.trans _ (A.four a b c d)
    refine sum_congr rfl fun t _ => ?_
    rw [e,prod_insert (by simp [ab,ac,ad]),prod_insert (by simp [bc,bd]),prod_pair cd]
    ring
  have nonzero : A.w s * (∏ k ∈ D, A.x k s) ≠ 0 :=
    mul_ne_zero (A.nz s) (prod_ne_zero_iff.mpr fun _ hk =>
      (mem_filter.mp (mem_erase.mp hk).2).2)
  by_contra no
  apply nonzero
  refine Eq.trans (sum_eq_single (f := fun t => A.w t * ∏ k ∈ D, A.x k t) s ?_
    (fun e => False.elim (e (mem_univ _)))).symm cancel
  intro t _ ne
  by_contra nz
  have keep (k) (kj : k ≠ j) (ks : A.x k s ≠ 0) : A.x k t ≠ 0 :=
    prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) k
      (mem_erase.mpr ⟨kj,mem_filter.mpr ⟨mem_univ _,ks⟩⟩)
  rcases lt_or_gt_of_ne (A.inj.ne ne) with lt|lt
  · obtain ⟨k,hk,hz⟩ := (A.sep t s lt).1
    exact keep k (fun eq => neg.not_ge (eq ▸ hk.le)) hk.ne' hz
  exact no ⟨t,lt,keep⟩

theorem star_last (i : I) (active : Nonempty (A.Star i)) :
    ∃ t : A.Star i, negRays (A.column i) t = ∅ := by
  obtain ⟨t,_,last⟩ := univ.exists_max_image (fun s : A.Star i => A.o s.val) univ_nonempty
  refine ⟨t,eq_empty_of_forall_notMem fun j hj => ?_⟩
  have n : A.x j.val t.val < 0 := (mem_filter.mp hj).2
  obtain ⟨s,lt,rest⟩ := A.later _ _ n
  exact lt.not_ge (last ⟨s,rest i j.property.1.symm t.property⟩ (mem_univ _))

theorem star_index (i : I) (h : I → ℝ)
    (active : Nonempty (A.Star i)) (unit : ∃ f, eval A.x f = 1)
    (sign : ∀ s, 0 < A.w s * ∏ j ∈ raysAt A.x s, A.x j s)
    (ker : finrank ℝ (A.gram i h).mulVecLin.ker ≤ 4) :
    (univ.filter fun s => A.weights i s < 0).card + finrank ℝ (A.gram i h).mulVecLin.ker + 1 ≤
      finrank ℝ (A.linearColumns i).range + Fintype.card (A.Adj i) := by
  obtain ⟨f,hf⟩ := A.star_first i active
  obtain ⟨l,hl⟩ := A.star_last i active
  exact localization_index (A.column i) (fun s => A.o s.val) (A.weights i)
    (fun _ _ eq => Subtype.ext (A.inj eq)) (A.column_sep i) (A.column_size i)
    (A.column_sign sign i) f l hf hl (A.linearColumns i).range (A.constant_mem unit i)
    (A.column_mem i) (A.gram i h) ker

/-- A support signature for the concrete Gram matrix supplies all the
link data on an active ray. The size test needs only an upper bound on
the dimension of its kernel. -/
theorem link_of_gram (i : I) (h : I → ℝ)
    (active : Nonempty (A.Star i)) (unit : ∃ f, eval A.x f = 1)
    (sign : ∀ s, 0 < A.w s * ∏ j ∈ raysAt A.x s, A.x j s)
    (ker : finrank ℝ (A.gram i h).mulVecLin.ker ≤ 4)
    (lift : A.Adj i → ℝ)
    (prim : ∀ f, f ⬝ᵥ A.gram i h *ᵥ lift = 0 →
      f ⬝ᵥ A.gram i h *ᵥ f ≤ 0 ∧ (f ⬝ᵥ A.gram i h *ᵥ f = 0 ↔ A.gram i h *ᵥ f = 0)) :
    Nonempty (A.Link h i) := by
  refine ⟨{ J := A.Adj i, finite := inferInstance, U := (A.linearColumns i).range
            T := A.products i h, matrix := A.gram i h, lift := lift
            linear := ?_, mult := A.products_lift i h
            gram := fun f => A.products_gram i h f f, prim := prim
            index := A.star_index i h active unit sign ker }⟩
  rintro _ ⟨f,rfl⟩
  exact ⟨f,rfl⟩

/-- The index condition in Link requires a nonempty star. Indeed, on
an empty star all squares vanish. Applying the primitive condition first
to the lift and then to every vector forces the matrix to be zero. -/
theorem link_active {h : I → ℝ} {i : I} (D : A.Link h i) : Nonempty (A.Star i) := by
  by_contra no
  let _ : IsEmpty (A.Star i) := not_nonempty_iff.mp no
  let _ := D.finite
  have zero (f : D.J → ℝ) : f ⬝ᵥ D.matrix *ᵥ f = 0 := by
    rw [← D.gram]
    simp [B]
  have lift := (D.prim D.lift (zero D.lift)).2.mp (zero D.lift)
  have ker : D.matrix.mulVecLin.ker = ⊤ := by
    refine eq_top_iff.mpr fun f _ => ?_
    exact (D.prim f (by rw [lift,dotProduct_zero])).2.mp (zero f)
  have dim := Submodule.finrank_le D.U
  rw [finrank_pi,Fintype.card_eq_zero] at dim
  have idx := D.index
  rw [ker,finrank_top,finrank_pi] at idx
  omega

/-- Unused labels have zero pairing against every pair of columns.
They can be passed directly to the third case of vanish_vertex. -/
theorem empty_star (i : I) (no : ¬ Nonempty (A.Star i)) (y : M → ℝ) (j k : I) :
    A.pairing y i j k = 0 := by
  apply sum_eq_zero
  intro s _
  have zero : A.x i s = 0 := Classical.byContradiction fun nz => no ⟨⟨s,nz⟩⟩
  rw [zero,mul_zero,zero_mul,zero_mul]

theorem link_or_zero (i : I) (h : I → ℝ)
    (unit : ∃ f, eval A.x f = 1)
    (sign : ∀ s, 0 < A.w s * ∏ j ∈ raysAt A.x s, A.x j s)
    (ker : finrank ℝ (A.gram i h).mulVecLin.ker ≤ 4)
    (lift : A.Adj i → ℝ)
    (prim : ∀ f, f ⬝ᵥ A.gram i h *ᵥ lift = 0 →
      f ⬝ᵥ A.gram i h *ᵥ f ≤ 0 ∧ (f ⬝ᵥ A.gram i h *ᵥ f = 0 ↔ A.gram i h *ᵥ f = 0)) :
    Nonempty (A.Link h i) ∨ ∀ y j k, A.pairing y i j k = 0 := by
  by_cases active : Nonempty (A.Star i)
  · exact .inl (A.link_of_gram i h active unit sign ker lift prim)
  exact .inr (A.empty_star i active)

end SixFlags.Trace.Shell
