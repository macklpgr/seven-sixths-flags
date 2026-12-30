import Six.Derivative
import Six.SupportBase
import Six.Limit

/-!
# The planar link inside a five-dimensional shell

Three fixed rays leave just two further rays in each incident chamber.
A chamber strictly between two others in shell order has one positive
and one negative remaining coordinate, hence negative restricted mass.
This gives the signature and the equality case on the full label set.
-/

noncomputable section
open scoped Classical Matrix
open Finset
namespace SixFlags.Trace.Shell
open Stress
variable {I M : Type} [Fintype I] [Fintype M] (A : Shell I M)

abbrev FaceStar (D : Finset I) := {s : M // D ⊆ raysAt A.x s}

def faceEval (D : Finset I) : (I → ℝ) →ₗ[ℝ] (A.FaceStar D → ℝ) where
  toFun f s := eval A.x f s.val
  map_add' f g := by ext; simp only [eval,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c f := by
    ext
    simp only [eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

def faceWeight (D : Finset I) (h : I → ℝ) (s : A.FaceStar D) := A.mass D h 0 s.val

theorem faceWeight_ne (D : Finset I) (h : I → ℝ) (s : A.FaceStar D) :
    A.faceWeight D h s ≠ 0 := by
  rw [faceWeight,mass,pow_zero,mul_one]
  exact mul_ne_zero (A.nz _) (prod_ne_zero_iff.mpr fun _ h => (mem_filter.mp (s.property h)).2)

theorem face_pair (D : Finset I) (h : I → ℝ) (u v : M → ℝ) :
    B (A.faceWeight D h) (fun s => u s.val) (fun s => v s.val) =
      ∑ s, A.mass D h 0 s * u s * v s := by
  let S := univ.filter fun s => D ⊆ raysAt A.x s
  have l (s : M) : s ∈ S ↔ D ⊆ raysAt A.x s := by simp [S]
  rw [← sum_subset (subset_univ S),sum_subtype S l]
  · rfl
  intro s _ no
  obtain ⟨i,hi,miss⟩ := not_subset.mp (mt (l s).mpr no)
  have z : A.x i s = 0 := Classical.byContradiction fun nz =>
    miss (mem_filter.mpr ⟨mem_univ _,nz⟩)
  rw [mass,prod_eq_zero hi z,mul_zero,zero_mul,zero_mul,zero_mul]

theorem face_gram (D : Finset I) (h f g : I → ℝ) :
    B (A.faceWeight D h) (A.faceEval D f) (A.faceEval D g) = f ⬝ᵥ A.mat D h 0 *ᵥ g := by
  rw [A.bilinear]
  exact A.face_pair D h (eval A.x f) (eval A.x g)

theorem face_linear (D : Finset I) (size : D.card = 3) (h f : I → ℝ) :
    B (A.faceWeight D h) 1 (A.faceEval D f) = 0 := by
  refine (A.face_pair D h 1 (eval A.x f)).trans ?_
  simp only [Pi.one_apply,mul_one,eval,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have z := A.low_terms D h 0 [i] (by simp [size])
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at z
  simp_rw [mul_left_comm (A.mass D h 0 _) (f i) _]
  rw [← mul_sum,z,mul_zero]

theorem face_unit (D : Finset I) (size : D.card = 3) (h : I → ℝ) :
    B (A.faceWeight D h) 1 1 = 0 := by
  rcases isEmpty_or_nonempty (A.FaceStar D) with empty | active
  · simp [B]
  obtain ⟨s⟩ := active
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.card by omega)
  have nz := (mem_filter.mp (s.property hi)).2
  obtain ⟨f,hf,fi,rest⟩ := A.coord s.val i nz
  obtain ⟨c,hc⟩ := A.const f hf
  have ne : c ≠ 0 := by
    rw [← hc s.val,eval,sum_eq_single i,fi,one_mul]
    · exact nz
    · intro j _ ne
      by_cases z : A.x j s.val = 0
      · rw [z,mul_zero]
      rw [rest j z ne,zero_mul]
    simp
  have z := A.face_linear D size h f
  change (∑ t : A.FaceStar D, A.faceWeight D h t * 1 * eval A.x f t.val) = 0 at z
  simp only [hc,← sum_mul] at z
  simpa only [B,Pi.one_apply,mul_one] using (mul_eq_zero.mp z).resolve_right ne

/-- A chamber strictly between two others has opposite signs on the
two rays outside D. The product rule forces its mass to be negative. -/
theorem face_middle (sign : ∀ s, 0 < A.w s * ∏ i ∈ raysAt A.x s, A.x i s)
    (D : Finset I) (size : D.card = 3) (h : I → ℝ) (s t u : A.FaceStar D)
    (st : A.o s.val < A.o t.val) (tu : A.o t.val < A.o u.val) :
    A.faceWeight D h t < 0 := by
  obtain ⟨i,ip,iz⟩ := (A.sep s.val t.val st).1
  obtain ⟨j,jn,jz⟩ := (A.sep t.val u.val tu).2
  have outside (a : A.FaceStar D) (k : I) (zero : A.x k a.val = 0) : k ∉ D :=
    fun hk => (mem_filter.mp (a.property hk)).2 zero
  have oi := outside s i iz
  have oj := outside u j jz
  have ne : i ≠ j := fun e => ip.not_gt (e.symm ▸ jn)
  have ji : j ∉ insert i D := by simp [oj,ne.symm]
  have all : raysAt A.x t.val = insert j (insert i D) := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · exact insert_subset_iff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,jn.ne⟩,insert_subset_iff.mpr
            ⟨mem_filter.mpr ⟨mem_univ _,ip.ne'⟩,t.property⟩⟩
    rw [raysAt_card,A.size,card_insert_of_notMem ji,card_insert_of_notMem oi,size]
  have p := sign t.val
  rw [all,prod_insert ji,prod_insert oi] at p
  have factor : 0 < A.faceWeight D h t * (A.x i t.val * A.x j t.val) := by
    apply lt_of_lt_of_eq p
    rw [faceWeight,mass,pow_zero]
    ring
  by_contra! n
  exact factor.not_ge (mul_nonpos_of_nonneg_of_nonpos n (mul_neg_of_pos_of_neg ip jn).le)

/-- Only the extreme chambers in the restricted order may have
positive mass. This argument needs no shelling of the link itself. -/
theorem planar_index (sign : ∀ s, 0 < A.w s * ∏ i ∈ raysAt A.x s, A.x i s)
    (D : Finset I) (size : D.card = 3) (h : I → ℝ) :
    (univ.filter fun s => 0 < A.faceWeight D h s).card ≤ 2 := by
  let S := univ.filter fun s => 0 < A.faceWeight D h s
  rcases S.eq_empty_or_nonempty with emp|non
  · change S.card ≤ 2
    rw [emp,card_empty]; decide
  obtain ⟨s,_,least⟩ := S.exists_min_image (fun t => A.o t.val) non
  obtain ⟨u,_,greatest⟩ := S.exists_max_image (fun t => A.o t.val) non
  have sub : S ⊆ {s,u} := by
    intro t ht
    rcases (least t ht).eq_or_lt with eq|st
    · exact mem_insert.mpr (.inl (Subtype.ext (A.inj eq.symm)))
    rcases (greatest t ht).eq_or_lt with eq|tu
    · exact mem_insert_of_mem (mem_singleton.mpr (Subtype.ext (A.inj eq)))
    exact False.elim ((mem_filter.mp ht).2.not_gt (A.face_middle sign D size h s t u st tu))
  exact (card_le_card sub).trans ((card_insert_le s {u}).trans (by rw [card_singleton]))

theorem planar_primitive (sign : ∀ s, 0 < A.w s * ∏ i ∈ raysAt A.x s, A.x i s)
    (D : Finset I) (size : D.card = 3) (h : I → ℝ) (pos : 0 < h ⬝ᵥ A.mat D h 0 *ᵥ h)
    (f : I → ℝ) (prim : f ⬝ᵥ A.mat D h 0 *ᵥ h = 0) :
    f ⬝ᵥ A.mat D h 0 *ᵥ f ≤ 0 ∧
      (f ⬝ᵥ A.mat D h 0 *ᵥ f = 0 ↔ ∃ c, ∀ s, D ⊆ raysAt A.x s → eval A.x f s = c) := by
  obtain ⟨le,eq⟩ := plane_primitive (A.faceWeight D h) (A.faceEval D) (A.mat D h 0) h
    (A.faceWeight_ne D h) (A.planar_index sign D size h) (A.face_unit D size h)
    (A.face_linear D size h) (A.face_gram D h) pos f prim
  refine ⟨le,eq.trans ⟨?_,?_⟩⟩
  · rintro ⟨c,col⟩
    refine ⟨c,fun s hs => ?_⟩
    have e := congrFun col ⟨s,hs⟩
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at e
    exact e
  rintro ⟨c,col⟩
  refine ⟨c,funext fun s => ?_⟩
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact col s.val s.property

/-- Base of the support induction. A kernel vector evaluates to the
same scalar on every incident chamber. -/
theorem planar (sign : ∀ s, 0 < A.w s * ∏ i ∈ raysAt A.x s, A.x i s)
    (D : Finset I) (size : D.card = 3) (h : I → ℝ) (pos : 0 < h ⬝ᵥ A.mat D h 0 *ᵥ h) :
    OnePositive (A.mat D h 0) ∧
      ∀ f, A.mat D h 0 *ᵥ f = 0 → ∃ c, ∀ s, D ⊆ raysAt A.x s → eval A.x f s = c := by
  have test := A.planar_primitive sign D size h pos
  refine ⟨OnePositive.of_primitive (A.symmetric D h 0) pos (fun f hf => (test f hf).1),?_⟩
  intro f ker
  have prim : f ⬝ᵥ A.mat D h 0 *ᵥ h = 0 := by
    rw [(A.symmetric D h 0).dotProduct_mulVec_comm,ker,dotProduct_zero]
  exact (test f prim).2.mp (by rw [ker,dotProduct_zero])

end SixFlags.Trace.Shell
