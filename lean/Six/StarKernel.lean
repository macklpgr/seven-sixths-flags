import Six.LocalIndex
import Six.Derivative
import Six.Restriction

/-!
# The support kernel on a four-dimensional star

The Gram matrix is a principal submatrix on the rays adjacent to the
fixed ray. A global coordinate of that ray removes its column without
changing the image. The remaining omitted columns vanish on the star.
Constant evaluation then lets the first chamber determine the entire
kernel vector by shell order.
-/

noncomputable section
open scoped Classical Matrix
open Finset Module
namespace SixFlags.Trace.Shell
open Stress
variable {I M : Type} [Fintype I] [Fintype M] (A : Shell I M)

/-- The support pairing in the link is precisely the restricted second
derivative on the full set of labels. -/
theorem gram_submatrix (v : I) (h : I → ℝ) :
    A.gram v h = (A.mat {v} h 2).submatrix (fun i : A.Adj v => i.val)
      (fun i : A.Adj v => i.val) := by
  ext i j
  rw [gram,Matrix.of_apply,← A.localize,Matrix.submatrix_apply,mat,Matrix.of_apply,row]
  apply sum_congr rfl
  intro s _
  simp only [Pi.mul_apply,mass,prod_singleton]
  ring

/-- Drop the inactive labels of a vector already zero at the fixed ray. -/
theorem star_drop (v : I) (h f : I → ℝ) (fv : f v = 0) :
    A.mat {v} h 2 *ᵥ f =
      A.mat {v} h 2 *ᵥ pushVec (fun i : A.Adj v => i.val) (fun i => f i.val) := by
  let e := fun i : A.Adj v => i.val
  have ne : v ∉ Set.range e := by
    rintro ⟨j,eq⟩
    exact j.property.1 eq
  ext k
  rw [apply_mat,apply_mat]
  apply sum_congr rfl
  intro s _
  by_cases z : A.x v s = 0
  · simp [mass,z]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases eq : j = v
  · subst j
    rw [fv,pushVec_outside e _ ne]
  by_cases zj : A.x j s = 0
  · rw [zj,mul_zero,mul_zero]
  let a : A.Adj v := ⟨j,eq,s,z,zj⟩
  exact congrArg (· * A.x j s)
    (pushVec_at (show Function.Injective e from Subtype.val_injective)
      (fun i => f i.val) a).symm

/-- Coordinate forms in the shell supply a spanning family of columns
indexed by Adj, even when the support is only weakly convex. -/
theorem star_cover (v : I) (h : I → ℝ) (active : Nonempty (A.Star v)) (x : I → ℝ) :
    ∃ y : A.Adj v → ℝ, A.mat {v} h 2 *ᵥ x =
      A.mat {v} h 2 *ᵥ pushVec (fun i : A.Adj v => i.val) y := by
  obtain ⟨s⟩ := active
  obtain ⟨u,hu,one,_⟩ := A.coord s.val v s.property
  have f := A.star_drop v h (x - x v • u) (by
    rw [Pi.sub_apply,Pi.smul_apply,one,smul_eq_mul,mul_one,sub_self])
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,A.kill {v} h 2 (by simp) hu,smul_zero,sub_zero] at f
  exact ⟨_,f⟩

theorem gram_kernel_iff (v : I) (h : I → ℝ) (active : Nonempty (A.Star v)) (f : A.Adj v → ℝ) :
    A.gram v h *ᵥ f = 0 ↔ A.mat {v} h 2 *ᵥ pushVec (fun j : A.Adj v => j.val) f = 0 := by
  rw [gram_submatrix]
  exact submatrix_kernel (A.symmetric {v} h 2) _ (A.star_cover v h active) f

/-- On all chambers containing D, constant evaluation forces a column
which vanishes on the first chamber to vanish throughout. The earliest
counterexample would have at most one remaining nonzero coefficient. -/
theorem propagate_star (D : Finset I) (s : M) (hs : D ⊆ raysAt A.x s)
    (least : ∀ t, D ⊆ raysAt A.x t → A.o s ≤ A.o t)
    (f : I → ℝ) (constant : ∃ c, ∀ t, D ⊆ raysAt A.x t → eval A.x f t = c)
    (initial : ∀ j, A.x j s ≠ 0 → f j = 0) :
    ∀ t, D ⊆ raysAt A.x t → ∀ j, A.x j t ≠ 0 → f j = 0 := by
  obtain ⟨c,hc⟩ := constant
  have zero : c = 0 := by
    rw [← hc s hs,eval]
    apply sum_eq_zero
    intro j _
    by_cases zj : A.x j s = 0
    · rw [zj,mul_zero]
    rw [initial j zj,zero_mul]
  let S := univ.filter fun t =>
    D ⊆ raysAt A.x t ∧ ∃ j, A.x j t ≠ 0 ∧ f j ≠ 0
  intro t ht j hj
  by_contra nz
  obtain ⟨u,hu,minimal⟩ := S.exists_min_image A.o
    ⟨t,mem_filter.mpr ⟨mem_univ _,ht,j,hj,nz⟩⟩
  obtain ⟨du,k,ku,fk⟩ := (mem_filter.mp hu).2
  have lt : A.o s < A.o u := (least u du).lt_of_ne fun e =>
    fk (initial k ((A.inj e).symm ▸ ku))
  obtain ⟨i,ip,zi⟩ := (A.sep s u lt).1
  obtain ⟨a,au,keep⟩ := A.earlier u i ip
  have da : D ⊆ raysAt A.x a := by
    intro m hm
    have ne : m ≠ i := by
      rintro rfl
      exact (mem_filter.mp (hs hm)).2 zi
    exact mem_filter.mpr ⟨mem_univ _,keep m ne (mem_filter.mp (du hm)).2⟩
  have other (m) (ne : m ≠ i) (live : A.x m u ≠ 0) : f m = 0 := by
    by_contra fm
    exact au.not_ge (minimal a (mem_filter.mpr ⟨mem_univ _,da,m,keep m ne live,fm⟩))
  have ki : k = i := Classical.byContradiction fun ne => fk (other k ne ku)
  subst k
  have z := (hc u du).trans zero
  rw [eval,sum_eq_single i] at z
  · exact mul_ne_zero fk ip.ne' z
  · intro m _ ne
    by_cases n : A.x m u = 0
    · rw [n,mul_zero]
    rw [other m ne n,zero_mul]
  simp

/-- The first chamber supplies four coordinates that determine a kernel vector.
The value at v is already zero by extension from the adjacent rays. -/
theorem gram_kernel_bound (v : I) (h : I → ℝ) (active : Nonempty (A.Star v))
    (constant : ∀ f, A.mat {v} h 2 *ᵥ f = 0 →
      ∃ c, ∀ s, A.x v s ≠ 0 → eval A.x f s = c) :
    finrank ℝ (A.gram v h).mulVecLin.ker ≤ 4 := by
  obtain ⟨s,_,least⟩ := univ.exists_min_image (fun t : A.Star v => A.o t.val) univ_nonempty
  let T := (raysAt A.x s.val).erase v
  have count : T.card = 4 := by
    have mem : v ∈ raysAt A.x s.val := mem_filter.mpr ⟨mem_univ _,s.property⟩
    rw [show T = _ from rfl,card_erase_of_mem mem,raysAt_card,A.size]
  let ray : T → A.Adj v := fun i => ⟨i.val,(mem_erase.mp i.property).1,
    s.val,s.property,(mem_filter.mp (mem_erase.mp i.property).2).2⟩
  let K := (A.gram v h).mulVecLin.ker
  let restrictK : K →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun f i => f.val (ray i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective restrictK := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro f hf
    let e := fun j : A.Adj v => j.val
    let z := pushVec e f.val
    have full : A.mat {v} h 2 *ᵥ z = 0 :=
      (A.gram_kernel_iff v h active f.val).mp (LinearMap.mem_ker.mp f.property)
    have on (t : M) : ({v} : Finset I) ⊆ raysAt A.x t ↔ A.x v t ≠ 0 := by
      simp [raysAt]
    have min (t) (ht : ({v} : Finset I) ⊆ raysAt A.x t) : A.o s.val ≤ A.o t :=
      least ⟨t,(on t).mp ht⟩ (mem_univ _)
    have start (j) (hj : A.x j s.val ≠ 0) : z j = 0 := by
      by_cases eq : j = v
      · subst j
        exact pushVec_outside e f.val (fun ⟨i,hi⟩ => i.property.1 hi)
      let i : T := ⟨j,mem_erase.mpr ⟨eq,mem_filter.mpr ⟨mem_univ _,hj⟩⟩⟩
      exact (pushVec_at (show Function.Injective e from Subtype.val_injective) f.val (ray i)).trans
        (congrFun (LinearMap.mem_ker.mp hf) i)
    obtain ⟨c,hc⟩ := constant z full
    have all := A.propagate_star {v} s.val ((on _).mpr s.property) min z
      ⟨c,fun t ht => hc t ((on t).mp ht)⟩ start
    change f = (0 : K)
    apply Subtype.ext
    funext i
    obtain ⟨t,vt,it⟩ := i.property.2
    exact (pushVec_at (show Function.Injective e from Subtype.val_injective) f.val i).symm.trans
      (all t ((on t).mpr vt) i.val it)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe,count] at le
  exact le

/-- Build the four-dimensional link from signature and kernel information
on the original label set. The positive direction is the restriction of h
after subtracting a global coordinate at v. -/
theorem link_of_mat (v : I) (h : I → ℝ) (active : Nonempty (A.Star v))
    (unit : ∃ f, eval A.x f = 1) (sign : ∀ s, 0 < A.w s * ∏ j ∈ raysAt A.x s, A.x j s)
    (one : OnePositive (A.mat {v} h 2)) (pos : 0 < h ⬝ᵥ A.mat {v} h 2 *ᵥ h)
    (constant : ∀ f, A.mat {v} h 2 *ᵥ f = 0 →
      ∃ c, ∀ s, A.x v s ≠ 0 → eval A.x f s = c) :
    Nonempty (A.Link h v) := by
  obtain ⟨p,hp⟩ := A.star_cover v h active h
  have sym := A.symmetric {v} h 2
  have pp : 0 < p ⬝ᵥ A.gram v h *ᵥ p := by
    rw [gram_submatrix,submatrix_pair,← hp,sym.dotProduct_mulVec_comm,← hp]
    exact pos
  have op : OnePositive (A.gram v h) := by
    rw [gram_submatrix]
    exact one.submatrix _
  apply A.link_of_gram v h active unit sign (A.gram_kernel_bound v h active constant) p
  intro f orth
  exact ⟨op p pp f orth,op.kernel (A.gram_symm v h) pp orth,fun z => by rw [z,dotProduct_zero]⟩

end SixFlags.Trace.Shell
