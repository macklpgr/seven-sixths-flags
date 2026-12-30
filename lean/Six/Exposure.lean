import Six.Polygon

/-! A rank-sized nonnegative realization has exactly the exposed faces
of the normalized atom configuration. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Cubic
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {x y b : L}
open Sweep

theorem zeros (r : g.Realization E) (w : Dual ℝ E)
    (nn : ∀ i, g.rk i = 1 → 0 ≤ w (r.vec i)) :
    ∃ a : L, ∀ i, w (r.vec i) = 0 ↔ i ≤ a := by
  have zero : plane r ⊥ ≤ LinearMap.ker w := by
    rw [show plane r ⊥ = ⊥ from Submodule.finrank_eq_zero.mp
      ((plane_rank r ⊥).trans g.bot)]
    exact bot_le
  have all (i : L) : 0 ≤ w (r.vec i) :=
    local_min r (a:=⊥) (b:=⊤) bot_le w zero
      (fun j hj => nn j (by rw [hj.2.2,g.bot])) le_top
  let s := univ.filter fun a => plane r a ≤ LinearMap.ker w
  obtain ⟨a,ha,mx⟩ := s.exists_max_image g.rk ⟨⊥,mem_filter.mpr ⟨mem_univ _,zero⟩⟩
  have wh := (mem_filter.mp ha).2
  refine ⟨a,fun i => ⟨fun wi => ?_,fun ia => LinearMap.mem_ker.mp (wh (on_plane r ia))⟩⟩
  by_contra hi
  have gt (j) (hj : Atom g a ⊤ j) : 0 < w (r.vec j) := by
    apply (all j).lt_of_ne
    intro z
    have h : plane r j ≤ LinearMap.ker w := by
      intro u hu
      apply LinearMap.mem_ker.mpr
      rw [line_ratio r hj.1.le hj.2.2 (r.form a) w (plane_zero r le_rfl) wh
        (pos r hj.1.not_ge).ne' hu,← z,mul_zero]
    exact (g.strict hj.1).not_ge (mx j (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨j,aj,jt,rj⟩ := g.step (lt_top_iff_ne_top.mpr (show a ≠ ⊤ from
    fun eq => hi (by rw [eq]; exact le_top)))
  let u := univ.filter (Atom g a ⊤)
  obtain ⟨j,hj,least⟩ := u.exists_min_image (fun x => w (r.vec x) / r.form a (r.vec x))
    ⟨j,mem_filter.mpr ⟨mem_univ _,aj,jt,rj⟩⟩
  let t := w (r.vec j) / r.form a (r.vec j)
  have atom := (mem_filter.mp hj).2
  have pt : 0 < t := div_pos (gt j atom) (pos r atom.1.not_ge)
  have h : plane r a ≤ LinearMap.ker (w - t • r.form a) := by
    intro z hz
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.mem_ker.mp (wh hz),LinearMap.mem_ker.mp (plane_zero r le_rfl hz),
      smul_zero,sub_zero]
  have l : ∀ x, Atom g a ⊤ x → 0 ≤ (w - t • r.form a) (r.vec x) := by
    intro x hx
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_nonneg]
    exact (le_div_iff₀ (pos r hx.1.not_ge)).mp (least x (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have c := local_min r le_top _ h l (show i ≤ ⊤ from le_top)
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,wi,sub_nonneg] at c
  exact (mul_pos pt (pos r hi)).not_ge c

def rays (r : g.Realization E) (i : Fan.V g) : E := point r i.val

def exposed (r : g.Realization E) (a : L) : Exposed.Face (rays r) :=
  ⟨{i | i.val ≤ a},r.form a,fun i => by
      rw [rays,point,map_smul,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (r.nn _ _)) (r.nn _ _),
    fun i => (point_zero r i.property).symm⟩

omit [Fintype L] [FiniteDimensional ℝ E] in
theorem exposed_le (r : g.Realization E) (a b : L) :
    exposed r a ≤ exposed r b ↔ a ≤ b := by
  constructor
  · intro ab
    by_contra l
    obtain ⟨i,_,ia,ri,n⟩ := g.escape (show ⊥ ≤ b from bot_le) (show ⊥ ≤ a from bot_le) l
    rw [g.bot] at ri
    exact n (ab (show (⟨i,ri⟩ : Fan.V g) ∈ (exposed r a).val from ia))
  exact fun ab _ ia => le_trans ia ab

theorem exposed_onto (r : g.Realization E) : Function.Surjective (exposed r) := by
  rintro ⟨s,w,hn,hz⟩
  have n (i) (hi : g.rk i = 1) : 0 < (r.form ⊥ (r.vec i))⁻¹ :=
    inv_pos.mpr (pos r (fun e => by rw [bot_unique e,g.bot] at hi; contradiction))
  have nn (i) (hi : g.rk i = 1) : 0 ≤ w (r.vec i) := by
    have h := hn ⟨i,hi⟩
    change 0 ≤ w (point r i) at h
    rw [point,map_smul,smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h (n i hi)
  obtain ⟨a,ha⟩ := zeros r w nn
  refine ⟨a,Subtype.ext ?_⟩
  ext i
  change i.val ≤ a ↔ i ∈ s
  rw [hz,rays,point,map_smul,smul_eq_mul,mul_eq_zero,
    or_iff_right (n _ i.property).ne',ha]

def faceIso (r : g.Realization E) : L ≃o Exposed.Face (rays r) where
  toEquiv := Equiv.ofBijective (exposed r)
    ⟨fun a b eq => le_antisymm ((exposed_le r a b).mp eq.le) ((exposed_le r b a).mp eq.ge),
      exposed_onto r⟩
  map_rel_iff' := exposed_le r _ _

end SixFlags.Cubic

namespace SixFlags.Cubic
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem rank_preserved (r : g.Realization E) (a : L) :
    Exposed.rank (rays r) (faceIso r a) = g.rk a := by
  let : Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (rays r i)) :=
    ⟨⟨r.form ⊥,fun i => (point_height r i.property).symm ▸ zero_lt_one⟩⟩
  let h := fun x => Exposed.rank (rays r) (faceIso r x)
  let k := Exposed.grading (rays r) (r:=Exposed.rank (rays r) ⊤) rfl
  have strict : StrictMono h := k.strict.comp (faceIso r).strictMono
  have top : h ⊤ ≤ 6 := (Submodule.finrank_le _).trans_eq r.dim
  have lo := Barany.rank_gap g h strict ⊥ a bot_le
  have hi := Barany.rank_gap g h strict a ⊤ le_top
  rw [g.bot] at lo
  rw [g.top] at hi
  change h a = g.rk a
  omega

theorem count_preserved (r : g.Realization E) (j : ℕ) :
    countRank g j = (univ.filter fun x => Exposed.rank (rays r) x = j).card := by
  apply card_bij (fun x _ => faceIso r x)
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(rank_preserved r x).trans (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ eq => (faceIso r).injective eq
  intro y hy
  obtain ⟨x,rfl⟩ := (faceIso r).surjective y
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,(rank_preserved r x).symm.trans (mem_filter.mp hy).2⟩,rfl⟩

/-- A point-configuration statement, without any grading or lattice data.
The vectors lie in an affine hyperplane of height one and span six dimensions. -/
def ConfigurationBound : Prop :=
  ∀ {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : I → E) (h : E →ₗ[ℝ] ℝ), (∀ i, h (v i) = 1) →
    (∀ i, Exposed.IsFace v {i}) → finrank ℝ (Submodule.span ℝ (Set.range v)) = 6 →
    (univ.filter fun x => Exposed.rank v x = 3).card ≤
      4 * (univ.filter fun x => Exposed.rank v x = 2).card

theorem polygon_of_configuration (b : ConfigurationBound) : PolygonInequality := by
  intro L _ _ _ g W _ _ _ r
  rw [count_preserved r,count_preserved r]
  apply b _ (r.form ⊥) (fun i => point_height r i.property)
  · intro i
    have s : (exposed r i.val).val = {i} := by
      ext j
      change j.val ≤ i.val ↔ j = i
      exact ⟨fun ji => Subtype.ext (g.eq_rank ji (j.property.trans i.property.symm)),
        fun e => e.le⟩
    rw [← s]
    exact (exposed r i.val).property
  have a := rank_preserved r ⊤
  rw [g.top] at a
  have eq : (faceIso r ⊤).val = Set.univ := Set.eq_univ_of_forall (fun _ => le_top)
  rw [Exposed.rank,Exposed.space,eq,Set.image_univ] at a
  exact a

end SixFlags.Cubic
