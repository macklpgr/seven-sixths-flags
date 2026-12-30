import Projection

/-! Projecting the realized face lattice by a line.
For a realization, a nonnegative form need not be one of the given
supporting forms. We first show that its zero set is still a principal
ideal, by applying the half-space test inside each join. -/

noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module
namespace Seven
section
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {g : Grading L d} (r : g.Realization E)

/-- A zero at any point in the relative interior forces a zero throughout
the face. Subtract a small multiple of the test vector inside every wall. -/
theorem vanishInside (w : E →ₗ[ℝ] ℝ) (hn : ∀ x, 0 ≤ w (r.vec x))
    {b : L} {u : E} (hu : u ∈ plane r b) (wu : w u = 0)
    (hp : ∀ c, Wall g ⊥ b c → 0 < r.form c u) {x : L} (hx : x ≤ b) :
    w (r.vec x) = 0 := by
  have hb : plane r ⊥ = ⊥ := Submodule.finrank_eq_zero.mp ((plane_rank r ⊥).trans g.bot)
  obtain ⟨t,ht⟩ := (Set.finite_range (fun c => r.form c (r.vec x) / r.form c u)).bddAbove
  have ht' (c) (hc : Wall g ⊥ b c) : 0 ≤ r.form c (t • u - r.vec x) := by
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    exact (div_le_iff₀ (hp c hc)).mp (ht (Set.mem_range_self c))
  have h := cone_test r (bot_le (a := b)) w (by rw [hb]; exact bot_le)
    (fun i _ => hn i) _ (sub_mem (smul_mem _ t hu) (on_plane r hx)) ht'
  rw [map_sub,map_smul,smul_eq_mul,wu,mul_zero,sub_nonneg] at h
  exact le_antisymm h (hn _)

/-- A form vanishing at two representatives vanishes on their join. -/
theorem vanishJoin (w : E →ₗ[ℝ] ℝ) (hn : ∀ x, 0 ≤ w (r.vec x))
    {x y : L} (hx : w (r.vec x) = 0) (hy : w (r.vec y) = 0) :
    w (r.vec (x ⊔ y)) = 0 := by
  let b := x ⊔ y
  let u := r.vec x + r.vec y
  have hp (c : L) (hc : Wall g ⊥ b c) : 0 < r.form c u := by
    unfold u
    rw [map_add]
    by_cases hl : x ≤ c
    · exact add_pos_of_nonneg_of_pos (r.nn _ _)
        (pos r (fun l => hc.2.1.not_ge (sup_le hl l)))
    · exact add_pos_of_pos_of_nonneg (pos r hl) (r.nn _ _)
  have hu : u ∈ plane r b := add_mem (on_plane r le_sup_left) (on_plane r le_sup_right)
  exact vanishInside r w hn hu (by unfold u; rw [map_add,hx,hy,add_zero]) hp le_rfl

/-- Every nonnegative form exposes a face in the original lattice. -/
theorem supportingFace (w : E →ₗ[ℝ] ℝ) (hn : ∀ x, 0 ≤ w (r.vec x)) :
    ∃ y : L, ∀ x : L, x ≤ y ↔ w (r.vec x) = 0 := by
  have hb : plane r ⊥ = ⊥ := Submodule.finrank_eq_zero.mp ((plane_rank r ⊥).trans g.bot)
  let S := univ.filter fun x => w (r.vec x) = 0
  have hm : r.vec ⊥ = 0 := by
    have h : r.vec ⊥ ∈ plane r ⊥ := on_plane r le_rfl
    rw [hb,Submodule.mem_bot] at h
    exact h
  obtain ⟨y,hy,hmax⟩ := S.exists_max_image g.rk ⟨⊥,mem_filter.mpr ⟨mem_univ _,by rw [hm,map_zero]⟩⟩
  have wy := (mem_filter.mp hy).2
  refine ⟨y,fun x => ⟨fun hl => ?_,fun he => ?_⟩⟩
  · exact vanishInside r w hn (on_plane r le_rfl) wy (fun _ hc => pos r hc.2.1.not_ge) hl
  · have h := hmax _ (mem_filter.mpr ⟨mem_univ _,vanishJoin r w hn he wy⟩)
    exact le_sup_left.trans (g.eq_rank le_sup_right (le_antisymm
      (g.strict.monotone le_sup_right) h)).ge
end

variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {g : Grading L 8} (r : g.Realization E) (z : Submodule ℝ E)

namespace Projection

/-- The generating configuration in the quotient, omitting zero images. -/
def vectors (i : {x : L // r.vec x ∉ z}) : E ⧸ z := z.mkQ (r.vec i.val)

omit [FiniteDimensional ℝ E] [Fintype L] in
theorem positive (a c : L) (he : z = plane r a ⊓ plane r c) :
    ∃ w : (E ⧸ z) →ₗ[ℝ] ℝ, ∀ i, 0 < w (vectors r z i) := by
  let w := r.form a + r.form c
  have hw : z ≤ LinearMap.ker w := by
    rw [he]
    intro v hv
    unfold w
    rw [LinearMap.mem_ker,LinearMap.add_apply,LinearMap.mem_ker.mp (plane_zero r le_rfl hv.1),
      LinearMap.mem_ker.mp (plane_zero r le_rfl hv.2),add_zero]
  refine ⟨z.liftQ w hw,fun ⟨i,hi⟩ => ?_⟩
  change 0 < r.form a (r.vec i) + r.form c (r.vec i)
  by_cases ha : i ≤ a
  · have hc : ¬ i ≤ c := fun h => hi (by rw [he]; exact ⟨on_plane r ha,on_plane r h⟩)
    exact add_pos_of_nonneg_of_pos (r.nn _ _) (pos r hc)
  · exact add_pos_of_pos_of_nonneg (pos r ha) (r.nn _ _)

/-- The entire preimage on the original cone determines a face. -/
theorem full (Y : Exposed.Face (vectors r z)) :
    ∃ x : L, ∀ i : L, i ≤ x ↔ ∀ h : r.vec i ∉ z, ⟨i,h⟩ ∈ Y.val := by
  obtain ⟨f,hn,hf⟩ := Y.property
  have nonneg (i) : 0 ≤ (f.comp z.mkQ) (r.vec i) := by
    by_cases h : r.vec i ∈ z
    · rw [LinearMap.comp_apply,mkQ_apply,(Submodule.Quotient.mk_eq_zero z).mpr h,map_zero]
    · exact hn ⟨i,h⟩
  obtain ⟨x,hx⟩ := supportingFace r _ nonneg
  refine ⟨x,fun i => ?_⟩
  rw [hx]
  constructor
  · exact fun e h => (hf ⟨i,h⟩).mpr e
  · intro h
    by_cases hi : r.vec i ∈ z
    · rw [LinearMap.comp_apply,mkQ_apply,(Submodule.Quotient.mk_eq_zero z).mpr hi,map_zero]
    · exact (hf ⟨i,hi⟩).mp (h hi)

def embed : Exposed.Face (vectors r z) ↪o L :=
  OrderEmbedding.ofMapLEIff (fun Y => (full r z Y).choose) (by
    intro Y T
    constructor
    · intro h i hi
      have hY := ((full r z Y).choose_spec i.val).mpr (fun _ => hi)
      exact ((full r z T).choose_spec i.val).mp (hY.trans h) i.property
    · intro h
      apply ((full r z T).choose_spec _).mpr
      exact fun e => h (((full r z Y).choose_spec _).mp le_rfl e))

theorem below (Y : Exposed.Face (vectors r z)) (i : L) :
    i ≤ embed r z Y ↔ ∀ h : r.vec i ∉ z, ⟨i,h⟩ ∈ Y.val :=
  (full r z Y).choose_spec i

theorem onto (x : L) (hx : z ≤ plane r x) : ∃ y, embed r z y = x := by
  let w := z.liftQ (r.form x) (hx.trans (plane_zero r le_rfl))
  let Y : Exposed.Face (vectors r z) := ⟨{i | i.val ≤ x},w,fun i => r.nn _ _,
    fun i => (r.zero _ _).symm⟩
  refine ⟨Y,le_antisymm ?_ ((below r z Y x).mpr (fun _ => le_rfl))⟩
  by_cases hi : r.vec (embed r z Y) ∈ z
  · exact (r.zero _ _).mp (LinearMap.mem_ker.mp (plane_zero r le_rfl (hx hi)))
  · exact (below r z Y _).mp le_rfl hi

theorem image (Y : Exposed.Face (vectors r z)) :
    (plane r (embed r z Y)).map z.mkQ = Exposed.space (vectors r z) Y := by
  rw [plane,map_span]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    by_cases h : r.vec i ∈ z
    · rw [mkQ_apply,(Submodule.Quotient.mk_eq_zero z).mpr h]
      exact zero_mem _
    · exact Exposed.mem_space _ ((below r z Y i).mp hi h)
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact subset_span ⟨_,⟨i.val,(below r z Y _).mpr (fun _ => hi),rfl⟩,rfl⟩

omit [Fintype L] in
theorem rankMap (hz : finrank ℝ z = 1) (x : L) :
    g.rk x = finrank ℝ ((plane r x).map z.mkQ) + if z ≤ plane r x then 1 else 0 := by
  have h := (z.mkQ.comp (plane r x).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,range_subtype,LinearMap.ker_comp,ker_mkQ,
    ← finrank_map_subtype_eq,map_comap_eq,range_subtype,plane_rank] at h
  rw [← h]
  split
  next hl => rw [inf_eq_right.mpr hl,hz]
  next hn =>
    have hlt : plane r x ⊓ z < z := inf_le_right.lt_of_not_ge (fun h => hn (h.trans inf_le_left))
    have ht := finrank_lt_finrank_of_lt hlt
    rw [hz] at ht
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht)]

theorem rankEmbed (hz : finrank ℝ z = 1) (Y : Exposed.Face (vectors r z)) :
    g.rk (embed r z Y) =
      Exposed.rank (vectors r z) Y + if z ≤ plane r (embed r z Y) then 1 else 0 := by
  rw [rankMap r z hz,image]
  rfl

theorem rankTop (hz : finrank ℝ z = 1) : Exposed.rank (vectors r z) ⊤ = 7 := by
  have h := rankEmbed r z hz ⊤
  have ht : embed r z ⊤ = ⊤ := top_unique ((below r z ⊤ _).mpr fun _ => Set.mem_univ _)
  have hp : plane r ⊤ = ⊤ := eq_top_of_finrank_eq (by rw [plane_rank,g.top,r.dim])
  rw [ht,g.top,hp,ite_eq_left le_top] at h
  omega

end Projection

/-- Quotient by the line recovered from two face spans. -/
def project (hz : finrank ℝ z = 1) (a c : L) (he : z = plane r a ⊓ plane r c) :
    Projection r z := by
  let v := Projection.vectors r z
  letI : Fact (∃ f : (E ⧸ z) →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i)) :=
    ⟨Projection.positive r z a c he⟩
  have hr : Exposed.rank v ⊤ = 7 := Projection.rankTop r z hz
  exact {
    Q := Exposed.Face v
    V := ↥(Exposed.space v ⊤)
    grading := Exposed.grading v hr
    real := Exposed.realization v hr
    lift := Projection.embed r z
    rank := Projection.rankEmbed r z hz
    descend := Projection.onto r z
    size := Nat.sub_le_sub_right
      (Fintype.card_le_of_injective _ (Projection.embed r z).injective) 1
  }

end Seven
