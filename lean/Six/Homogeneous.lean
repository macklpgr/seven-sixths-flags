import Five.Sharp
import Six.Geometric

/-! Relating ordinary face counts to the homogeneous model in both directions.
The affine dimension is intrinsic. The span need not fill the ambient space
and the finite hull presentation may include redundant points. -/
noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Hull
namespace SixFlags

/-- The all-polygons case of Theorem 3, phrased for actual finite hulls. -/
def FivePolygons : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V}, (∃ W : Finset V, P = convexHull ℝ (W : Set V)) →
    finrank ℝ (affineSpan ℝ P).direction = 5 → fc P 2 ≤ 4 * fc P 1

section Affine
variable {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype I] (p : I → V)
open Set in
theorem faceRank_lift (x : Exposed.Face (Exposed.lift p)) :
    faceRank ((facesEquiv p).symm x) = Exposed.rank (Exposed.lift p) x := by
  obtain ⟨s,rfl⟩ := (facesEquiv p).surjective x
  rw [OrderIso.symm_apply_apply]
  let J := p ⁻¹' s.val
  let q : J → V := fun i => p i.val
  have eq : convexHull ℝ (range q) = s.val := by
    rw [show range q = p '' J from (image_eq_range p J).symm]
    exact recover p s.property.isExtreme (s.property.convex (convex_convexHull _ _))
  have rk : Exposed.rank (Exposed.lift p) (facesEquiv p s) =
      Exposed.rank (Exposed.lift q) ⊤ := by
    have e : Exposed.space (Exposed.lift p) (facesEquiv p s) = Exposed.space (Exposed.lift q) ⊤ := by
      rw [Exposed.space,Exposed.space,Exposed.top_val,Set.image_univ,Set.image_eq_range]
      rfl
    exact congrArg (fun U : Submodule ℝ (V × ℝ) => finrank ℝ U) e
  rw [rk,faceRank]
  rcases isEmpty_or_nonempty J with hj|hi
  · have emp := eq
    rw [range_eq_empty,convexHull_empty] at emp
    rw [← emp,ite_eq_right (by simp),Exposed.rank,Exposed.space,Exposed.top_val,image_univ,
      range_eq_empty,Submodule.span_empty,finrank_bot]
  · obtain ⟨i⟩ := hi
    have hn : s.val.Nonempty := ⟨q i,i.property⟩
    rw [ite_eq_left hn,Barany.rank_lift_intrinsic q i,eq]

theorem fc_lift (j : ℕ) :
    fc (convexHull ℝ (Set.range p)) j =
      (univ.filter fun x => Exposed.rank (Exposed.lift p) x = j+1).card := by
  let e := Equiv.subtypeEquiv (facesEquiv p).symm.toEquiv
    (p:=fun x => Exposed.rank (Exposed.lift p) x = j+1)
    (q:=fun s => faceRank s = j+1)
    (fun x => by change _ ↔ faceRank ((facesEquiv p).symm x) = _; rw [faceRank_lift])
  rw [fc,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem five_polygons_of_lattice (b : PolygonInequality) : FivePolygons := by
  intro W _ _ _ P poly dim
  obtain ⟨S,rfl⟩ := poly
  have sn : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,coe_empty,convexHull_empty] at dim
    have e : affineSpan ℝ (∅ : Set W) = ⊥ := bot_unique (affineSpan_le.mpr (Set.empty_subset _))
    rw [e,AffineSubspace.direction_bot,finrank_bot] at dim
    omega
  obtain ⟨x,hx⟩ := sn
  let v := fun i : ↥S => i.val
  have eq : Set.range v = (S : Set W) :=
    Set.ext fun y => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩
  rw [← eq] at dim ⊢
  have hr : Exposed.rank (Exposed.lift v) ⊤ = 6 := by
    rw [Barany.rank_lift_intrinsic v ⟨x,hx⟩,dim]
  rw [fc_lift,fc_lift]
  exact b (Exposed.realization _ hr)
end Affine

namespace Cubic
variable {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (v : I → E) (h : E →ₗ[ℝ] ℝ) (hv : ∀ i, h (v i) = 1)

/-- Two configurations with the same exposed index sets have the same
ranks. The rank difference on any interval is its maximal chain length. -/
theorem rank_congr {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (w : I → F) [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]
    [Fact (∃ f : F →ₗ[ℝ] ℝ, ∀ i, 0 < f (w i))]
    (a : Exposed.Face v ≃o Exposed.Face w) (x : Exposed.Face v) :
    Exposed.rank w (a x) = Exposed.rank v x := by
  let g := Exposed.grading v (r:=Exposed.rank v ⊤) rfl
  let k := Exposed.grading w (r:=Exposed.rank w ⊤) rfl
  have s := Barany.rank_gap g (k.rk ∘ a) (k.strict.comp a.strictMono) ⊥ x bot_le
  have t := Barany.rank_gap k (g.rk ∘ a.symm) (g.strict.comp a.symm.strictMono) ⊥ (a x) bot_le
  simp only [Function.comp_apply,OrderIso.map_bot,OrderIso.symm_apply_apply,g.bot,k.bot] at s t
  change k.rk (a x) = g.rk x
  omega

include hv in
/-- No new exposed subsets or ranks arise by treating the height-one
vectors as affine points in coordinates, then adjoining a final 1. -/
theorem coordinate_model :
    ∃ p : I → (Fin (finrank ℝ E) → ℝ), ∃ a : Exposed.Face v ≃o Exposed.Face (Exposed.lift p),
      ∀ x, Exposed.rank (Exposed.lift p) (a x) = Exposed.rank v x := by
  let e := (finBasis ℝ E).equivFun
  let p := e ∘ v
  let A := e.toLinearMap.prod h
  let B := e.symm.toLinearMap.comp (LinearMap.fst ℝ (Fin (finrank ℝ E) → ℝ) ℝ)
  have av (i) : A (v i) = Exposed.lift p i := Prod.ext rfl (hv i)
  have bv (i) : B (Exposed.lift p i) = v i := e.symm_apply_apply (v i)
  have iff (s : Set I) : Exposed.IsFace v s ↔ Exposed.IsFace (Exposed.lift p) s := by
    constructor
    · rintro ⟨f,n,z⟩
      exact ⟨f.comp B,fun i => by rw [LinearMap.comp_apply,bv]; exact n i,
        fun i => by rw [LinearMap.comp_apply,bv]; exact z i⟩
    rintro ⟨f,n,z⟩
    exact ⟨f.comp A,fun i => by rw [LinearMap.comp_apply,av]; exact n i,
      fun i => by rw [LinearMap.comp_apply,av]; exact z i⟩
  let a : Exposed.Face v ≃o Exposed.Face (Exposed.lift p) :=
    { toEquiv := Equiv.subtypeEquivRight iff
      map_rel_iff' := Iff.rfl }
  let : Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i)) := ⟨h,fun i => by rw [hv]; exact zero_lt_one⟩
  exact ⟨p,a,rank_congr v (Exposed.lift p) a⟩

theorem configuration_of_five_polygons (b : FivePolygons) : ConfigurationBound := by
  intro I E _ _ _ _ v h hv _ span
  obtain ⟨p,a,eq⟩ := coordinate_model v h hv
  have n : Nonempty I := by
    by_contra nh
    let _ : IsEmpty I := not_nonempty_iff.mp nh
    rw [Set.range_eq_empty,Submodule.span_empty,finrank_bot] at span
    contradiction
  obtain ⟨i⟩ := n
  have top := eq ⊤
  rw [OrderIso.map_top,Barany.rank_lift_intrinsic p i,Exposed.rank,Exposed.space,
    Exposed.top_val,Set.image_univ,span] at top
  have dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (Set.range p))).direction = 5 := by omega
  have pol := b ⟨(Set.finite_range p).toFinset,by rw [Set.Finite.coe_toFinset]⟩ dim
  have count (j : ℕ) : (univ.filter fun x => Exposed.rank v x = j).card =
      (univ.filter fun x => Exposed.rank (Exposed.lift p) x = j).card := by
    apply card_bij (fun x _ => a x)
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(eq x).trans (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ e => a.injective e
    intro y hy
    obtain ⟨x,rfl⟩ := a.surjective y
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(eq x).symm.trans (mem_filter.mp hy).2⟩,rfl⟩
  rw [fc_lift,fc_lift] at pol
  rw [count,count]
  exact pol

theorem configuration_iff : ConfigurationBound ↔ FivePolygons :=
  ⟨fun h => five_polygons_of_lattice (polygon_of_configuration h),configuration_of_five_polygons⟩

end Cubic

open Kalai.Hull in
theorem six_of_five_polygons (b : FivePolygons)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) :
    Nat.card (ProperFlags P 6) ≤ 10^17 * ordinaryCount P :=
  six_of_configuration (Cubic.configuration_iff.mpr b) poly dim

end SixFlags
