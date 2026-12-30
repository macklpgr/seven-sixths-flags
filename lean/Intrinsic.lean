import Planar
import Six.Geometric

/-! Transport to genuine finite convex hulls in arbitrary ambient dimension.
The face rank comparison uses the argument of Six/Geometric.lean.
Differences of generators give the lower bound on homogeneous dimension
directly, without assuming a maximal flag has been chosen. -/
noncomputable section
open scoped Classical
open Module Kalai Kalai.Hull Set
namespace Seven

section
variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] (v : ι → V)

omit [Fintype ι] in
/-- Differences of lifted generators at height zero project onto a
spanning set for the direction of the hull. At least one generator
lies outside this height-zero space. -/
theorem liftDimension (i : ι) :
    finrank ℝ (affineSpan ℝ (convexHull ℝ (range v))).direction <
      Exposed.rank (Exposed.lift v) ⊤ := by
  let U := Exposed.space (Exposed.lift v) ⊤
  let D := U ⊓ LinearMap.ker (LinearMap.snd ℝ V ℝ)
  have mem (j : ι) : Exposed.lift v j ∈ U :=
    Exposed.mem_space _ (X:=⊤) (mem_univ _)
  have lt : D < U := by
    refine inf_le_left.lt_of_not_ge (fun h => ?_)
    exact one_ne_zero (LinearMap.mem_ker.mp (h (mem i)).2)
  have le : (affineSpan ℝ (convexHull ℝ (range v))).direction ≤
      D.map (LinearMap.fst ℝ V ℝ) := by
    rw [affineSpan_convexHull,direction_affineSpan,vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩
    refine Submodule.mem_map.mpr ⟨_,⟨U.sub_mem (mem j) (mem k),LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · rw [map_sub]
      exact sub_self (1 : ℝ)
    rw [map_sub]
    rfl
  exact lt_of_le_of_lt ((Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _))
    (Submodule.finrank_lt_finrank_of_lt lt)

/-- Intrinsic dimension and homogeneous rank agree on every face. -/
theorem rankComparison (i : ι)
    (dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (range v))).direction = 7) :
    Exposed.rank (Exposed.lift v) ⊤ = 8 ∧
    ∀ X : Exposed.Face (Exposed.lift v),
      SixFlags.faceRank ((facesEquiv v).symm X) = Exposed.rank (Exposed.lift v) X := by
  let L := Exposed.Face (Exposed.lift v)
  let S := (facesEquiv v).symm
  let h := fun x : L => SixFlags.faceRank (S x)
  let g := Exposed.grading (Exposed.lift v) (r:=Exposed.rank (Exposed.lift v) ⊤) rfl
  have hm : StrictMono h := by
    intro x y hxy
    have lt : (S x).val ⊂ (S y).val := S.strictMono hxy
    obtain ⟨z,hz,_⟩ := nonempty_of_ssubset lt
    have hy : (S y).val.Nonempty := ⟨z,hz⟩
    simp only [h,SixFlags.faceRank,hy,↓reduceIte]
    split
    next hx => exact Nat.succ_lt_succ (face_dim_lt (S x).property
      (convex_convexHull _ _) (S y).property.subset hx lt)
    next => omega
  have ht : h ⊤ ≤ 8 := by
    have w := Submodule.finrank_mono (AffineSubspace.direction_le
      (affineSpan_mono ℝ (S ⊤).property.subset))
    simp only [h,SixFlags.faceRank]
    split <;> omega
  have lo : 7 < g.rk ⊤ := dim ▸ liftDimension v i
  have b := g.bot
  have bound := Barany.rank_gap g h hm ⊥ ⊤ bot_le
  have hr : g.rk ⊤ = 8 := by omega
  refine ⟨hr,fun X => ?_⟩
  have := Barany.rank_gap g h hm ⊥ X bot_le
  have := Barany.rank_gap g h hm X ⊤ le_top
  change h X = g.rk X
  omega

theorem incidenceCount (hr : Exposed.rank (Exposed.lift v) ⊤ = 8)
    (eq : ∀ X : Exposed.Face (Exposed.lift v),
      SixFlags.faceRank ((facesEquiv v).symm X) = Exposed.rank (Exposed.lift v) X) :
    let g := Exposed.grading (Exposed.lift v) hr
    SixFlags.ic (convexHull ℝ (range v)) 2 3 =
      ∑ T ∈ layer g 4, (under g 3 T).card := by
  let g := Exposed.grading (Exposed.lift v) hr
  let L := Exposed.Face (Exposed.lift v)
  let P := convexHull ℝ (range v)
  let S := (facesEquiv v).symm
  let pairs := ((layer g 4) ×ˢ layer g 3).filter (fun u => u.2 ≤ u.1)
  let f := (Equiv.prodComm L L).trans (Equiv.prodCongr S.toEquiv S.toEquiv)
  have e : {u : L × L // u ∈ pairs} ≃
      {u : Faces P × Faces P // SixFlags.faceRank u.1 = 2+1 ∧
        SixFlags.faceRank u.2 = 3+1 ∧ u.1 ≤ u.2} := by
    apply Equiv.subtypeEquiv f
    intro u
    change u ∈ pairs ↔ SixFlags.faceRank (S u.2) = 2+1 ∧
      SixFlags.faceRank (S u.1) = 3+1 ∧ S u.2 ≤ S u.1
    rw [S.map_rel_iff,eq,eq,Finset.mem_filter,Finset.mem_product,mem_layer,mem_layer]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩
  dsimp only
  rw [SixFlags.ic,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold pairs under
  rw [Finset.card_filter,Finset.sum_product]
  simp only [Finset.card_filter]
  rfl

end

/-- Transfer both bounds to finite convex hulls of affine dimension seven.
The counts use inclusion between actual exposed faces of dimensions two and
three and strict chains of proper nonempty convex extreme subsets. -/
theorem toPolytope (K : ℕ)
    (h : ∀ {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
      [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {g : Grading L 8},
      g.Realization E →
      (∑ T ∈ layer g 4, (under g 3 T).card)^6 ≤ K*(Fintype.card L - 1)^7 ∧
      g.flags^6 ≤ K*(Fintype.card L - 1)^7)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 7) :
    (SixFlags.ic P 2 3)^6 ≤ K * (ordinaryCount P)^7 ∧
    (Nat.card (ProperFlags P 7))^6 ≤ K*(ordinaryCount P)^7 := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun i : ↥W => i.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw] at dim ⊢
  have ne : (range v).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,convexHull_empty] at dim
    have em : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (empty_subset _))
    rw [em,AffineSubspace.direction_bot,finrank_bot] at dim
    omega
  obtain ⟨_,i,rfl⟩ := ne
  have hn : (convexHull ℝ (range v)).Nonempty :=
    ⟨v i,subset_convexHull ℝ (range v) (mem_range_self i)⟩
  obtain ⟨hr,eq⟩ := rankComparison v i dim
  obtain ⟨hp,hf⟩ := h (Exposed.realization _ hr)
  rw [ordinary_eq v,Hull.faceCount_eq,Exposed.faceCount_eq,incidenceCount v hr eq]
  refine ⟨hp,(Nat.pow_le_pow_left (proper_le_flags v hn 7) 6).trans ?_⟩
  rw [Hull.flagCount_eq,Exposed.flagCount_eq _ hr]
  exact hf

end Seven
