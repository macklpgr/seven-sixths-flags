import geometry.Excess
import Five.Intrinsic

/-! The strict five-dimensional flag bound. Keeping the constant term
in Euler's formula for every three-dimensional figure saves six edges
per figure, on both sides of the lattice. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
open SixFlags (layer layer_mem layer_four countRank)
open SixFlags.ShadowCount (cells cells_iff first_card)
namespace Barany
namespace Sharp
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- In the three-dimensional figure above an edge, 3F ≤ 2E.
Together with Euler's formula this gives E + 6 ≤ 3V. -/
theorem planar (r : g.Realization E) {a : L} (ha : g.rk a = 2) :
    (layer g a ⊤ 2).card + 6 ≤ 3 * (layer g a ⊤ 1).card := by
  have facets (x : L) (hx : x ∈ layer g a ⊤ 3) :
      3 ≤ ((layer g a ⊤ 2).filter (· ≤ x)).card := by
    obtain ⟨ax,_,rx⟩ := layer_mem.mp hx
    have h := first_card g.dual (show OrderDual.toDual x ≤ OrderDual.toDual a from ax)
    let U : Finset L := (layer g a ⊤ 2).filter (· ≤ x)
    have eq : layer g.dual (OrderDual.toDual x) (OrderDual.toDual a) 1 =
        (show Finset Lᵒᵈ from U) := by
      ext y
      rw [layer_mem]
      change (OrderDual.ofDual y ≤ x ∧ a ≤ OrderDual.ofDual y ∧
        6 - g.rk (OrderDual.ofDual y) = 6 - g.rk x + 1) ↔
        OrderDual.ofDual y ∈ (layer g a ⊤ 2).filter (· ≤ x)
      rw [mem_filter,layer_mem]
      constructor
      · exact fun h => ⟨⟨h.2.1,le_top,by omega⟩,h.1⟩
      exact fun h => ⟨h.2,h.1.1,by omega⟩
    rw [eq] at h
    change 6 - g.rk a - (6 - g.rk x) ≤ ((layer g a ⊤ 2).filter (· ≤ x)).card at h
    omega
  have edges (y : L) (hy : y ∈ layer g a ⊤ 2) :
      ((layer g a ⊤ 3).filter (y ≤ ·)).card ≤ 2 := by
    have ry := (layer_mem.mp hy).2.2
    rw [← mid_count (g:=g) (le_top : y ≤ ⊤) (by rw [g.top]; omega)]
    apply card_le_card
    intro x hx
    obtain ⟨h,yx⟩ := mem_filter.mp hx
    have rx := (layer_mem.mp h).2.2
    exact mid_iff.mpr ⟨yx.lt_of_ne (fun e => by rw [e] at ry; omega),
      lt_top_iff_ne_top.mpr (fun e => by rw [e,g.top] at rx; omega)⟩
  have t := rows _ _ (fun x y => y ≤ x) facets edges
  have u := layer_four r (le_top : a ≤ ⊤) (by rw [ha,g.top])
  omega

theorem whole (r : g.Realization E) :
    (band g).card + 6 * countRank g 2 ≤ 3 * ∑ x ∈ polygons g, p g x := by
  have h := sum_le_sum (s:=cells g 2) (fun a ha => planar r (cells_iff.mp ha))
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at h
  have sides : (∑ x ∈ polygons g, p g x) =
      ∑ a ∈ cells g 2, (layer g a ⊤ 1).card := by
    have m (x : L) : lower g x = (cells g 2).filter (· < x) := by
      ext y
      simp [lower]
    simp only [p,m]
    rw [transpose _ _ (fun x a => a < x)]
    refine sum_congr rfl fun a ha => congrArg Finset.card ?_
    have ra := cells_iff.mp ha
    ext x
    rw [mem_filter,poly_iff,layer_mem]
    exact ⟨fun t => ⟨t.2.le,le_top,by omega⟩,
      fun t => ⟨by omega,t.1.lt_of_ne (fun e => by subst x; omega)⟩⟩
  have incidences : (band g).card ≤ ∑ a ∈ cells g 2, (layer g a ⊤ 2).card := by
    have sub : ∀ z ∈ band g, z.1 ∈ cells g 2 :=
      fun z hz => cells_iff.mpr ((band_iff g).mp hz).1
    have e := sum_card_fiberwise_eq_card_filter (band g) (cells g 2) Prod.fst
    rw [filter_true_of_mem sub] at e
    rw [← e]
    apply sum_le_sum
    intro a ha
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨b,x⟩ hx
      obtain ⟨hb,ba⟩ := mem_filter.mp hx
      change b = a at ba
      subst b
      obtain ⟨ra,rx,ax⟩ := (band_iff g).mp hb
      exact layer_mem.mpr ⟨ax,le_top,by change g.rk x = _; omega⟩
    exact fun _ hs _ ht e => Prod.ext ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm) e
  rw [sides]
  change (band g).card + 6 * (cells g 2).card ≤ _
  omega

theorem whole_dual (r : g.Realization E) :
    (band g).card + 6 * countRank g 4 ≤ 3 * ∑ x ∈ polygons g, q g x := by
  have h := flip g (fun _ => True)
  simp only [picked,filter_true] at h
  have eq : cells g.dual 2 = (cells g 4 : Finset L) := by
    ext x
    rw [cells_iff]
    change 6 - g.rk (OrderDual.ofDual x) = 2 ↔ OrderDual.ofDual x ∈ cells g 4
    rw [cells_iff]
    omega
  rw [h,← sum_dual,show countRank g 4 = countRank g.dual 2 from (congrArg Finset.card eq).symm]
  exact whole r.dual

/-- The two-color estimate controls the sum of both perimeters. -/
theorem perimeters (r : g.Realization E) (R : L → Prop)
    (hR : ∀ x, R x ↔ q g x ≤ p g x) :
    (∑ x ∈ polygons g, p g x) + (∑ x ∈ polygons g, q g x) ≤
      36 * (polygons g).card := by
  have cuts := cut_charge r R
  have other := cut_other r R
  have red := mono_other r R
  have blue := mono_charge r (fun i => ¬ R i)
  have eq : (∑ x ∈ (polygons g).filter R, q g x) + cost g (fun i => ¬ R i) =
      ∑ x ∈ polygons g, min (p g x) (q g x) := by
    unfold cost
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : R x
    · simp [h,min_eq_right ((hR x).mp h)]
    · simp [h,min_eq_left (le_of_not_ge (mt (hR x).mpr h))]
  have split := split_edges g R
  have price := joint_price g
  omega

theorem size (g : Grading L 6) :
    Fintype.card L = countRank g 1 + countRank g 2 + countRank g 3 +
      countRank g 4 + countRank g 5 + 2 := by
  have all : ∀ x ∈ (univ : Finset L), g.rk x ∈ range 7 :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (g.le_rank x))
  have h := sum_card_fiberwise_eq_card_filter univ (range 7) g.rk
  rw [filter_true_of_mem all,card_univ] at h
  have b : cells g 0 = {⊥} := by
    ext x
    rw [cells_iff,mem_singleton]
    exact ⟨fun e => (g.eq_rank bot_le (g.bot.trans e.symm)).symm,fun e => e ▸ g.bot⟩
  have t : cells g 6 = {⊤} := by
    ext x
    rw [cells_iff,mem_singleton]
    exact ⟨fun e => g.eq_rank le_top (e.trans g.top.symm),fun e => e ▸ g.top⟩
  change (∑ k ∈ range 7, (cells g k).card) = _ at h
  simp only [sum_range_succ,sum_range_zero,b,t,card_singleton] at h
  change _ = (cells g 1).card + (cells g 2).card + (cells g 3).card +
    (cells g 4).card + (cells g 5).card + 2
  omega

theorem lattice (r : g.Realization E) : g.flags < 204 * (Fintype.card L - 1) := by
  have a := whole r
  have b := whole_dual r
  have c := perimeters r (fun x => q g x ≤ p g x) (fun _ => Iff.rfl)
  have d := SixFlags.ShadowCount.euler r
  have n := size g
  have f : 6 ≤ countRank g 1 := by
    have t := first_card g (bot_le : (⊥ : L) ≤ ⊤)
    rw [g.top,g.bot] at t
    have e : layer g ⊥ ⊤ 1 = cells g 1 := by ext; simp [g.bot]
    rw [e] at t
    exact t
  change _ ≤ 36 * countRank g 3 at c
  rw [flags_eq]
  omega

end Sharp
end Barany

open Set Kalai.Hull
namespace Barany
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Homogenizing a nonempty configuration raises its affine dimension
by one, even if it lies in a proper affine subspace. -/
theorem rank_lift_intrinsic {ι : Type} [Fintype ι] (v : ι → V) (i : ι) :
    Exposed.rank (Exposed.lift v) ⊤ =
      finrank ℝ (affineSpan ℝ (convexHull ℝ (Set.range v))).direction + 1 := by
  let U := Submodule.span ℝ (Set.range (Exposed.lift v))
  let a : U := ⟨Exposed.lift v i,Submodule.subset_span (mem_range_self i)⟩
  let f := LinearMap.fst ℝ V ℝ - (LinearMap.snd ℝ V ℝ).smulRight (v i)
  have im : LinearMap.range (f.domRestrict U) =
      (affineSpan ℝ (convexHull ℝ (Set.range v))).direction := by
    rw [affineSpan_convexHull,direction_affineSpan,
      vectorSpan_range_eq_span_range_vsub_right ℝ v i,LinearMap.range_domRestrict]
    unfold U
    rw [Submodule.map_span,← Set.range_comp]
    simp [f,Function.comp_def,Exposed.lift,vsub_eq_sub]
  have ker : LinearMap.ker (f.domRestrict U) = Submodule.span ℝ ({a} : Set U) := by
    apply le_antisymm
    · intro x hx
      have h : x.val.1 - x.val.2 • v i = 0 := LinearMap.mem_ker.mp hx
      exact Submodule.mem_span_singleton.mpr ⟨x.val.2,Subtype.ext
        (Prod.ext (sub_eq_zero.mp h).symm (by change x.val.2 * 1 = _; rw [mul_one]))⟩
    · rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
      change v i - (1:ℝ) • v i = 0
      simp
  have ne : a ≠ 0 := fun h => one_ne_zero (congrArg (fun x : U => x.val.2) h)
  have e := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [im,ker,finrank_span_singleton ne] at e
  rw [Exposed.rank,Exposed.space,Exposed.top_val,Set.image_univ]
  exact e.symm

/-- Strict linear bound for every real five-polytope. The denominator
counts nonempty convex extreme subsets and includes the whole hull. -/
theorem five_sharp {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 5) :
    Nat.card (ProperFlags P 5) < 204 * ordinaryCount P := by
  obtain ⟨W,rfl⟩ := poly
  have hw : W.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,coe_empty,convexHull_empty] at dim
    have e : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (Set.empty_subset _))
    rw [e,AffineSubspace.direction_bot,finrank_bot] at dim
    omega
  obtain ⟨x,hx⟩ := hw
  let v := fun i : ↥W => i.val
  have eq : Set.range v = (W : Set V) :=
    Set.ext fun y => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩
  rw [← eq] at dim ⊢
  have hn : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨_,subset_convexHull ℝ _ (mem_range_self (f:=v) ⟨x,hx⟩)⟩
  have hr : Exposed.rank (Exposed.lift v) ⊤ = 6 := by
    rw [rank_lift_intrinsic v ⟨x,hx⟩,dim]
  refine lt_of_le_of_lt (proper_le_flags v hn 5) ?_
  rw [ordinary_eq v,Hull.faceCount_eq,Exposed.faceCount_eq,
    Hull.flagCount_eq,Exposed.flagCount_eq _ hr]
  exact Sharp.lattice (Exposed.realization _ hr)

end Barany
