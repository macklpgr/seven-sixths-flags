import Five.Main

/-! Counting actual polygonal faces, including in higher-dimensional presentations. -/
noncomputable section
open scoped Classical
open Module Kalai Kalai.Hull Set
namespace Barany

section Ranks
variable {L : Type} [Lattice L] [BoundedOrder L] {r : ℕ} (g : Grading L r)
  (h : L → ℕ) (hm : StrictMono h)
include hm in
theorem rank_gap (x y : L) (hxy : x ≤ y) :
    g.rk y + h x ≤ g.rk x + h y := by
  rcases hxy.eq_or_lt with e|e
  · rw [e]
  obtain ⟨z,hz,hy,hg⟩ := g.backStep e
  have := rank_gap x z hz
  have := hm hy
  omega
termination_by g.rk y
decreasing_by exact g.strict hy
end Ranks

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- All nonempty two-dimensional convex extreme subsets of P. -/
def PolygonSet (P : Set V) :=
  {S : Set V // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S ∧
    finrank ℝ (affineSpan ℝ S).direction = 2}

private theorem intrinsic_aux {ι : Type} [Fintype ι] (v : ι → V)
    (hn : (convexHull ℝ (range v)).Nonempty)
    (dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (range v))).direction = 5) :
    Nat.card (ProperFlags (convexHull ℝ (range v)) 5) ≤
      432 * Nat.card (PolygonSet (convexHull ℝ (range v))) := by
  let P := convexHull ℝ (range v)
  let L := Exposed.Face (Exposed.lift v)
  let S := (facesEquiv v).symm
  let h := fun x : L => if (S x).val.Nonempty then
    finrank ℝ (affineSpan ℝ (S x).val).direction + 1 else 0
  have hm : StrictMono h := by
    intro x y hxy
    have lt : (S x).val ⊂ (S y).val := S.strictMono hxy
    obtain ⟨z,hz,_⟩ := nonempty_of_ssubset lt
    have hy : (S y).val.Nonempty := ⟨z,hz⟩
    simp only [h,hy,↓reduceIte]
    split
    next hx => exact Nat.succ_lt_succ (face_dim_lt (S x).property
      (convex_convexHull _ _) (S y).property.subset hx lt)
    next => omega
  have ht : h ⊤ ≤ 6 := by
    have w := Submodule.finrank_mono (AffineSubspace.direction_le
      (affineSpan_mono ℝ (S ⊤).property.subset))
    simp only [h]
    split <;> omega
  refine le_trans (proper_le_flags v hn 5) ?_
  rw [flagCount_eq]
  by_cases hex : Nonempty {C : Fin 7 → L // StrictMono C}
  · obtain ⟨C⟩ := hex
    let k := Exposed.rank (Exposed.lift v)
    let g := Exposed.grading (Exposed.lift v) (r:=k ⊤) rfl
    have hi : 6 ≤ g.rk ⊤ := by
      have hk : StrictMono (fun i => g.rk (C.val i)) := g.strict.comp C.property
      have l (i : Fin 7) : i.val ≤ g.rk (C.val i) := by
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have z := hk (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
          simp only [Fin.val_succ,Fin.val_castSucc] at *
          omega
      exact (l (Fin.last 6)).trans (g.strict.monotone le_top)
    have b := g.bot
    have gap := rank_gap g h hm ⊥ ⊤ bot_le
    have hr : Exposed.rank (Exposed.lift v) ⊤ = 6 := by
      change g.rk ⊤ = 6
      omega
    let G := Exposed.grading (Exposed.lift v) hr
    have eq (x : L) : h x = g.rk x := by
      have := rank_gap g h hm ⊥ x bot_le
      have := rank_gap g h hm x ⊤ le_top
      omega
    have ex (x : ↥(polygons G)) : (S x.val).val.Nonempty ∧
        finrank ℝ (affineSpan ℝ (S x.val).val).direction = 2 := by
      have w : h x.val = 3 := (eq x.val).trans ((poly_iff G).mp x.property)
      simp only [h] at w
      split at w
      next ha => exact ⟨ha,by omega⟩
      next => omega
    let toPoly : ↥(polygons G) → PolygonSet P :=
      fun x => ⟨(S x.val).val,(ex x).1,(S x.val).property.convex (convex_convexHull _ _),
        (S x.val).property.isExtreme,(ex x).2⟩
    have inj : Function.Injective toPoly :=
      fun _ _ e => Subtype.ext (S.injective (Subtype.ext (congrArg (fun z : PolygonSet P => z.val) e)))
    let enc : PolygonSet P → L := fun x => facesEquiv v
      ⟨x.val,isExposed_of_extreme v x.property.2.2.1 x.property.2.1⟩
    let _ : Finite (PolygonSet P) := Finite.of_injective enc (fun _ _ e =>
      Subtype.ext (congrArg (fun z : Faces P => z.val) ((facesEquiv v).injective e)))
    have w := Nat.card_le_card_of_injective toPoly inj
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at w
    rw [Exposed.flagCount_eq _ hr]
    exact le_trans (polygon_bound (Exposed.realization _ hr)) (Nat.mul_le_mul_left 432 w)
  · let _ : IsEmpty {C : Fin 7 → L // StrictMono C} := not_nonempty_iff.mp hex
    change Fintype.card {C : Fin 7 → L // StrictMono C} ≤ _
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- The intrinsic version of the polygon bound for an arbitrary finite hull.
The ambient dimension can exceed five. -/
theorem five_intrinsic {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 5) :
    Nat.card (ProperFlags P 5) ≤ 432 * Nat.card (PolygonSet P) := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun i : ↥W => i.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw] at dim ⊢
  refine intrinsic_aux v ?_ dim
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at dim
  have em : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (empty_subset _))
  rw [em,AffineSubspace.direction_bot,finrank_bot] at dim
  omega
end Barany
