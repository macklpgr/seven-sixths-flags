import Six.Local.SixReach
import Six.Figures

/-! The only remaining geometric input in this reduction is the sharp
polygon inequality in dimension five. No cell data are assumed. -/
noncomputable section
open scoped Classical
open Module Kalai Kalai.Hull Set
namespace SixFlags

theorem linear_of_five {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {g : Grading L 7} {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (p : PolygonInequality) (r : g.Realization E) :
    g.flags ≤ Six.constant * (Fintype.card L - 1) := by
  have a := Local.local_flag_bound g
  have b := exceptional_of_five p r
  exact a.trans ((Nat.mul_le_mul_right _ b).trans (by unfold Six.constant; omega))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem from_range (p : PolygonInequality) {ι : Type} [Fintype ι] (v : ι → V)
    (hn : (convexHull ℝ (range v)).Nonempty)
    (dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (range v))).direction = 6) :
    Nat.card (ProperFlags (convexHull ℝ (range v)) 6) ≤
      Six.constant * ordinaryCount (convexHull ℝ (range v)) := by
  refine le_trans (proper_le_flags v hn 6) ?_
  rw [Hull.flagCount_eq,ordinary_eq v,Hull.faceCount_eq,Exposed.faceCount_eq]
  let L := Exposed.Face (Exposed.lift v)
  by_cases hex : Nonempty {C : Fin 8 → L // StrictMono C}
  · obtain ⟨C⟩ := hex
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
    have ht : h ⊤ ≤ 7 := by
      have w := Submodule.finrank_mono (AffineSubspace.direction_le
        (affineSpan_mono ℝ (S ⊤).property.subset))
      simp only [h]
      split <;> omega
    let k := Exposed.rank (Exposed.lift v)
    let g := Exposed.grading (Exposed.lift v) (r:=k ⊤) rfl
    have hi : 7 ≤ g.rk ⊤ := by
      have hk : StrictMono (fun i => g.rk (C.val i)) := g.strict.comp C.property
      have l (i : Fin 8) : i.val ≤ g.rk (C.val i) := by
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have z := hk (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
          simp only [Fin.val_succ,Fin.val_castSucc] at *
          omega
      exact (l (Fin.last 7)).trans (g.strict.monotone le_top)
    have b := g.bot
    have gap := Barany.rank_gap g h hm ⊥ ⊤ bot_le
    have hr : Exposed.rank (Exposed.lift v) ⊤ = 7 := by
      change g.rk ⊤ = 7
      omega
    rw [Exposed.flagCount_eq _ hr]
    exact linear_of_five p (Exposed.realization _ hr)
  · let _ : IsEmpty {C : Fin 8 → L // StrictMono C} := not_nonempty_iff.mp hex
    change Fintype.card {C : Fin 8 → L // StrictMono C} ≤ _
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- The sharp five-dimensional polygon inequality implies the linear
bound for full flags of every finite real hull of affine dimension six.
The ambient dimension is unrestricted. -/
theorem six_of_five (p : PolygonInequality) {P : Set V}
    (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) :
    Nat.card (ProperFlags P 6) ≤ Six.constant * ordinaryCount P := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun i : ↥W => i.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw] at dim ⊢
  refine from_range p v ?_ dim
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at dim
  have em : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (empty_subset _))
  rw [em,AffineSubspace.direction_bot,finrank_bot] at dim
  omega

end SixFlags
#print axioms SixFlags.linear_of_five
#print axioms SixFlags.six_of_five
