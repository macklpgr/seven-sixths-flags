import Six.Residual
import Six.Exposure

noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Hull
namespace SixFlags
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def faceRank {P : Set V} (x : Faces P) :=
  if x.val.Nonempty then finrank ℝ (affineSpan ℝ x.val).direction + 1 else 0

def fc (P : Set V) (i : ℕ) :=
  Nat.card {x : Faces P // faceRank x = i+1}

def ic (P : Set V) (i j : ℕ) :=
  Nat.card {xy : Faces P × Faces P // faceRank xy.1 = i+1 ∧ faceRank xy.2 = j+1 ∧ xy.1 ≤ xy.2}

def geometricBudget (P : Set V) :=
  max (ordinaryCount P)
    (max (fc P 2 + (ic P 0 3 - 4*ic P 0 2 + 5)/6)
         (fc P 3 + (ic P 2 5 - 4*ic P 3 5 + 5)/6))

variable {P : Set V} (s : L ≃o Faces P) (eq : ∀ x, faceRank (s x) = g.rk x)
omit [FiniteDimensional ℝ V] in
include eq in
theorem fc_eq (i : ℕ) : fc P i = (level g (i+1)).card := by
  have t : {x : L // x ∈ level g (i+1)} ≃ {x : Faces P // faceRank x = i+1} :=
    Equiv.subtypeEquiv s.toEquiv (fun x => by change x ∈ _ ↔ faceRank (s x) = _; rw [level_iff,eq])
  rw [fc,← Nat.card_congr t,Nat.card_eq_fintype_card,Fintype.card_coe]

omit [FiniteDimensional ℝ V] in
include eq in
theorem ic_eq (i j : ℕ) : ic P i j = mass g (i+1) (j+1) := by
  let z := ((level g (i+1)) ×ˢ univ).filter (fun u : L × L => u.2 ∈ above g (j+1) u.1)
  have t : {u : L × L // u ∈ z} ≃
      {u : Faces P × Faces P // faceRank u.1 = i+1 ∧ faceRank u.2 = j+1 ∧ u.1 ≤ u.2} :=
    Equiv.subtypeEquiv (Equiv.prodCongr s.toEquiv s.toEquiv) (fun u => by
      change u ∈ z ↔ faceRank (s u.1) = i+1 ∧ faceRank (s u.2) = j+1 ∧ s u.1 ≤ s u.2
      simp [z,eq])
  rw [ic,← Nat.card_congr t,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold z mass
  rw [card_filter,sum_product]
  simp [above]

theorem dual_H (g : Grading L 7) : (polyTable g.dual).H = mass g 3 6 := by
  rw [← mass_H,mass_down]
  have e : level g.dual 4 = (level g 3 : Finset L) := by
    ext x
    rw [level_iff]
    change 7 - g.rk (OrderDual.ofDual x) = 4 ↔ OrderDual.ofDual x ∈ level g 3
    rw [level_iff]
    omega
  rw [e]
  refine sum_congr rfl ?_
  intro a _
  apply congrArg Finset.card
  ext y
  rw [down_iff]
  change (7 - g.rk (OrderDual.ofDual y) = 1 ∧ OrderDual.ofDual a ≤ OrderDual.ofDual y) ↔
      OrderDual.ofDual y ∈ above g 6 (OrderDual.ofDual a)
  rw [up_iff]
  exact and_congr_left fun _ => by omega

theorem mass_dualL (g : Grading L 7) : (polyTable g.dual).L = mass g 4 6 := by
  rw [← dual_L]
  exact sum_congr rfl fun b hb => (q_facets g (level_iff.mp hb)).symm

omit [FiniteDimensional ℝ V] in
include eq in
theorem budget_eq (n : ordinaryCount P = Fintype.card L - 1) :
    geometricBudget P = Local.budget g := by
  unfold geometricBudget Local.budget Local.need
  simp only [n,fc_eq s eq,ic_eq s eq]
  rw [mass_H,mass_L,← dual_H,← mass_dualL]
  change _ = max (Fintype.card L - 1)
    (max ((level g 3).card + _) ((level g.dual 3).card + _))
  rw [dual_three]
  rfl

open Set
private theorem from_range_budget {ι : Type} [Fintype ι] (v : ι → V)
    (hn : (convexHull ℝ (range v)).Nonempty)
    (dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (range v))).direction = 6) :
    Nat.card (ProperFlags (convexHull ℝ (range v)) 6) ≤
      Six.constant * geometricBudget (convexHull ℝ (range v)) := by
  refine le_trans (proper_le_flags v hn 6) ?_
  rw [Hull.flagCount_eq]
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
    let G := Exposed.grading (Exposed.lift v) hr
    have eq (x : L) : faceRank (S x) = G.rk x := by
      change h x = g.rk x
      have := Barany.rank_gap g h hm ⊥ x bot_le
      have := Barany.rank_gap g h hm x ⊤ le_top
      omega
    have n : ordinaryCount (convexHull ℝ (range v)) = Fintype.card L - 1 := by
      rw [ordinary_eq v,Hull.faceCount_eq,Exposed.faceCount_eq]
    rw [budget_eq S eq n]
    exact Local.residual (Exposed.realization _ hr)
  · let _ : IsEmpty {C : Fin 8 → L // StrictMono C} := not_nonempty_iff.mp hex
    change Fintype.card {C : Fin 8 → L // StrictMono C} ≤ _
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

theorem six_residual {P : Set V}
    (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) :
    Nat.card (ProperFlags P 6) ≤ Six.constant * geometricBudget P := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun i : ↥W => i.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw] at dim ⊢
  refine from_range_budget v ?_ dim
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at dim
  have em : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (empty_subset _))
  rw [em,AffineSubspace.direction_bot,finrank_bot] at dim
  omega


theorem fc_le {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (i : ℕ) : fc P i ≤ ordinaryCount P := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun x : ↥W => x.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw,ordinary_eq v]
  let A := convexHull ℝ (range v)
  let : Fintype (Faces A) := Fintype.ofEquiv _ (facesEquiv v).toEquiv.symm
  have sub : ∀ x : Faces A, faceRank x = i+1 → x.val.Nonempty := by
    intro x h
    by_contra nh
    simp [faceRank,nh] at h
  exact Nat.card_le_card_of_injective
    (fun x : {x : Faces A // faceRank x = i+1} =>
      (⟨x.val,sub x.val x.property⟩ : {x : Faces A // x.val.Nonempty}))
    (fun _ _ e => Subtype.ext (congrArg (fun t : {x : Faces A // x.val.Nonempty} => t.val) e))

/-- Checkable numerical form. The two extra hypotheses involve only four
types of incidences and the numbers of faces, with no local models. -/
theorem six_of_counts {P : Set V}
    (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6)
    (u : ic P 0 3 + 6*fc P 2 ≤ 4*ic P 0 2 + 6*ordinaryCount P)
    (v : ic P 2 5 + 6*fc P 3 ≤ 4*ic P 3 5 + 6*ordinaryCount P) :
    Nat.card (ProperFlags P 6) ≤ Six.constant * ordinaryCount P := by
  apply (six_residual poly dim).trans
  apply Nat.mul_le_mul_left
  have a := fc_le poly 2
  have b := fc_le poly 3
  unfold geometricBudget
  omega

theorem six_of_configuration (h : Cubic.ConfigurationBound)
    {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) :
    Nat.card (ProperFlags P 6) ≤ Six.constant * ordinaryCount P :=
  six_of_five (Cubic.polygon_of_configuration h) poly dim

end SixFlags
