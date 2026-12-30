import Six.Homogeneous
import Descend
import Intrinsic
import Bisect
import Sandwich
import Topology

/-! The actual convex-hull statement, with the five-dimensional input
separated from all the counts. -/
noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Hull SixFlags.Sweep
namespace Seven

def boundConstant (C : ℕ) : ℕ :=
  64 * (10368*(2*4784128*Six.constant*179701+72*(49+24*C)))^6

section
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 8} (r : g.Realization E)

theorem layerSize (g : Grading L 8) (k : ℕ) (hk : 0 < k) :
    (layer g k).card ≤ Fintype.card L - 1 := by
  have s : layer g k ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨⊥,mem_univ _,by simp [g.bot,hk.ne]⟩
  have := card_lt_card s
  rw [card_univ] at this
  omega

omit [FiniteDimensional ℝ E] in
theorem groupBudget (Z : L → Submodule ℝ E) :
    ∑ z ∈ (layer g 4).image Z, groupSize r z ((layer g 4).filter (fun T => Z T = z))
      ≤ 179701*(Fintype.card L - 1) := by
  let S := (layer g 4).image Z
  have cnt := sum_card_fiberwise_eq_card_filter (layer g 4) S Z
  rw [filter_true_of_mem (fun _ h => mem_image_of_mem Z h)] at cnt
  have b : ∑ z ∈ S, (eligible r z).card ≤ (layer g 3).card * 179700 := by
    have swap : (∑ z ∈ S, (eligible r z).card) = ∑ b ∈ layer g 3,
        (S.filter fun z => z ≤ plane r b ∧ z ∈ linesAt r b).card := by
      simp only [eligible,card_filter]
      rw [sum_comm]
    rw [swap]
    apply le_trans _ (show (∑ _ ∈ layer g 3, (179700 : ℕ)) = (layer g 3).card * 179700 by simp).le
    refine sum_le_sum fun b _ => le_trans ?_ (lineCount r b)
    exact card_le_card (fun _ h => (mem_filter.mp h).2.2)
  have := layerSize g 3 (by decide)
  have := layerSize g 4 (by decide)
  unfold groupSize
  rw [sum_add_distrib,cnt]
  unfold S at b
  omega

include r in
theorem realized (p : SixFlags.PolygonInequality) {C : ℕ} (cut : PartitionInput C) :
    (∑ T ∈ layer g 4, (under g 3 T).card)^6 ≤ boundConstant C*(Fintype.card L - 1)^7 ∧
    g.flags^6 ≤ boundConstant C*(Fintype.card L - 1)^7 := by
  let A := layer g 4
  let N := Fintype.card L - 1
  let I := ∑ T ∈ A, (under g 3 T).card
  have pos : 0 < N := by
    have : (⊥ : L) ≠ ⊤ := fun h => by have e := g.bot; rw [h,g.top] at e; contradiction
    have h : 1 < (univ : Finset L).card := one_lt_card.mpr
      ⟨⊥,mem_univ _,⊤,mem_univ _,this⟩
    rw [card_univ] at h
    unfold N; omega
  have ex : ∃ t : ℕ, N ≤ t^6 := ⟨N,Nat.le_self_pow (by decide) _⟩
  let t := Nat.find ex
  have ht : N ≤ t^6 := Nat.find_spec ex
  have pt : 0 < t := Nat.pos_of_ne_zero (fun e => by rw [e] at ht; simp at ht; omega)
  obtain ⟨Z,hz,bad⟩ := partition r A (layer g 3) (fun _ h => mem_layer.mp h)
    (fun _ h => mem_layer.mp h) N t C (layerSize _ _ (by decide)) (layerSize _ _ (by decide)) pt ht cut
  let err := ∑ T ∈ A, (badFacets r (Z T) T).card
  let loss := ∑ T ∈ A, ((under g 3 T).card - (kept r (Z T) T).card)
  let S := A.image Z
  let G := fun z => A.filter (fun T => Z T = z)
  let M := fun z => groupSize r z (G z)
  let j := fun z => groupCount r z (G z)
  have hbad : ∀ u : ℕ, N ≤ u^6 → err ≤ (49+24*C)*N*u := fun _ hu =>
    bad.trans (Nat.mul_le_mul_left _ (Nat.find_min' ex hu))
  have recover : 100*loss ≤ 1500*err + I := by
    unfold loss err I
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun T h => recovery r (mem_layer.mp h) _ (hz _ h).1)
  have rows : ∑ z ∈ S, j z = ∑ T ∈ A, rowCount r (Z T) T := by
    rw [← sum_fiberwise_of_maps_to (t:=S) (g:=Z) (fun _ h => mem_image_of_mem Z h)]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro T h
    rw [(mem_filter.mp h).2]
  have keep : I ≤ (∑ z ∈ S, j z) + 4*loss + 9*err := by
    unfold I loss err
    rw [rows,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum (fun T _ => rowBound r T (Z T))
  have each (z) (h : z ∈ S) :
      j z ≤ Six.constant*N ∧ j z ^ 5 ≤ 4784128*M z ^ 6 := by
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    refine oneGroup r p _ _ ?_ (hz T hT).1
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact ⟨mem_layer.mp hy,e ▸ (hz y hy).2⟩
  have main (F : ℕ) (red : F ≤ 10368*I) : F^6 ≤ boundConstant C*N^7 :=
    sevenSixths S M j N F I err loss Six.constant (49+24*C) pos hbad recover keep
      (groupBudget r Z) (fun z h => (each z h).1) (fun z h => (each z h).2) red
  exact ⟨main I (by omega),
    main g.flags (flagReduction r p (fun _ h => threeFace r (mem_layer.mp h)))⟩
end

theorem partitionFour : PartitionInput (64^4) :=
  partitionOfBisection (polynomialBisect (halfspaceOfBorsuk borsuk))

/-- Seven-dimensional incidence and flag bounds for an arbitrary finite
convex hull, conditional only on the five-dimensional
polygon inequality for exposed configurations. -/
theorem convexSeven (p : SixFlags.Cubic.ConfigurationBound)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 7) :
    (SixFlags.ic P 2 3)^6 ≤ boundConstant (64^4)*(ordinaryCount P)^7 ∧
    (Nat.card (ProperFlags P 7))^6 ≤ boundConstant (64^4)*(ordinaryCount P)^7 :=
  toPolytope _ (fun r => realized r (SixFlags.Cubic.polygon_of_configuration p)
    partitionFour) poly dim

/-- Both the hypothesis and the conclusion use ordinary finite convex hulls.
The six-dimensional factor in boundConstant is now 10^17. -/
theorem convexSevenOfFive (p : SixFlags.FivePolygons)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 7) :
    (SixFlags.ic P 2 3)^6 ≤ boundConstant (64^4)*(ordinaryCount P)^7 ∧
    (Nat.card (ProperFlags P 7))^6 ≤ boundConstant (64^4)*(ordinaryCount P)^7 :=
  convexSeven (SixFlags.Cubic.configuration_iff.mpr p) poly dim

end Seven
