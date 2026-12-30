import Five.Cuts
import Five.Flags
import Kalai.Hull

/-! A linear bound for complete flags of convex five-polytopes. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace Barany
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem vertex_price (u v : ℕ) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    6 * min u v + 3 * (u + v) ≤ u * v + 36 := by
  have aux (a b : ℕ) (h : 3 ≤ a) (l : a ≤ b) :
      6 * a + 3 * (a + b) ≤ a * b + 36 := by
    have ha : (3 : ℤ) ≤ (a : ℤ) := by omega
    have hb : (a : ℤ) ≤ (b : ℤ) := by omega
    have e : 6 * (a : ℤ) + 3 * (a + (b : ℤ)) ≤ (a : ℤ) * b + 36 := by
      nlinarith only [sq_nonneg ((a : ℤ) - 6),
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    exact_mod_cast e
  rcases le_total u v with h|h
  · rw [min_eq_left h]; exact aux u v hu h
  · rw [min_eq_right h,add_comm u v,mul_comm u v]; exact aux v u hv h

theorem joint_price (g : Grading L 6) :
    6 * (∑ x ∈ polygons g, min (p g x) (q g x)) +
    3 * ((∑ x ∈ polygons g, p g x) + ∑ x ∈ polygons g, q g x) ≤
    2 * (band g).card + (polygons g).card * 36 := by
  have h := sum_le_sum (s := polygons g) (fun x hx => vertex_price _ _
    (lower_three g x hx) (upper_three g x hx))
  simpa only [sum_add_distrib,← mul_sum,pq_sum,sum_const,smul_eq_mul] using h

theorem split_edges (g : Grading L 6) (R : L → Prop) :
    (band g).card ≤ (picked g (mono R)).card +
    (picked g (mono (fun i => ¬ R i))).card + (picked g (cut R)).card := by
  have h : band g ⊆ (picked g (mono R) ∪ picked g (mono (fun i => ¬ R i))) ∪
      picked g (cut R) := by
    intro z hz
    by_cases a : mono R z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,a⟩))
    by_cases b : mono (fun i => ¬ R i) z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,b⟩))
    unfold mono at a b
    push Not at a b
    obtain ⟨y,hy,ny⟩ := a
    obtain ⟨x,hx,rx⟩ := b
    exact mem_union_right _ (mem_filter.mpr ⟨hz,x,hx,y,hy,rx,ny⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

private theorem with_colors (r : g.Realization E) (R : L → Prop)
    (hR : ∀ x, R x ↔ q g x ≤ p g x) : (band g).card ≤ 54 * (polygons g).card := by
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
  have all1 := whole_charge r
  have all2 := whole_other r
  have split := split_edges g R
  have price := joint_price g
  omega

theorem band_bound (r : g.Realization E) : (band g).card ≤ 54 * (polygons g).card :=
  with_colors r (fun x => q g x ≤ p g x) (fun _ => Iff.rfl)

/-- In every rank-six diamond lattice with a rank-six real realization,
there are at most 432 maximal flags per middle element on average. -/
theorem polygon_bound (r : g.Realization E) : g.flags ≤ 432 * (polygons g).card := by
  rw [flags_eq]
  have := band_bound r
  omega

theorem lattice_bound (r : g.Realization E) : g.flags ≤ 432 * (Fintype.card L - 1) := by
  have h : polygons g ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨⊥,mem_univ _,by simp [g.bot]⟩
  have := card_lt_card h
  rw [card_univ] at this
  have := polygon_bound r
  omega

open Set Kalai.Hull in
/-- Bárány's linear flag bound in dimension five. A polytope is a finite
convex hull with nonempty interior in its five-dimensional ambient space.
Flags are strict chains of nonempty proper convex extreme subsets with
successive affine dimensions 0 to 4. The count on the right includes P. -/
theorem five {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (poly : ∃ S : Finset V, P = convexHull ℝ (S : Set V))
    (hint : (interior P).Nonempty) (dim : finrank ℝ V = 5) :
    Nat.card (ProperFlags P 5) ≤ 432 * ordinaryCount P := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  have hr : Exposed.rank (Exposed.lift v) ⊤ = 6 := by rw [Exposed.rank_lift v hv,dim]
  rw [ordinary_eq v,faceCount_eq,Exposed.faceCount_eq,proper_eq_flags v hn dim,
    flagCount_eq,Exposed.flagCount_eq _ hr]
  exact lattice_bound (Exposed.realization _ hr)
end Barany
