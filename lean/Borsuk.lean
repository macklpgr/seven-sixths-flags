import Tangent

/-! Simultaneous homogeneous bisection by a continuous odd map. -/
noncomputable section
open scoped Classical
open Finset
namespace Seven

/-- Borsuk–Ulam in its odd-map form. Finite products carry the sup norm. -/
def Borsuk : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J], Fintype.card J < Fintype.card I →
    ∀ F : (I → ℝ) → J → ℝ, ContinuousOn F (Metric.sphere 0 1) →
      (∀ a ∈ Metric.sphere 0 1, F (-a) = - F a) →
      ∃ a ∈ Metric.sphere 0 1, F a = 0

namespace Cut
variable {I : Type} [Fintype I]

private def majorities (s : Finset P) :=
  s.powerset.filter fun t => s.card < 2*t.card

private theorem hasMajority (s : Finset P) (h : s.Nonempty) : (majorities s).Nonempty := by
  have := card_pos.mpr h
  exact ⟨s,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by omega⟩⟩

/-- For a nonempty set, the lower median is the greatest minimum over
strict-majority subsets. This formula preserves continuity at ties. -/
private def score (s : Finset P) (v : P → I → ℝ) (a : I → ℝ) : ℝ :=
  if hs : s.Nonempty then
    (majorities s).sup' (hasMajority s hs) fun t =>
      if ht : t.Nonempty then t.inf' ht (fun p => ∑ i, a i * v p i) else 0
  else 0

private theorem scoreContinuous (s : Finset P) (v : P → I → ℝ) :
    Continuous (score s v) := by
  unfold score
  by_cases hs : s.Nonempty
  · simp only [dite_eq_left hs]
    apply Continuous.finset_sup'_apply
    intro t _
    by_cases ht : t.Nonempty
    · simp only [dite_eq_left ht]
      apply Continuous.finset_inf'_apply
      intro p _
      exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
    · simp only [dite_eq_right ht]
      exact continuous_const
  · simp only [dite_eq_right hs]
    exact continuous_const

private theorem scorePos (s : Finset P) (v : P → I → ℝ) (a : I → ℝ) :
    0 < score s v a ↔ s.card < 2*(s.filter (fun p => 0 < ∑ i, a i * v p i)).card := by
  rcases s.eq_empty_or_nonempty with h|hs
  · simp [h,score]
  rw [score,dite_eq_left hs,lt_sup'_iff]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨ts,hm⟩ := mem_filter.mp ht
    have tn := card_pos.mp (show 0 < t.card by omega)
    rw [dite_eq_left tn, lt_inf'_iff] at h
    exact hm.trans_le (Nat.mul_le_mul_left _ (card_le_card fun p hp =>
      mem_filter.mpr ⟨mem_powerset.mp ts hp,h p hp⟩))
  · intro h
    let t := s.filter (fun p => 0 < ∑ i, a i * v p i)
    have tn : t.Nonempty := card_pos.mp (by change s.card < 2*t.card at h; omega)
    refine ⟨t,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩,?_⟩
    rw [dite_eq_left tn, lt_inf'_iff]
    exact fun p hp => (mem_filter.mp hp).2

private theorem balanced (s : Finset P) (v : P → I → ℝ) (a : I → ℝ)
    (h : score s v a = score s v (-a)) :
    2*(s.filter (fun p => (∑ i, a i * v p i) < 0)).card ≤ s.card ∧
    2*(s.filter (fun p => 0 < (∑ i, a i * v p i))).card ≤ s.card := by
  have eq := scorePos s v a
  rw [h,scorePos] at eq
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,neg_pos] at eq
  let val (p : P) := ∑ i, a i * v p i
  have sub : s.filter (fun p => val p < 0) ⊆ s.filter (fun p => ¬ 0 < val p) := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hn.not_gt⟩
  have card := card_le_card sub
  have total := card_filter_add_card_filter_not (s:=s) (fun p => 0 < val p)
  unfold val at card total
  omega

end Cut
open Cut

/-- Oddifying the lower median gives a simultaneous bisection, including
empty sets, repeated values and ties on the cutting hyperplane. -/
theorem halfspaceOfBorsuk (b : Borsuk) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (S : J → Finset Cut.P) (v : Cut.P → I → ℝ),
    Fintype.card J < Fintype.card I →
    ∃ a : I → ℝ, a ≠ 0 ∧ ∀ j,
      2*((S j).filter (fun p => (∑ i, a i * v p i) < 0)).card ≤ (S j).card ∧
      2*((S j).filter (fun p => 0 < (∑ i, a i * v p i))).card ≤ (S j).card := by
  intro I J _ _ S v dim
  let F (a : I → ℝ) (j : J) := score (S j) v a - score (S j) v (-a)
  have cont : Continuous F := by
    apply continuous_pi
    intro j
    have h := scoreContinuous (S j) v
    exact h.sub (h.comp continuous_neg)
  have odd (a : I → ℝ) (_ : a ∈ Metric.sphere 0 1) : F (-a) = -F a := by
    funext j
    simp only [F,neg_neg,Pi.neg_apply,neg_sub]
  obtain ⟨a,ha,h⟩ := b dim F cont.continuousOn odd
  exact ⟨a,by rintro rfl; simp at ha,
    fun j => balanced (S j) v a (sub_eq_zero.mp (congrFun h j))⟩

end Seven
