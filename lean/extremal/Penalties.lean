import Six.Sums
import Six.Local.SixCells

/-! Global adjacency and endpoint excess in the actual six-polytope.
A marked pair in a three-face costs one edge of a planar graph. Multiple
marked edges at a vertex are bounded by selective trees in its figure. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
open Barany (mids mid_iff)
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Adjacencies in one polar three-face. -/
theorem sparse_P (r : g.Realization E) {b : L} (rb : g.rk b = 4) :
    (∑ e ∈ below g 2 b, (((slice g e 3 b).filter (P g)).card - 1)) ≤
      3 * ((below g 3 b).filter (P g)).card := by
  let U := (below g 2 b).filter (fun e => ((slice g e 3 b).filter (P g)).card = 2)
  let T := (below g 3 b).filter (P g)
  have count : (∑ e ∈ below g 2 b, (((slice g e 3 b).filter (P g)).card - 1)) = U.card := by
    unfold U
    rw [card_filter]
    apply sum_congr rfl
    intro e he
    obtain ⟨re,eb⟩ := down_iff.mp he
    have lt := (card_filter_le (slice g e 3 b) (P g)).trans_eq
      (two eb (by omega : g.rk e + 1 = 3) rb)
    split <;> omega
  let a := OrderDual.toDual b
  have ra : g.dual.rk a = 3 := by change 7-g.rk b = 3; omega
  have ht (x) (hx : x ∈ T) : a < OrderDual.toDual x ∧ g.dual.rk (OrderDual.toDual x) = 4 := by
    obtain ⟨rx,xb⟩ := down_iff.mp (mem_filter.mp hx).1
    exact ⟨xb.lt_of_ne (fun h => by rw [h] at rx; omega),by change 7-g.rk x = 4; omega⟩
  have hu (e) (he : e ∈ U) : a ≤ OrderDual.toDual e ∧ g.dual.rk (OrderDual.toDual e) = 5 ∧
      mids a (OrderDual.toDual e) ⊆ (T : Finset Lᵒᵈ) := by
    obtain ⟨ue,n⟩ := mem_filter.mp he
    obtain ⟨re,eb⟩ := down_iff.mp ue
    have eq : (slice g e 3 b).filter (P g) = slice g e 3 b :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [n,two eb (by omega) rb])
    refine ⟨eb,by change 7-g.rk e = 5; omega,?_⟩
    intro x hx
    obtain ⟨xb,ex⟩ : OrderDual.ofDual x < b ∧ e < OrderDual.ofDual x := mid_iff.mp hx
    have := g.strict xb
    have := g.strict ex
    have rx : g.rk (OrderDual.ofDual x) = 3 := by omega
    have m : OrderDual.ofDual x ∈ slice g e 3 b := mem.mpr ⟨rx,ex.le,xb.le⟩
    rw [← eq] at m
    change OrderDual.ofDual x ∈ T
    unfold T
    exact mem_filter.mpr ⟨down_iff.mpr ⟨rx,xb.le⟩,(mem_filter.mp m).2⟩
  rw [count]
  exact figure_bound r.dual a ra T U ht hu 3 (.inl rfl)

theorem p_for_Q {t b : L} (rt : g.rk t = 3) (rb : g.rk b = 4)
    (tb : t ≤ b) (qb : Q g b) : p g t = 3 := by
  have h := q_lt_d (g:=g.dual) (a:=OrderDual.toDual b) (b:=OrderDual.toDual t)
    (pair_iff.mpr ⟨by change 7 - g.rk b = 3; omega,
      by change 7 - g.rk t = 4; omega,tb⟩)
  rw [swap_q,((Pdual g b).mpr qb).2] at h
  exact Nat.le_antisymm (by omega) (p_three g rt)

theorem q_for_P {t b : L} (rt : g.rk t = 3) (rb : g.rk b = 4)
    (tb : t ≤ b) (pt : P g t) : q g b = 3 := by
  have h := q_lt_d (g:=g) (a:=t) (b:=b) (pair_iff.mpr ⟨rt,rb,tb⟩)
  rw [pt.2] at h
  exact Nat.le_antisymm (by omega) (q_three g rb)

theorem adj_row (r : g.Realization E) {b : L} (rb : g.rk b = 4) :
    (∑ e ∈ below g 2 b, ∑ _h ∈ above g 6 b, (((slice g e 3 b).filter (P g)).card - 1)) ≤
      9 * ((below g 3 b).filter (P g)).card := by
  have u := sparse_P r rb
  simp only [sum_const,smul_eq_mul,← mul_sum,q_facets g rb]
  rcases ((below g 3 b).filter (P g)).eq_empty_or_nonempty with m | ⟨t,ht⟩
  · rw [m,card_empty,mul_zero] at u
    rw [Nat.eq_zero_of_le_zero u,mul_zero]
    exact Nat.zero_le _
  obtain ⟨t0,pt⟩ := mem_filter.mp ht
  obtain ⟨rt,tb⟩ := down_iff.mp t0
  rw [q_for_P rt rb tb pt]
  omega

theorem total_adj (r : g.Realization E) :
    (∑ e ∈ level g 2, ∑ h ∈ above g 6 e, adj g e h) ≤ 36 * (Fintype.card L - 1) := by
  unfold adj
  rw [triple g 2 4 6 (fun e b _ => ((slice g e 3 b).filter (P g)).card - 1)]
  have c : ∑ b ∈ level g 4, ((below g 3 b).filter (P g)).card ≤ 4 * (Fintype.card L - 1) := by
    simp only [card_filter]
    rw [← turn g 3 4 (fun t _ => if P g t then 1 else 0)]
    have l := level_count g (by decide : 0 < 3)
    calc
      _ ≤ ∑ _t ∈ level g 3, 4 := by
        refine sum_le_sum fun t _ => ?_
        rw [sum_const,smul_eq_mul]
        split
        next pt => rw [Nat.mul_one]; exact pt.2.le
        next => simp
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; omega
  have q := sum_le_sum (s:=level g 4) (fun b hb => adj_row r (level_iff.mp hb))
  rw [← mul_sum] at q
  omega

theorem excessQ_row (r : g.Realization E) {t : L} (rt : g.rk t = 3) :
    (∑ _e ∈ below g 2 t, ∑ h ∈ above g 6 t, (((slice g t 4 h).filter (Q g)).card - 1)) ≤
      18 * ((above g 4 t).filter (Q g)).card := by
  let T := (above g 4 t).filter (Q g)
  have sparse := tree_bound r t rt T (filter_subset _ _)
  have e (h) : T.filter (fun b => b ≤ h) = (slice g t 4 h).filter (Q g) := by
    ext b
    simp only [T,mem_filter,up_iff,mem]
    tauto
  simp only [e] at sparse
  rw [sum_const,smul_eq_mul]
  rcases T.eq_empty_or_nonempty with m | ⟨b,hb⟩
  · rw [m,card_empty,mul_zero] at sparse
    rw [Nat.eq_zero_of_le_zero sparse,mul_zero]
    exact Nat.zero_le _
  obtain ⟨b0,qb⟩ := mem_filter.mp hb
  obtain ⟨rb,tb⟩ := up_iff.mp b0
  change p g t * _ ≤ 18 * T.card
  rw [p_for_Q rt rb tb qb]
  omega

theorem total_excessQ (r : g.Realization E) :
    (∑ e ∈ level g 2, ∑ h ∈ above g 6 e, excessQ g e h) ≤ 72 * (Fintype.card L - 1) := by
  unfold excessQ
  rw [triple g 2 3 6 (fun _ t h => ((slice g t 4 h).filter (Q g)).card - 1)]
  have c : ∑ t ∈ level g 3, ((above g 4 t).filter (Q g)).card ≤ 4 * (Fintype.card L - 1) := by
    simp only [card_filter]
    rw [turn g 3 4 (fun _ b => if Q g b then 1 else 0)]
    have l := level_count g (by decide : 0 < 4)
    calc
      _ ≤ ∑ _b ∈ level g 4, 4 := by
        refine sum_le_sum fun b _ => ?_
        rw [sum_const,smul_eq_mul]
        split
        next qb => rw [Nat.mul_one]; exact qb.2.le
        next => simp
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; omega
  have q := sum_le_sum (s:=level g 3) (fun t ht => excessQ_row r (level_iff.mp ht))
  rw [← mul_sum] at q
  omega

end SixFlags.Local
