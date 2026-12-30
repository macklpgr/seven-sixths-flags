import Six.Accounting
import extremal.Euler
import Kalai.CutReverse

/-! Count exceptional flags by fixing the cell and then one of its edges.
The dual bound is transported back to the same set of full flags. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {e h b : L}

theorem cell_edges (r : g.Realization E) (re : g.rk e = 2) (rh : g.rk h = 6) (eh : e ≤ h) :
    (slice g e 4 h).card + 6 ≤ 3*(slice g e 3 h).card := by
  have w := slice_euler r re rh eh
  have q : 3*(slice g e 5 h).card ≤ (slice g e 4 h).card * 2 := by
    calc
      _ = ∑ _z ∈ slice g e 5 h, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ z ∈ slice g e 5 h, (slice g e 4 z).card := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨rz,ez,_⟩ := mem.mp hz
        rw [← polygon (g:=g) (i:=3) (by omega : g.rk e + 1 = 3) rz]
        exact three ez (by omega) rz
      _ = _ := by
        rw [← countPairs]
        apply sum_const_nat
        intro b hb
        obtain ⟨rb,_,bh⟩ := mem.mp hb
        exact two bh (by omega) rh
  omega

/-- For a fixed cell edge, the three unspecified ranks each
range over a diamond. -/
theorem cell_edge_flags (re : g.rk e = 2) (rh : g.rk h = 6) (hb : b ∈ slice g e 4 h) :
    ((univ.filter (fun c : g.Flag => c.get 2 = e ∧ c.get 6 = h)).filter
      (fun c => c.get 4 = b)).card ≤ 8 := by
  obtain ⟨rb,eb,bh⟩ := mem.mp hb
  let T := (slice g ⊥ 1 e) ×ˢ ((slice g e 3 b) ×ˢ (slice g b 5 h))
  have count : T.card = 8 := by
    unfold T
    rw [card_product,card_product,
      two bot_le (by rw [g.bot]) re,two eb (by rw [re]) rb,two bh (by rw [rb]) rh]
  rw [← count]
  apply card_le_card_of_injOn (fun c : g.Flag => (c.get 1,c.get 3,c.get 5))
  · intro c hc
    obtain ⟨d,bc⟩ := mem_filter.mp hc
    obtain ⟨ec,fh⟩ := (mem_filter.mp d).2
    unfold T
    rw [← ec,← bc,← fh]
    exact mem_product.mpr ⟨mem.mpr ⟨c.rank (by decide),bot_le,c.mono (by decide)⟩,
      mem_product.mpr ⟨mem.mpr ⟨c.rank (by decide),c.mono (by decide),c.mono (by decide)⟩,
        mem.mpr ⟨c.rank (by decide),c.mono (by decide),c.mono (by decide)⟩⟩⟩
  · intro c hc d hd eq
    obtain ⟨mc,bc⟩ := mem_filter.mp hc
    obtain ⟨md,bd⟩ := mem_filter.mp hd
    obtain ⟨ec,fh⟩ := (mem_filter.mp mc).2
    obtain ⟨ed,dh⟩ := (mem_filter.mp md).2
    simp only [Prod.mk.injEq] at eq
    apply Grading.Flag.ext
    intro i hi
    interval_cases i <;> simp only [Grading.Flag.bot,Grading.Flag.top,
      ec,ed,bc,bd,fh,dh,eq.1,eq.2.1,eq.2.2]

theorem cell_flags (r : g.Realization E) (re : g.rk e = 2) (rh : g.rk h = 6) (eh : e ≤ h) :
    (univ.filter (fun c : g.Flag => c.get 2 = e ∧ c.get 6 = h)).card ≤
      24 * (slice g e 3 h).card := by
  let S := univ.filter (fun c : g.Flag => c.get 2 = e ∧ c.get 6 = h)
  have part := sum_card_fiberwise_eq_card_filter S (slice g e 4 h) (fun c => c.get 4)
  have cover (c) (hc : c ∈ S) : c.get 4 ∈ slice g e 4 h := by
    obtain ⟨ec,hc⟩ := (mem_filter.mp hc).2
    rw [← ec,← hc]
    exact mem.mpr ⟨c.rank (by decide),c.mono (by decide),c.mono (by decide)⟩
  rw [filter_true_of_mem cover] at part
  have w := sum_le_sum (s:=slice g e 4 h) (fun b hb => cell_edge_flags re rh hb)
  unfold S at part
  rw [part,sum_const,smul_eq_mul] at w
  have := cell_edges r re rh eh
  omega

/-- The cardinality bound needed only on nonexact cells. -/
def ExceptionSize (g : Grading L 7) := ∀ e h, g.rk e = 2 → g.rk h = 6 → e ≤ h →
  ¬ Exact g e h → (slice g e 3 h).card ≤ 20 * cost g e h

theorem exceptional_flags (r : g.Realization E) (size : ExceptionSize g) :
    (univ.filter (fun c : g.Flag => ¬ Exact g (c.get 2) (c.get 6))).card ≤
      480 * allCells g (cost g) := by
  let S := univ.filter (fun c : g.Flag => ¬ Exact g (c.get 2) (c.get 6))
  have first := sum_card_fiberwise_eq_card_filter S (level g 2) (fun c => c.get 2)
  have cover (c : g.Flag) (_ : c ∈ S) : c.get 2 ∈ level g 2 :=
    level_iff.mpr (c.rank (by decide))
  rw [filter_true_of_mem cover] at first
  change S.card ≤ _
  rw [← first,allCells,mul_sum]
  apply sum_le_sum
  intro e he
  let V := S.filter (fun c => c.get 2 = e)
  have second := sum_card_fiberwise_eq_card_filter V (above g 6 e) (fun c => c.get 6)
  have cover' (c) (hc : c ∈ V) : c.get 6 ∈ above g 6 e := by
    rw [← (mem_filter.mp hc).2]
    exact up_iff.mpr ⟨c.rank (by decide),c.mono (by decide)⟩
  rw [filter_true_of_mem cover'] at second
  change V.card ≤ _
  rw [← second,mul_sum]
  apply sum_le_sum
  intro h hh
  have re := level_iff.mp he
  obtain ⟨rh,eh⟩ := up_iff.mp hh
  by_cases ex : Exact g e h
  · have empty : V.filter (fun c => c.get 6 = h) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨cv,ch⟩ := mem_filter.mp hc
      obtain ⟨cs,ce⟩ := mem_filter.mp cv
      exact (mem_filter.mp cs).2 (by rw [ce,ch]; exact ex)
    rw [empty,card_empty]
    exact Nat.zero_le _
  have sub : V.filter (fun c => c.get 6 = h) ⊆
      univ.filter (fun c : g.Flag => c.get 2 = e ∧ c.get 6 = h) := by
    intro c hc
    obtain ⟨v,ch⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v).2,ch⟩
  have bound := (card_le_card sub).trans (cell_flags r re rh eh)
  have := size e h re rh eh ex
  omega

theorem dual_exceptional_flags (r : g.Realization E) (size : ExceptionSize g.dual) :
    (univ.filter (fun c : g.Flag =>
      ¬ Exact g.dual (OrderDual.toDual (c.get 5)) (OrderDual.toDual (c.get 1)))).card ≤
      480 * allCells g.dual (cost g.dual) := by
  refine le_trans ?_ (exceptional_flags r.dual size)
  apply card_le_card_of_injOn g.reverseFlag
  · intro c hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [g.reverse_get c (by decide : 2 ≤ 7),g.reverse_get c (by decide : 6 ≤ 7)]
    exact (mem_filter.mp hc).2
  exact g.reverseFlag.injective.injOn

theorem either_exceptional_flags (r : g.Realization E) (size : ExceptionSize g)
    (polar : ExceptionSize g.dual) :
    (univ.filter (fun c : g.Flag => ¬ Exact g (c.get 2) (c.get 6) ∨
      ¬ Exact g.dual (OrderDual.toDual (c.get 5)) (OrderDual.toDual (c.get 1)))).card ≤
      480 * allCells g (cost g) + 480 * allCells g.dual (cost g.dual) := by
  rw [filter_or]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (exceptional_flags r size) (dual_exceptional_flags r polar))

end SixFlags.Local
