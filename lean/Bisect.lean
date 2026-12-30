import Partition

/-! From the discrete polynomial ham sandwich theorem to the cell bound.
Label cells by the signs of the factors. Strict sign changes force a root
inside the segment, whether or not a sign class is connected. -/

noncomputable section
open scoped Classical
open Finset
namespace Seven
open Cut

/-- Simultaneously bisect fewer than d⁴ finite sets by a nonzero
polynomial of degree at most 4d. Zeros belong to neither open side. -/
def Bisection : Prop :=
  ∀ (d : ℕ) (F : Finset (Finset Cut.P)), F.card < d^4 →
    ∃ f : Cut.Expr, f.deg ≤ 4*d ∧ (∃ q, f.val q ≠ 0) ∧
      ∀ S ∈ F, 2*(S.filter (fun p => f.val p < 0)).card ≤ S.card ∧
        2*(S.filter (fun p => 0 < f.val p)).card ≤ S.card

namespace Cut

/-- On the line through the two witnesses, neither restriction vanishes
identically. Hence their product cannot vanish everywhere. -/
theorem productWitness (f g : Expr) (hf : ∃ q, f.val q ≠ 0) (hg : ∃ q, g.val q ≠ 0) :
    ∃ q, (f.times g).val q ≠ 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have a : f.line p (q-p) ≠ 0 := by
    intro h
    have e := f.line_val p (q-p) 0
    simp [h] at e
    exact hp e.symm
  have b : g.line p (q-p) ≠ 0 := by
    intro h
    have e := g.line_val p (q-p) 1
    simp [h] at e
    exact hq e.symm
  by_contra! z
  apply mul_ne_zero a b
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero,Polynomial.eval_mul,Expr.line_val,Expr.line_val]
  exact z _

private theorem continuousLine (f : Expr) (a d : P) :
    Continuous (fun t : ℝ => f.val (a + t • d)) := by
  induction f with
  | const => exact continuous_const
  | coord v => exact continuous_const.add (continuous_id.mul continuous_const)
  | plus f g h k => exact h.add k
  | times f g h k => exact h.mul k

private def separates (f : Expr) (cell : P → ℕ) : Prop :=
  ∀ (a d : P) (s u : ℝ), s < u →
    f.val (a + s • d) ≠ 0 → f.val (a + u • d) ≠ 0 →
    cell (a + s • d) ≠ cell (a + u • d) →
    ∃ v : ℝ, s < v ∧ v < u ∧ f.val (a + v • d) = 0

private def refineCell (cell : P → ℕ) (g : Expr) (p : P) : ℕ :=
  if g.val p < 0 then 2*cell p else 2*cell p + 1

private theorem refineSeparation (f g : Expr) (cell : P → ℕ) (sep : separates f cell) :
    separates (f.times g) (refineCell cell g) := by
  intro a d s u su hs hu diff
  rw [Expr.val,mul_ne_zero_iff] at hs hu
  by_cases same : cell (a + s • d) = cell (a + u • d)
  · have cont := (continuousLine g a d).continuousOn (s:=Set.Icc s u)
    have zero : (0 : ℝ) ∈ (fun t : ℝ => g.val (a + t • d)) '' Set.Ioo s u := by
      unfold refineCell at diff
      rw [same] at diff
      rcases lt_or_gt_of_ne hs.2 with ns|ps <;> rcases lt_or_gt_of_ne hu.2 with nu|pu
      · simp [ns,nu] at diff
      · exact intermediate_value_Ioo su.le cont ⟨ns,pu⟩
      · exact intermediate_value_Ioo' su.le cont ⟨nu,ps⟩
      · simp [ps.not_gt,pu.not_gt] at diff
    obtain ⟨v,⟨sv,vu⟩,hv⟩ := zero
    exact ⟨v,sv,vu,mul_eq_zero_of_right _ hv⟩
  · obtain ⟨v,sv,vu,hv⟩ := sep a d s u su hs.1 hu.1 same
    exact ⟨v,sv,vu,mul_eq_zero_of_left hv _⟩

private def part (S : Finset P) (f : Expr) (cell : P → ℕ) (c : ℕ) :=
  S.filter (fun p => f.val p ≠ 0 ∧ cell p = c)

/-- A partition into at most m labelled parts, each of mass at most 1/m.
Reserve 32 units in the degree budget to make the doubling step exact. -/
private def splitBound (S : Finset P) (m D : ℕ) : Prop :=
  ∃ (f : Expr) (cell : P → ℕ), f.deg + 32 ≤ D ∧ (∃ q, f.val q ≠ 0) ∧
    (∀ p, cell p < m) ∧ (∀ c, (part S f cell c).card * m ≤ S.card) ∧ separates f cell

private theorem bisectStep (b : Bisection) (S : Finset P) {m D d : ℕ}
    (h : splitBound S m D) (hm : m < d^4) : splitBound S (2*m) (D+4*d) := by
  obtain ⟨f,cell,deg,nz,num,cap,sep⟩ := h
  let T := part S f cell
  obtain ⟨g,deg',nz',both⟩ := b d ((range m).image T)
    ((card_image_le.trans_eq (card_range m)).trans_lt hm)
  refine ⟨f.times g,refineCell cell g,?_,productWitness _ _ nz nz',?_,?_,
    refineSeparation _ _ _ sep⟩
  · rw [Expr.deg]
    omega
  · intro p
    have := num p
    unfold refineCell
    split <;> omega
  intro c
  let U := part S (f.times g) (refineCell cell g) c
  rcases U.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · change U.card * _ ≤ _
    simp [empty]
  have info (p) (hp : p ∈ U) :
      p ∈ T (c/2) ∧ g.val p ≠ 0 ∧ (g.val p < 0 ↔ c = 2*(c/2)) := by
    obtain ⟨inS,nz,tag⟩ := mem_filter.mp hp
    rw [Expr.val,mul_ne_zero_iff] at nz
    unfold refineCell at tag
    refine ⟨mem_filter.mpr ⟨inS,nz.1,?_⟩,nz.2,?_⟩
    · split at tag <;> omega
    · split at tag
      next neg => exact iff_of_true neg (by omega)
      next pos => exact iff_of_false pos (by omega)
  have lt : c/2 < m := (mem_filter.mp (info x hx).1).2.2 ▸ num x
  obtain ⟨neg,pos⟩ := both (T (c/2)) (mem_image_of_mem T (mem_range.mpr lt))
  have small : 2*U.card ≤ (T (c/2)).card := by
    by_cases even : c = 2*(c/2)
    · apply le_trans _ neg
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro p hp
      exact mem_filter.mpr ⟨(info p hp).1,(info p hp).2.2.mpr even⟩
    · apply le_trans _ pos
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro p hp
      obtain ⟨pt,n,e⟩ := info p hp
      exact mem_filter.mpr ⟨pt,(lt_or_gt_of_ne n).resolve_left (mt e.mp even)⟩
  calc
    U.card * (2*m) = 2*U.card*m := by ring
    _ ≤ (T (c/2)).card*m := Nat.mul_le_mul_right m small
    _ ≤ S.card := cap _

/-- Four bisections multiply the number of labels by 16. Throughout
the block the family has fewer than (2k)⁴ members, so each of the four
factors costs at most 8k degrees. -/
private theorem doubling (b : Bisection) (S : Finset P) {k : ℕ} (hk : 0 < k)
    (h : splitBound S (k^4) (32*k)) : splitBound S ((2*k)^4) (32*(2*k)) := by
  have pos := pow_pos hk 4
  have size : (2*k)^4 = 16*k^4 := by rw [mul_pow]; rfl
  have h₁ := bisectStep b S (d:=2*k) h (by omega)
  have h₂ := bisectStep b S (d:=2*k) h₁ (by omega)
  have h₃ := bisectStep b S (d:=2*k) h₂ (by omega)
  have h₄ := bisectStep b S (d:=2*k) h₃ (by omega)
  rw [size,show 16*k^4 = 2*(2*(2*(2*k^4))) by ring,
    show 32*(2*k) = 32*k+4*(2*k)+4*(2*k)+4*(2*k)+4*(2*k) by ring]
  exact h₄

private theorem dyadic (b : Bisection) (S : Finset P) (n : ℕ) :
    splitBound S ((2^n)^4) (32*2^n) := by
  induction n with
  | zero =>
    rw [pow_zero,one_pow,mul_one]
    refine ⟨Expr.const 1,fun _ => 0,le_rfl,⟨0,one_ne_zero⟩,fun _ => Nat.zero_lt_one,?_,?_⟩
    · intro c
      rw [mul_one]
      exact card_filter_le _ _
    · exact fun _ _ _ _ _ _ _ h => (h rfl).elim
  | succ n ih =>
    rw [pow_succ' 2 n]
    exact doubling b S (pow_pos (by decide) n) ih

end Cut

/-- Sign cells of one product suffice for the line-crossing formulation.
Rounding the degree scale down costs a factor of at most 64 in each of
the four dimensions. -/
theorem partitionOfBisection (b : Bisection) : PartitionInput (64^4) := by
  intro S t _
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (x:=(t+32)/32) (y:=2) (by omega) (by decide)
  rw [pow_succ] at hi
  obtain ⟨f,cell,deg,nz,_,cap,sep⟩ := Cut.dyadic b S n
  refine ⟨f,cell,by omega,nz,?_,sep⟩
  intro c
  let U := Cut.part S f cell c
  calc
    U.card * t^4 ≤ U.card * (64*2^n)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 64^4 * (U.card * (2^n)^4) := by rw [mul_pow]; ring
    _ ≤ 64^4 * S.card := Nat.mul_le_mul_left _ (cap c)

end Seven
