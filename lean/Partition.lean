import Tangent

/-! Polynomial partitioning is the external input. The generic chart, the
line-crossing and singular-point estimates, and the cell sums are derived here. -/
noncomputable section
open scoped Classical
open Finset Module Kalai SixFlags.Sweep Submodule
namespace Seven
open Cut

/-- A form of polynomial partitioning for finite point sets in dimension
four. Only the segment separation property of the components is needed. -/
def PartitionInput (C : ℕ) : Prop :=
  ∀ (S : Finset P) (t : ℕ), 0 < t →
  ∃ (f : Expr) (cell : P → ℕ), f.deg ≤ t ∧ (∃ q, f.val q ≠ 0) ∧
    (∀ c, (S.filter (fun p => f.val p ≠ 0 ∧ cell p = c)).card * t^4 ≤ C*S.card) ∧
    ∀ (a d : P) (s u : ℝ), s < u →
      f.val (a + s • d) ≠ 0 → f.val (a + u • d) ≠ 0 →
      cell (a + s • d) ≠ cell (a + u • d) →
      ∃ v : ℝ, s < v ∧ v < u ∧ f.val (a + v • d) = 0

namespace Cut

/-- Label each occupied interval by the number of roots preceding a
representative. Different cells on one line get distinct labels. -/
private theorem crossings (f : Expr) (cell : P → ℕ) (a d : P) (S : Finset ℕ)
    (sep : ∀ (s u : ℝ), s < u →
      f.val (a + s • d) ≠ 0 → f.val (a + u • d) ≠ 0 →
      cell (a + s • d) ≠ cell (a + u • d) →
      ∃ v : ℝ, s < v ∧ v < u ∧ f.val (a + v • d) = 0)
    (rep : ∀ i ∈ S, ∃ s : ℝ, f.val (a + s • d) ≠ 0 ∧ cell (a + s • d) = i) :
    S.card ≤ f.deg+1 := by
  choose! s hs cs using rep
  let q := f.line a d
  let R := q.roots.toFinset
  let before (i : ℕ) := R.filter (fun v => v < s i)
  have dim : R.card ≤ f.deg := by
    apply (Polynomial.card_le_degree_of_subset_roots _).trans (f.line_deg a d)
    exact fun v hv => Multiset.mem_toFinset.mp (show v ∈ R from hv)
  have lt (i) (hi : i ∈ S) (j) (hj : j ∈ S) (e : s i < s j) :
      (before i).card < (before j).card := by
    have n : i ≠ j := by intro h; rw [h] at e; exact lt_irrefl _ e
    obtain ⟨v,hv,hv',hz⟩ := sep _ _ e (hs i hi) (hs j hj)
      (by rw [cs i hi,cs j hj]; exact n)
    have pos : q ≠ 0 := by
      intro h
      apply hs i hi
      rw [← Expr.line_val, show f.line a d = 0 from h, Polynomial.eval_zero]
    have m : v ∈ R := by
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots pos).mpr
      rwa [Polynomial.IsRoot, show q = f.line a d from rfl, Expr.line_val]
    apply card_lt_card
    refine ⟨fun v h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans e⟩,
      fun h => ?_⟩
    exact hv.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨m,hv'⟩))).2.le
  rw [← card_range (f.deg+1)]
  apply card_le_card_of_injOn (fun i => (before i).card)
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans dim))
  · intro i hi j hj h
    rcases lt_trichotomy (s i) (s j) with l|l|l
    · exact ((lt i hi j hj l).ne h).elim
    · rw [← cs i hi,← cs j hj,l]
    · exact ((lt j hj i hi l).ne h.symm).elim

/-- The cell cap makes an integer weighted bound sufficient, with no
square roots or division. -/
private theorem localBound (m n i t C : ℕ) (pt : 0 < t)
    (small : n ≤ C*t^2)
    (inc : i ≤ 16*(m+n) ∨ i^4 ≤ 4096*m^2*n^3) :
    i ≤ (16+8*C)*(m+n*t) := by
  rcases inc with a|a
  · exact a.trans (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pt) _))
  have coef : 4096*C ≤ (16+8*C)^4 := by
    calc
      _ ≤ 4096*C^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
      _ = (8*C)^4 := by rw [mul_pow]; rfl
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (Nat.zero_le _)
  calc
    i^4 ≤ 4096*m^2*n^3 := a
    _ = 4096*m^2*n^2*n := by ring
    _ ≤ 4096*m^2*n^2*(C*t^2) := Nat.mul_le_mul_left _ small
    _ = 4096*C*(m^2*(n*t)^2) := by ring
    _ ≤ (16+8*C)^4*((m+n*t)^2*(m+n*t)^2) := Nat.mul_le_mul coef
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 8} (r : g.Realization E)
  (A B : Finset L) (c : Chart r A B)

omit [FiniteDimensional ℝ E] in
private theorem lineSum (O : Finset L) (sub : O ⊆ A)
    (f : Expr) (cell : P → ℕ)
    (off : ∀ x ∈ O, f.val (c.point x) ≠ 0)
    (sep : ∀ (a d : P) (s u : ℝ), s < u →
      f.val (a + s • d) ≠ 0 → f.val (a + u • d) ≠ 0 →
      cell (a + s • d) ≠ cell (a + u • d) →
      ∃ v : ℝ, s < v ∧ v < u ∧ f.val (a + v • d) = 0)
    (S : Finset ℕ) (U : ℕ → Finset L)
    (hu : ∀ i, U i = O.filter (fun x => cell (c.point x) = i)) :
    ∑ i ∈ S, (B.filter (fun b => ∃ x ∈ U i, b ≤ x)).card ≤ B.card*(f.deg+1) := by
  have per : ∀ b ∈ B, (S.filter (fun i => ∃ x ∈ U i, b ≤ x)).card ≤ f.deg+1 := by
    intro b hb
    apply crossings f cell (c.base b) (c.dir b) _ (sep _ _)
    intro i hi
    obtain ⟨x,hx,bx⟩ := (mem_filter.mp hi).2
    rw [hu] at hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine ⟨c.param b x, ?_⟩
    rw [← c.meet x (sub hx) b hb bx]
    exact ⟨off x hx,he⟩
  have h := sum_le_sum per
  simp only [card_filter, sum_const, smul_eq_mul] at h ⊢
  rw [sum_comm]
  exact h

private theorem offWall (hA : ∀ x ∈ A, g.rk x = 4) (hB : ∀ b ∈ B, g.rk b = 3)
    (N t C : ℕ) (na : A.card ≤ N) (nb : B.card ≤ N) (pt : 0 < t) (ht : N ≤ t^6)
    (f : Expr) (cell : P → ℕ) (deg : f.deg ≤ t)
    (cap : ∀ i, ((A.image c.point).filter
      (fun p => f.val p ≠ 0 ∧ cell p = i)).card * t^4 ≤ C*(A.image c.point).card)
    (sep : ∀ (a d : P) (s u : ℝ), s < u →
      f.val (a + s • d) ≠ 0 → f.val (a + u • d) ≠ 0 →
      cell (a + s • d) ≠ cell (a + u • d) →
      ∃ v : ℝ, s < v ∧ v < u ∧ f.val (a + v • d) = 0) :
    ∑ x ∈ A with f.val (c.point x) ≠ 0, (down B (fun x b => b ≤ x) x).card ≤
      (48+24*C)*N*t := by
  let O := A.filter (fun x => f.val (c.point x) ≠ 0)
  let label (x : L) := cell (c.point x)
  let S := O.image label
  let U (i : ℕ) := O.filter (fun x => label x = i)
  let V (i : ℕ) := B.filter (fun b => ∃ x ∈ U i, b ≤ x)
  let R (x b : L) := b ≤ x
  have oa : O ⊆ A := filter_subset _ _
  have ua (i) : U i ⊆ A := (filter_subset _ _).trans oa
  have small (i) : (U i).card ≤ C*t^2 := by
    have bound : (U i).card ≤ ((A.image c.point).filter
        (fun p => f.val p ≠ 0 ∧ cell p = i)).card := by
      apply card_le_card_of_injOn c.point _ (c.inj.mono (ua i))
      intro x hx
      obtain ⟨ho,hi⟩ := mem_filter.mp hx
      obtain ⟨ha,hn⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha,hn,hi⟩
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t^4 from pow_pos pt _)
    apply ((Nat.mul_le_mul_right _ bound).trans (cap i)).trans
    apply (Nat.mul_le_mul_left _ (card_image_le.trans (na.trans ht))).trans
    exact le_of_eq (by ring)
  have per (i) (_ : i ∈ S) :
      ∑ x ∈ U i, (down B R x).card ≤ (16+8*C)*((V i).card+(U i).card*t) := by
    have e : edgeSet (U i) (V i) R = edgeSet (U i) B R := by
      ext ⟨x,b⟩
      simp only [edgeSet, V, mem_filter, mem_product, R]
      exact ⟨fun ⟨⟨hx,hb,_⟩,h⟩ => ⟨⟨hx,hb⟩,h⟩,
        fun ⟨⟨hx,hb⟩,h⟩ => ⟨⟨hx,hb,x,hx,h⟩,h⟩⟩
    have inc := consecutive r (U i) (V i) R (k:=3) (fun x h => hA x (ua i h))
      (fun b h => hB _ (mem_filter.mp h).1) (fun _ _ h => h)
    apply le_trans _ (localBound _ _ _ _ _ pt (small i) inc)
    rw [e]
    simp only [down, edgeSet, card_filter, sum_product, le_refl]
  have sumV : ∑ i ∈ S, (V i).card ≤ N*(2*t) := by
    apply (lineSum r A B c O oa f cell (fun _ h => (mem_filter.mp h).2)
      sep S U (fun _ => rfl)).trans
    exact Nat.mul_le_mul nb (by omega)
  have sumU : ∑ i ∈ S, (U i).card ≤ N := by
    unfold U
    rw [sum_card_fiberwise_eq_card_filter O S label]
    exact (card_filter_le _ _).trans ((card_le_card oa).trans na)
  have total := sum_le_sum per
  rw [sum_fiberwise_of_maps_to (s:=O) (t:=S) (g:=label) (fun _ h => mem_image_of_mem _ h),
      ← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul] at total
  apply total.trans
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add sumV (Nat.mul_le_mul_right t sumU))).trans
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] in
/-- Across all on-wall incidences, charge each failed containment to a
distinct root of a single polynomial per line, even at singular points. -/
private theorem onWall (f : Expr) (hn : ∃ q, f.val q ≠ 0) :
    ∃ z : L → Submodule ℝ E,
      (∀ x ∈ A, finrank ℝ (z x) = 1 ∧ z x ≤ plane r x) ∧
      ∑ x ∈ A with f.val (c.point x) = 0,
        ((down B (fun x b => b ≤ x) x).filter (fun b => ¬ z x ≤ plane r b)).card ≤
      B.card*f.deg := by
  choose y ny hy using fun x => normal f hn (c.point x)
  let z (x) := ℝ ∙ c.lift x (y x)
  refine ⟨z,fun x hx => ⟨finrank_span_singleton (c.nonzero x hx _ (ny x)),
    (span_singleton_le_iff_mem _ _).mpr (c.inside x hx _)⟩,?_⟩
  let Z := A.filter (fun x => f.val (c.point x) = 0)
  have per (b) (hb : b ∈ B) :
      (Z.filter (fun x => b ≤ x ∧ ¬ z x ≤ plane r b)).card ≤ f.deg := by
    obtain ⟨R,hr,hR⟩ := jumps f (c.base b) (c.dir b)
    apply le_trans _ hr
    apply card_le_card_of_injOn (c.param b)
    · intro x hx
      obtain ⟨hx,bx,bad⟩ := mem_filter.mp hx
      obtain ⟨hx,zero⟩ := mem_filter.mp hx
      apply hR
      apply hy x _ _ _ (c.meet x hx b hb bx) zero
      exact fun h => bad ((span_singleton_le_iff_mem _ _).mpr (c.tangent x hx b hb bx _ h))
    · intro x hx w hw e
      obtain ⟨hx,bx,_⟩ := mem_filter.mp hx
      obtain ⟨hw,bw,_⟩ := mem_filter.mp hw
      have ax := (mem_filter.mp hx).1
      have aw := (mem_filter.mp hw).1
      apply c.inj ax aw
      rw [c.meet x ax b hb bx, c.meet w aw b hb bw, e]
  have total := sum_le_sum per
  simp only [down, filter_filter, card_filter, sum_const, smul_eq_mul] at total ⊢
  rw [sum_comm]
  exact total

end Cut

/-- One projective point in each upper face. The only external input
is polynomial partitioning for finite point sets in dimension four. -/
theorem partition {L E : Type} [Lattice L] [BoundedOrder L]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {g : Grading L 8} (r : g.Realization E) (A B : Finset L)
    (hA : ∀ x ∈ A, g.rk x = 4) (hB : ∀ b ∈ B, g.rk b = 3)
    (N t C : ℕ) (na : A.card ≤ N) (nb : B.card ≤ N)
    (pt : 0 < t) (ht : N ≤ t^6) (data : PartitionInput C) :
    ∃ z : L → Submodule ℝ E, (∀ x ∈ A, finrank ℝ (z x) = 1 ∧ z x ≤ plane r x) ∧
      ∑ x ∈ A, ((down B (fun x b => b ≤ x) x).filter (fun b => ¬ z x ≤ plane r b)).card ≤
      (49+24*C)*N*t := by
  obtain ⟨c⟩ := chart r A B hA hB
  obtain ⟨f,cell,deg,hn,cap,sep⟩ := data (A.image c.point) t pt
  obtain ⟨z,hz,on⟩ := onWall r A B c f hn
  have off := offWall r A B c hA hB N t C na nb pt ht f cell deg cap sep
  refine ⟨z,hz,?_⟩
  rw [← sum_filter_add_sum_filter_not A (fun x => f.val (c.point x) = 0)]
  apply (Nat.add_le_add (on.trans (Nat.mul_le_mul nb deg))
    ((sum_le_sum (fun _ _ => card_filter_le _ _)).trans off)).trans
  exact le_of_eq (by ring)

end Seven
