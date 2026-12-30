import Six.Local.SixObstruction
import Kalai.CutReverse
import Mathlib.Tactic.Ring

/-! Every full flag of a graded lattice of rank seven lies within four
moves of a three-dimensional cell whose exactness test fails. -/
noncomputable section
open scoped Classical
open Finset Kalai OrderDual
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {e h t r z v w : L} {f k : g.Flag} {n : ℕ}

theorem windowSize (f : g.Flag) (ex : Exact g (f.get 2) (f.get 6)) :
    (f.window 2 6).card ≤ 72 := by
  have re := f.rank (show 2 ≤ 7 by decide)
  have rh := f.rank (show 6 ≤ 7 by decide)
  let s := slice g (f.get 2) 4 (f.get 6)
  have fix (k) (hk : k ∈ f.window 2 6) :
      k.get 1 = f.get 1 ∧ k.get 2 = f.get 2 ∧ k.get 6 = f.get 6 := by
    have w := Grading.Flag.mem_window.mp hk
    exact ⟨w 1 (by decide) (by decide),w 2 (by decide) (by decide),w 6 (by decide) (by decide)⟩
  have w (r) (hr : r ∈ s) :
      ((f.window 2 6).filter fun k => k.get 4 = r).card ≤ 4 := by
    obtain ⟨rr,er,rh'⟩ := mem.mp hr
    let u := slice g (f.get 2) 3 r ×ˢ slice g r 5 (f.get 6)
    have eq : u.card = 4 := by
      unfold u
      rw [card_product,two er (by rw [re]) rr,two rh' (by rw [rr]) rh]
    refine le_trans ?_ eq.le
    apply card_le_card_of_injOn (fun k : g.Flag => (k.get 3,k.get 5))
    · intro k hk
      obtain ⟨hk,h4⟩ := mem_filter.mp hk
      obtain ⟨_,h2,h6⟩ := fix k hk
      unfold u
      rw [← h2,← h6,← h4]
      exact mem_product.mpr ⟨mem.mpr ⟨k.rank (by decide),k.mono (by decide),k.mono (by decide)⟩,
        mem.mpr ⟨k.rank (by decide),k.mono (by decide),k.mono (by decide)⟩⟩
    · intro a ha b hb eq
      obtain ⟨ha,h4⟩ := mem_filter.mp ha
      obtain ⟨hb,k4⟩ := mem_filter.mp hb
      obtain ⟨h1,h2,h6⟩ := fix a ha
      obtain ⟨k1,k2,k6⟩ := fix b hb
      simp only [Prod.mk.injEq] at eq
      apply Grading.Flag.ext
      intro i hi
      interval_cases i <;> simp only [Grading.Flag.bot,Grading.Flag.top,h1,h2,h4,h6,
        k1,k2,k4,k6,eq.1,eq.2]
  have cover (k) (hk : k ∈ f.window 2 6) : k.get 4 ∈ s := by
    obtain ⟨_,h2,h6⟩ := fix k hk
    unfold s
    rw [← h2,← h6]
    exact mem.mpr ⟨k.rank (by decide),k.mono (by decide),k.mono (by decide)⟩
  have eq := sum_card_fiberwise_eq_card_filter (f.window 2 6) s (fun k => k.get 4)
  rw [filter_true_of_mem cover] at eq
  have a := sum_le_sum w
  rw [eq,sum_const,smul_eq_mul] at a
  have n : s.card ≤ 18 := (exactCounts ex re rh).2.2.2
  omega

theorem windowDual (f : g.Flag) (ex : Facet g (f.get 1) (f.get 5)) :
    (f.window 1 5).card ≤ 72 := by
  have w := windowSize (g.reverseFlag f) (by
    rw [g.reverse_get f (show 2 ≤ 7 by decide),g.reverse_get f (show 6 ≤ 7 by decide)]
    exact ex)
  rw [g.window_reverse f (by decide) (by decide)] at w
  exact w

def exceptions (g : Grading L 7) : Finset g.Flag :=
  univ.filter fun f => ¬Exact g (f.get 2) (f.get 6) ∨ ¬Facet g (f.get 1) (f.get 5)

def moves (f : g.Flag) : Finset g.Flag :=
  (if Exact g (f.get 2) (f.get 6) then f.window 2 6 else ∅) ∪
  (if Facet g (f.get 1) (f.get 5) then f.window 1 5 else ∅)

def near (g : Grading L 7) : ℕ → Finset g.Flag
  | 0 => exceptions g
  | n+1 => exceptions g ∪ (near g n).biUnion moves

lemma moveBound (f : g.Flag) : (moves f).card ≤ 144 := by
  refine (card_union_le _ _).trans (Nat.add_le_add (b:=72) (d:=72) ?_ ?_)
  · split
    next w => exact windowSize f w
    simp
  · split
    next w => exact windowDual f w
    simp

lemma nearBound (g : Grading L 7) (n : ℕ) :
    (near g n).card ≤ (exceptions g).card * ∑ j ∈ range (n+1), 144^j := by
  induction n with
  | zero => simp [near]
  | succ n ih =>
    rw [near]
    calc
      _ ≤ (exceptions g).card + ((near g n).biUnion moves).card := card_union_le _ _
      _ ≤ (exceptions g).card + ∑ f ∈ near g n, (moves f).card :=
        Nat.add_le_add_left card_biUnion_le _
      _ ≤ (exceptions g).card + ∑ _f ∈ near g n, 144 :=
        Nat.add_le_add_left (sum_le_sum fun f _ => moveBound f) _
      _ = (exceptions g).card + (near g n).card * 144 := by simp
      _ ≤ (exceptions g).card + ((exceptions g).card * ∑ j ∈ range (n+1), 144^j) * 144 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ ih) _
      _ = _ := by
        rw [sum_range_succ' (fun j => (144:ℕ)^j) (n+1)]
        simp only [pow_succ, ← sum_mul, pow_zero]
        ring

lemma good (h : f ∉ near g n) :
    Exact g (f.get 2) (f.get 6) ∧ Facet g (f.get 1) (f.get 5) := by
  have hb : f ∉ exceptions g := by
    cases n with
    | zero => exact h
    | succ n => exact fun hf => h (mem_union_left _ hf)
  simpa [exceptions] using hb

lemma stepV (hf : f ∉ near g (n+1))
    (a : f.get 1 = k.get 1) (b : f.get 2 = k.get 2) (c : f.get 6 = k.get 6) :
    k ∉ near g n := by
  intro hk
  apply hf
  refine mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_union_left _ ?_⟩)
  have e : Exact g (k.get 2) (k.get 6) := by rw [← b,← c]; exact (good hf).1
  rw [ite_eq_left e]
  apply Grading.Flag.mem_window.mpr
  intro i hi h
  interval_cases i <;> first | assumption | simp | omega

lemma stepZ (hf : f ∉ near g (n+1))
    (a : f.get 1 = k.get 1) (b : f.get 5 = k.get 5) (c : f.get 6 = k.get 6) :
    k ∉ near g n := by
  intro hk
  apply hf
  refine mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_union_right _ ?_⟩)
  have e : Facet g (k.get 1) (k.get 5) := by rw [← a,← b]; exact (good hf).2
  rw [ite_eq_left e]
  apply Grading.Flag.mem_window.mpr
  intro i hi h
  interval_cases i <;> first | assumption | simp | omega

lemma extend (rv : g.rk v = 1) (rz : g.rk z = 5) (rh : g.rk h = 6)
    (he : e ∈ slice g v 2 z) (zh : z ≤ h) :
    ∃ f : g.Flag, f.get 1 = v ∧ f.get 2 = e ∧ f.get 5 = z ∧ f.get 6 = h := by
  obtain ⟨re,ve,ez⟩ := mem.mp he
  obtain ⟨t,et,tz,rt⟩ := g.step (ez.lt_of_ne (fun u => by rw [u] at re; omega))
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (slice g t 4 z).card by
    rw [two tz (by omega) rz]; decide)
  obtain ⟨rr,tr,rz'⟩ := mem.mp hr
  let f : ℕ → L
    | 0 => ⊥
    | 1 => v
    | 2 => e
    | 3 => t
    | 4 => r
    | 5 => z
    | 6 => h
    | _ => ⊤
  have fm (i) (hi : i < 7) : f i ≤ f (i+1) := by
    interval_cases i
    · exact bot_le
    · exact ve
    · exact et.le
    · exact tr
    · exact rz'
    · exact zh
    · exact le_top
  have fr (i) (hi : i ≤ 7) : g.rk (f i) = i := by
    interval_cases i <;> simp only [f,g.bot,g.top] <;> omega
  exact ⟨Grading.Flag.ofFun f fm fr,rfl,rfl,rfl,rfl⟩

def Safe (g : Grading L 7) (v z h : L) (n : ℕ) : Prop :=
  ∃ f : g.Flag, f.get 1 = v ∧ f.get 5 = z ∧ f.get 6 = h ∧ f ∉ near g n

lemma cross (s : Safe g v z h (n+2)) (ht : t ∈ slice g v 3 z) :
    ∀ w ∈ slice g t 5 h, Safe g v w h n := by
  obtain ⟨f,rfl,rfl,rfl,hf⟩ := s
  obtain ⟨rt,vt,tz⟩ := mem.mp ht
  have rv := f.rank (show 1≤7 by decide)
  have rz := f.rank (show 5≤7 by decide)
  have rh := f.rank (show 6≤7 by decide)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (slice g (f.get 1) 2 t).card by
    rw [two vt (by omega) rt]; decide)
  obtain ⟨re,ve,et⟩ := mem.mp he
  obtain ⟨k,k1,k2,k5,k6⟩ := extend rv rz rh
    (mem.mpr ⟨re,ve,et.trans tz⟩) (f.mono (by decide))
  have hk := stepZ hf k1.symm k5.symm k6.symm
  intro w hw
  obtain ⟨rw,tw,wh⟩ := mem.mp hw
  obtain ⟨u,u1,u2,u5,u6⟩ := extend rv rw rh (mem.mpr ⟨re,ve,et.trans tw⟩) wh
  exact ⟨u,u1,u5,u6,stepV hk (k1.trans u1.symm) (k2.trans u2.symm) (k6.trans u6.symm)⟩

/-- A move in the current facet reaches each endpoint of t. A second
move there reaches each incident facet, which is all the test uses. -/
lemma inspect (s : Safe g v z h (n+2)) (ht : t ∈ slice g v 3 z) : Clean g v t h := by
  intro w hw
  obtain ⟨k,k1,k5,k6,hk⟩ := cross s ht w hw
  have fac := (good hk).2
  rw [k1,k5] at fac
  refine ⟨fac,?_⟩
  intro e he
  obtain ⟨f,rfl,rfl,rfl,hf⟩ := s
  obtain ⟨re,ve,et⟩ := mem.mp he
  obtain ⟨u,u1,u2,u5,u6⟩ := extend (f.rank (by decide)) (f.rank (by decide))
    (f.rank (by decide)) (mem.mpr ⟨re,ve,et.trans (mem.mp ht).2.2⟩) (f.mono (by decide))
  have ex := (good (stepZ hf u1.symm u5.symm u6.symm)).1
  rw [u2,u6] at ex
  exact ex

theorem within_four (f : g.Flag) : f ∈ near g 4 := by
  by_contra hf
  have rv := f.rank (show 1≤7 by decide)
  have rz := f.rank (show 5≤7 by decide)
  have rh := f.rank (show 6≤7 by decide)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((slice g (f.get 1) 3 (f.get 5)).filter (P g)).card by
    rw [contains_mark (good hf).2 rv rz]; decide)
  obtain ⟨ht,pt⟩ := mem_filter.mp ht
  have s : Safe g (f.get 1) (f.get 5) (f.get 6) 4 := ⟨f,rfl,rfl,rfl,hf⟩
  obtain ⟨rt,vt,tz⟩ := mem.mp ht
  exact obstruction rv rh (mem.mpr ⟨rt,vt,tz.trans (f.mono (by decide))⟩)
    pt (inspect s ht) (fun z hz _ hb _ => inspect (cross s ht z hz) hb)

theorem within_five (f : g.Flag) : f ∈ near g 5 := by
  by_contra hf
  exact stepZ hf (k:=f) rfl rfl rfl (within_four f)

theorem local_flag_bound (g : Grading L 7) :
    g.flags ≤ (univ.filter (fun c : g.Flag => ¬Exact g (c.get 2) (c.get 6) ∨
      ¬Exact g.dual (toDual (c.get 5)) (toDual (c.get 1)))).card * 432988561 := by
  have n := nearBound g 4
  rw [show (∑ j ∈ range (4+1), (144:ℕ)^j) = 432988561 by decide] at n
  unfold Grading.flags
  rw [← card_univ]
  exact (card_le_card (fun f _ => within_four f)).trans n

end SixFlags.Local
#print axioms SixFlags.Local.local_flag_bound
