import Six.Local.SixTriangle
/-! Euler and the mark counts determine the ordinary subgraph exactly. -/
noncomputable section
open scoped Classical
open Finset Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {a b c e h t r z x y : L} {i j : ℕ}

def touch (g : Grading L 7) (a : L) (i : ℕ) (b : L) (m : L → Prop) : Prop :=
  ((slice g a i b).filter m).Nonempty

lemma touch_iff {m : L → Prop} : touch g a i b m ↔ ∃ x ∈ slice g a i b, m x := by
  simp [touch, Finset.Nonempty]

lemma cut_iff : cut g a b ↔ ∃ r ∈ slice g a 4 b, Q g r := touch_iff

lemma marked_count (g : Grading L 7) (a b : L) (i j k : ℕ) (m f : L → Prop) [DecidablePred f]
    (deg : ∀ x ∈ slice g a i b, m x → ((slice g x j b).filter f).card = k)
    (uniq : ∀ y ∈ slice g a j b, ∀ x ∈ slice g a i y, ∀ z ∈ slice g a i y,
      m x → m z → x = z) :
    (((slice g a j b).filter f).filter (fun y => touch g a i y m)).card =
      ((slice g a i b).filter m).card * k := by
  let s := (slice g a i b).filter m
  let u := (slice g a j b).filter f
  have d (x : L) (hx : x ∈ s) : (u.filter (x ≤ ·)).card = k := by
    obtain ⟨hx,mx⟩ := mem_filter.mp hx
    unfold u
    rw [filter_comm,upFilter (mem.mp hx).2.1]
    exact deg x hx mx
  rw [← sum_const_nat d,flip s u (· ≤ ·)]
  rw [card_filter]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  unfold s
  rw [filter_comm,downFilter (mem.mp hy).2.2]
  have le : ((slice g a i y).filter m).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    exact uniq y hy x (mem_filter.mp hx).1 z (mem_filter.mp hz).1
      (mem_filter.mp hx).2 (mem_filter.mp hz).2
  split
  next hp => exact (le.antisymm (card_pos.mpr hp)).symm
  next hn => exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).symm

def ord (g : Grading L 7) (e h : L) :=
  (slice g e 3 h).filter (fun t => ¬ P g t)

def plain (g : Grading L 7) (e h : L) :=
  (slice g e 4 h).filter (fun r => ¬ touch g e 3 r (P g))

lemma ordinary_eq (ch : Exact g e h) (re : g.rk e = 2) :
    (ord g e h).card = ((slice g e 4 h).filter (Q g)).card * 2 := by
  let s := (slice g e 4 h).filter (Q g)
  let u := slice g e 3 h
  have d (r) (hr : r ∈ s) : (u.filter (· ≤ r)).card = 2 := by
    obtain ⟨rr,er,rh⟩ := mem.mp (mem_filter.mp hr).1
    unfold u
    rw [downFilter rh]
    exact two er (by rw [re]) rr
  rw [← sum_const_nat d,flip s u (fun r t => t ≤ r)]
  unfold ord
  rw [card_filter]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨rt,et,_⟩ := mem.mp ht
  unfold s
  rw [filter_comm,upFilter et]
  split
  next nt => exact (ch.perfect t ht nt).symm
  next pt =>
    symm
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hr,mr⟩ := mem_filter.mp hr
    exact never rt (mem.mp hr).1 (mem.mp hr).2.1 (not_not.mp pt) mr

omit [Lattice L] [BoundedOrder L] [Fintype L] in
lemma one_of_unique {s : Finset L} {f : L → Prop} (ex : ∃ x ∈ s, f x)
    (u : ∀ x ∈ s, ∀ y ∈ s, f x → f y → x = y) :
    (s.filter f).card = 1 := by
  apply le_antisymm
  · exact card_le_one.mpr (fun x hx y hy =>
      u x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  obtain ⟨x,hx,fx⟩ := ex
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fx⟩⟩

lemma pcount (ch : Exact g e h) (rh : g.rk h = 6) :
    ((slice g e 5 h).filter (fun z => touch g e 3 z (P g))).card =
      ((slice g e 3 h).filter (P g)).card * 3 := by
  have d (t) (ht : t ∈ slice g e 3 h) (pt : P g t) :
      ((slice g t 5 h).filter (fun _ => True)).card = 3 := by
    obtain ⟨rt,_,th⟩ := mem.mp ht
    rw [filter_true,← polygon (i:=4) (by rw [rt]) rh]
    exact simple rt rh th pt
  simpa only [filter_true] using marked_count g e h 3 5 3 (P g) (fun _ => True) d
    (fun z hz _ ht _ hs => vunique ch hz ht hs)

lemma qcount (ch : Exact g e h) (re : g.rk e = 2) (rh : g.rk h = 6) :
    ((slice g e 5 h).filter (cut g e)).card =
      ((slice g e 4 h).filter (Q g)).card * 2 := by
  have d (r) (hr : r ∈ slice g e 4 h) (_ : Q g r) :
      ((slice g r 5 h).filter (fun _ => True)).card = 2 := by
    obtain ⟨rr,_,hr⟩ := mem.mp hr
    rw [filter_true]
    exact two hr (by rw [rr]) rh
  have w := marked_count g e h 4 5 2 (Q g) (fun _ => True) d
    (fun z hz _ hx _ hy => eunique ch re hz hx hy)
  rw [filter_true] at w
  exact w

lemma bothcount (ch : Exact g e h) (re : g.rk e = 2) (rh : g.rk h = 6) :
    (((slice g e 5 h).filter (cut g e)).filter (fun z => touch g e 3 z (P g))).card =
      ((slice g e 3 h).filter (P g)).card := by
  rw [← Nat.mul_one (((slice g e 3 h).filter (P g)).card)]
  apply marked_count
  · intro t ht pt
    exact one_of_unique (ch.opposite t ht pt)
      (fun _ ha _ hb => winner ch re rh ht pt ha hb)
  · exact fun _ hz _ hx _ hy => vunique ch hz hx hy

lemma markedSides (ch : Exact g e h) (rh : g.rk h = 6) :
    ((slice g e 4 h).filter (fun r => touch g e 3 r (P g))).card =
      ((slice g e 3 h).filter (P g)).card * 3 := by
  have d (t) (ht : t ∈ slice g e 3 h) (pt : P g t) :
      ((slice g t 4 h).filter (fun _ => True)).card = 3 := by
    rw [filter_true]
    exact simple (mem.mp ht).1 rh (mem.mp ht).2.2 pt
  have w := marked_count g e h 3 4 3 (P g) (fun _ => True) d (fun r hr x hx y hy mx my =>
    card_le_one.mp (ch.independent r hr) x (mem_filter.mpr ⟨hx,mx⟩) y (mem_filter.mpr ⟨hy,my⟩))
  rw [filter_true] at w
  exact w

lemma exactCounts (ch : Exact g e h) (re : g.rk e = 2) (rh : g.rk h = 6) :
    (ord g e h).card = 4 ∧ (plain g e h).card = 6 ∧
      ((slice g e 4 h).filter (Q g)).card = 2 ∧ (slice g e 4 h).card ≤ 18 := by
  let s := slice g e 5 h
  let a := s.filter (fun z => touch g e 3 z (P g))
  let b := s.filter (cut g e)
  have un : a ∪ b = s := by
    ext z
    simp only [a,b,mem_union,mem_filter]
    exact ⟨fun u => u.elim And.left And.left,fun hz =>
      (ch.covered z hz).elim (fun h => Or.inl ⟨hz,h⟩) (fun h => Or.inr ⟨hz,h⟩)⟩
  have inter : a ∩ b = b.filter (fun z => touch g e 3 z (P g)) := by
    ext z
    simp [a,b,and_left_comm,and_assoc,and_comm]
  have eq := card_union_add_card_inter a b
  rw [un,inter] at eq
  unfold a b s at eq
  rw [bothcount ch re rh,pcount ch rh,qcount ch re rh] at eq
  have ns := countPairs g e h 4 5
  have d (r) (hr : r ∈ slice g e 4 h) : (slice g r 5 h).card = 2 := by
    obtain ⟨rr,_,hr⟩ := mem.mp hr
    exact two hr (by rw [rr]) rh
  rw [sum_const_nat d,sum_const_nat ch.tri] at ns
  have euler := ch.euler
  have vc := card_filter_add_card_filter_not (s:=slice g e 3 h) (P g)
  have ec := card_filter_add_card_filter_not (s:=slice g e 4 h) (fun r => touch g e 3 r (P g))
  rw [markedSides ch rh] at ec
  have oc := ordinary_eq ch re
  have lc : ((slice g e 3 h).filter (P g)).card * 3 ≤ (slice g e 5 h).card :=
    (pcount ch rh).symm.le.trans (card_filter_le _ _)
  unfold ord at *
  unfold plain
  omega

end SixFlags.Local
