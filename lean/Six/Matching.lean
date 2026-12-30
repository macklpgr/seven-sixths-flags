import Six.Accounting
import Six.Local.SixCount
import extremal.Euler
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {e h t z r x y : L}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

  {a b : L}

def keep (g : Grading L 7) (e h r : L) :=
  Q g r ∧ ∀ t ∈ slice g e 3 r, numQ g t h ≤ 1

def kq (g : Grading L 7) (e h z : L) :=
  ((slice g e 4 z).filter (keep g e h)).card

def prize (g : Grading L 7) (e h z : L) :=
  (slice g e 4 z).card = 3 ∧ 0 < kq g e h z

theorem qEnds (re : g.rk e = 2) (h : L) :
    ∑ t ∈ slice g e 3 h, numQ g t h = 2*numQ g e h := by
  unfold numQ
  simp only [card_filter]
  rw [switch g e h 3 4 (fun _ r => if Q g r then 1 else 0),mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [sum_const,smul_eq_mul,two (mem.mp hr).2.1 (by rw [re]) (mem.mp hr).1]

theorem matchLoss (g : Grading L 7) (e h : L) :
    numQ g e h ≤ kq g e h h + 2*excessQ g e h := by
  have ex : (∑ r ∈ slice g e 4 h, ∑ t ∈ slice g e 3 r,
      if Q g r ∧ 1 < numQ g t h then 1 else 0) ≤ 2 * excessQ g e h := by
    rw [← switch g e h 3 4 (fun t r => if Q g r ∧ 1 < numQ g t h then 1 else 0)]
    unfold excessQ
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    by_cases u : 1 < numQ g t h
    · simp only [u,and_true,← card_filter]
      change numQ g t h ≤ 2*(numQ g t h - 1)
      omega
    simp [u]
  refine le_trans ?_ (Nat.add_le_add_left ex _)
  unfold numQ kq
  rw [card_filter,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  by_cases qr : Q g r
  · rw [ite_eq_left qr]
    by_cases w : keep g e h r
    · rw [ite_eq_left w]; omega
    have u : ∃ t ∈ slice g e 3 r, 1 < numQ g t h := by
      by_contra! no
      exact w ⟨qr,no⟩
    obtain ⟨t,ht,l⟩ := u
    apply le_add_left
    rw [← card_filter]
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,qr,l⟩⟩
  rw [ite_eq_right qr]
  omega

theorem keep_unique (hx : x ∈ slice g t 4 h) (hy : y ∈ slice g t 4 h)
    (ht : t ∈ slice g e 3 x) (kx : keep g e h x) (qy : Q g y) : x = y :=
  card_le_one.mp (kx.2 t ht) x (mem_filter.mpr ⟨hx,kx.1⟩) y (mem_filter.mpr ⟨hy,qy⟩)

lemma share (tri : (slice g e 4 z).card = 3) (re : g.rk e = 2)
    (hz : z ∈ slice g e 5 h) (ht : t ∈ slice g e 3 z) (pt : P g t)
    (hx : x ∈ slice g e 4 z) (mx : Q g x)
    (hr : r ∈ slice g t 4 z) (hy : y ∈ slice g e 3 r) (ne : y ≠ t) :
    y ≤ x := by
  have r' : r ∈ slice g e 4 z :=
    mem.mpr ⟨(mem.mp hr).1,(mem.mp ht).2.1.trans (mem.mp hr).2.1,(mem.mp hr).2.2⟩
  obtain ⟨u,hu,hu'⟩ := belowPair (i:=3) (by rw [re]) ((polygon (by rw [re] : g.rk e + 1 = 3) (mem.mp hz).1).trans tri) r' hx
  have t' : t ∈ slice g e 3 r :=
    mem.mpr ⟨(mem.mp ht).1,(mem.mp ht).2.1,(mem.mp hr).2.1⟩
  have eq := eqTwo (two (mem.mp r').2.1 (by rw [re]) (mem.mp r').1) hy t' ne
  rw [eq,mem_insert,mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact (mem.mp hu').2.2
  · exact (never (mem.mp ht).1 (mem.mp hx).1 (mem.mp hu').2.2 pt mx).elim

/-- At a marked vertex only one facet can have a matching edge. -/
lemma winner_kept (re : g.rk e = 2) (rh : g.rk h = 6)
    (ht : t ∈ slice g e 3 h) (pt : P g t)
    (ha : a ∈ slice g t 5 h) (hb : b ∈ slice g t 5 h) (ca : prize g e h a) (cb : prize g e h b) :
    a = b := by
  obtain ⟨rt,et,th⟩ := mem.mp ht
  obtain ⟨ra,ta,ah⟩ := mem.mp ha
  obtain ⟨rb,tb,bh⟩ := mem.mp hb
  obtain ⟨r,hr,hr'⟩ := belowPair (i:=4) (by rw [rt]) (simple rt rh th pt) ha hb
  obtain ⟨rr,tr,ra'⟩ := mem.mp hr
  obtain ⟨y,hy,ne⟩ := other (i:=3) (et.trans tr) (by rw [re]) rr t
  obtain ⟨u,hu⟩ := card_pos.mp ca.2
  obtain ⟨w,hw⟩ := card_pos.mp cb.2
  obtain ⟨hu,mu⟩ := mem_filter.mp hu
  obtain ⟨hw,mw⟩ := mem_filter.mp hw
  have yu := share ca.1 re (mem.mpr ⟨ra,et.trans ta,ah⟩)
    (mem.mpr ⟨rt,et,ta⟩) pt hu mu.1 hr hy ne
  have yw := share cb.1 re (mem.mpr ⟨rb,et.trans tb,bh⟩)
    (mem.mpr ⟨rt,et,tb⟩) pt hw mw.1 hr' hy ne
  have eq : u = w := keep_unique
    (mem.mpr ⟨(mem.mp hu).1,yu,(mem.mp hu).2.2.trans ah⟩)
    (mem.mpr ⟨(mem.mp hw).1,yw,(mem.mp hw).2.2.trans bh⟩)
    (mem.mpr ⟨(mem.mp hy).1,(mem.mp hy).2.1,yu⟩) mu mw.1
  subst w
  have ru : r ≠ u := fun eq => never rt rr tr pt (eq.symm ▸ mu.1)
  have rr' := (mem.mp hu).1
  exact (joinEq (g:=g) ra' (mem.mp hu).2.2 (by omega) (by omega) ru).symm.trans
    (joinEq (g:=g) (mem.mp hr').2.2 (mem.mp hw).2.2 (by omega) (by omega) ru)


theorem kq_triangle (re : g.rk e = 2) (hz : z ∈ slice g e 5 h)
    (tri : (slice g e 4 z).card = 3) : kq g e h z ≤ 1 := by
  have lo := (polygon (by rw [re] : g.rk e + 1 = 3) (mem.mp hz).1).trans tri
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,kx⟩ := mem_filter.mp hx
  obtain ⟨hy,ky⟩ := mem_filter.mp hy
  obtain ⟨t,tx,ty⟩ := belowPair (by rw [re] : g.rk e + 1 = 3) lo hx hy
  exact keep_unique
    (mem.mpr ⟨(mem.mp hx).1,(mem.mp tx).2.2,(mem.mp hx).2.2.trans (mem.mp hz).2.2⟩)
    (mem.mpr ⟨(mem.mp hy).1,(mem.mp ty).2.2,(mem.mp hy).2.2.trans (mem.mp hz).2.2⟩)
    tx kx ky.1

theorem p_triangle (rz : g.rk z = 5) (tri : (slice g e 4 z).card = 3)
    (ha : adj g e z = 0) : numP g e z ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  obtain ⟨b,bx,by'⟩ := abovePair (i:=3) rz tri hx hy
  obtain ⟨rb,xb,bz⟩ := mem.mp bx
  have hb : b ∈ slice g e 4 z := mem.mpr ⟨rb,(mem.mp hx).2.1.trans xb,bz⟩
  have l : numP g e b - 1 = 0 := sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp ha b hb
  exact card_le_one.mp (show numP g e b ≤ 1 by omega)
    x (mem_filter.mpr ⟨mem.mpr ⟨(mem.mp hx).1,(mem.mp hx).2.1,xb⟩,px⟩)
    y (mem_filter.mpr ⟨mem.mpr ⟨(mem.mp hy).1,(mem.mp hy).2.1,(mem.mp by').2.1⟩,py⟩)

def pay (g : Grading L 7) (e z : L) :=
  1 + 8*((slice g e 4 z).card-3) + 3*adj g e z

def bonus (g : Grading L 7) (e h z : L) :=
  if prize g e h z then numP g e z else 0

theorem facet_pay (re : g.rk e = 2) (hz : z ∈ slice g e 5 h) :
    numP g e z ≤ pay g e z ∧
    numP g e z + kq g e h z ≤ pay g e z + bonus g e h z := by
  have rz := (mem.mp hz).1
  have l : 3 ≤ (slice g e 3 z).card := three (mem.mp hz).2.1 (by omega) rz
  have u : numP g e z ≤ (slice g e 3 z).card := card_filter_le _ _
  have w : kq g e h z ≤ (slice g e 4 z).card := card_filter_le _ _
  have eq := polygon (by rw [re] : g.rk e + 1 = 3) rz
  change (slice g e 3 z).card = (slice g e 4 z).card at eq
  unfold pay bonus
  by_cases tri : (slice g e 4 z).card = 3
  · have b := kq_triangle re hz tri
    have p := p_triangle rz tri
    unfold prize
    split <;> omega
  omega


theorem paySum (rh : g.rk h = 6) (e : L) :
    ∑ z ∈ slice g e 5 h, pay g e z =
      (slice g e 5 h).card + 8 * delta g e h + 6 * adj g e h := by
  have a : (∑ z ∈ slice g e 5 h, adj g e z) = 2 * adj g e h := by
    unfold adj
    rw [← switch g e h 4 5 (fun b _ => ((slice g e 3 b).filter (P g)).card - 1),mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [sum_const,smul_eq_mul,two (mem.mp hb).2.2 (by rw [(mem.mp hb).1]) rh]
  simp only [pay,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,a,delta]
  ring

theorem pSum (rh : g.rk h = 6) (e : L) :
    ∑ z ∈ slice g e 5 h, numP g e z = 3*numP g e h := by
  unfold numP
  simp only [card_filter]
  rw [← switch g e h 3 5 (fun t _ => if P g t then 1 else 0),mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [sum_const,smul_eq_mul]
  by_cases pt : P g t
  · have rt := (mem.mp ht).1
    have u := (polygon (by rw [rt] : g.rk t + 1 = 4) rh).symm.trans
      (simple rt rh (mem.mp ht).2.2 pt)
    rw [u]
  simp [pt]

theorem kqSum (rh : g.rk h = 6) (e : L) :
    ∑ z ∈ slice g e 5 h, kq g e h z = 2*kq g e h h := by
  unfold kq
  simp only [card_filter]
  rw [← switch g e h 4 5 (fun b _ => if keep g e h b then 1 else 0),mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [sum_const,smul_eq_mul,two (mem.mp hb).2.2 (by rw [(mem.mp hb).1]) rh]

theorem bonusSum (g : Grading L 7) (e h : L) :
    (∑ z ∈ slice g e 5 h, bonus g e h z) =
    ∑ t ∈ slice g e 3 h, if P g t then ((slice g t 5 h).filter (prize g e h)).card else 0 := by
  have eq (z) : bonus g e h z =
      ∑ t ∈ slice g e 3 z, if P g t then (if prize g e h z then 1 else 0) else 0 := by
    by_cases w : prize g e h z <;> simp [bonus,w,numP]
  simp_rw [eq]
  rw [← switch g e h 3 5 (fun t z => if P g t then (if prize g e h z then 1 else 0) else 0)]
  apply sum_congr rfl
  intro t ht
  by_cases p : P g t <;> simp [p]

theorem bonus_le (re : g.rk e = 2) (rh : g.rk h = 6) :
    (∑ z ∈ slice g e 5 h, bonus g e h z) ≤ numP g e h := by
  rw [bonusSum,numP,card_filter]
  refine sum_le_sum ?_
  intro t ht
  split
  next pt =>
    apply card_le_one.mpr
    intro x hx y hy
    exact winner_kept re rh ht pt (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  exact le_rfl
