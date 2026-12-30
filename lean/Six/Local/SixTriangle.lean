import Six.Local.SixCells
/-! Triangle and matching rules in the lattice. -/
noncomputable section
open scoped Classical
open Finset Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {a b c e h t r z x y : L} {i j : ℕ}

omit [Lattice L] [BoundedOrder L] [Fintype L] in
lemma intersect {s u v : Finset L} (su : u ⊆ s) (sv : v ⊆ s)
    (hs : s.card = 3) (hu : u.card = 2) (hv : v.card = 2) : ∃ x ∈ u, x ∈ v := by
  have a := card_le_card (union_subset su sv)
  have b := card_union_add_card_inter u v
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (u ∩ v).card by omega)
  exact ⟨p,mem_inter.mp hp⟩

lemma belowPair (ha : g.rk a + 1 = i)
    (n : (slice g a i b).card = 3) (hx : x ∈ slice g a (i+1) b)
    (hy : y ∈ slice g a (i+1) b) :
    ∃ t ∈ slice g a i x, t ∈ slice g a i y := by
  obtain ⟨rx,ax,xb⟩ := mem.mp hx
  obtain ⟨ry,ay,yb⟩ := mem.mp hy
  apply intersect (s:=slice g a i b) _ _ n (two ax ha rx) (two ay ha ry)
  · rw [← downFilter xb]; exact filter_subset _ _
  · rw [← downFilter yb]; exact filter_subset _ _

lemma abovePair (hb : g.rk b = i+2)
    (n : (slice g a (i+1) b).card = 3) (hx : x ∈ slice g a i b)
    (hy : y ∈ slice g a i b) :
    ∃ r ∈ slice g x (i+1) b, r ∈ slice g y (i+1) b := by
  obtain ⟨rx,ax,xb⟩ := mem.mp hx
  obtain ⟨ry,ay,yb⟩ := mem.mp hy
  apply intersect (s:=slice g a (i+1) b) _ _ n
    (two xb (by omega) hb) (two yb (by omega) hb)
  · rw [← upFilter ax]; exact filter_subset _ _
  · rw [← upFilter ay]; exact filter_subset _ _

omit [Fintype L] in
lemma meetEq (xa : a ≤ x) (ya : a ≤ y) (rx : g.rk x = g.rk a + 1)
    (ry : g.rk y = g.rk x) (ne : x ≠ y) : x ⊓ y = a := by
  symm
  apply g.eq_rank (le_inf xa ya)
  have l : x ⊓ y < x := inf_lt_left.mpr (fun u => ne (g.eq_rank u ry.symm))
  have := g.strict l
  have := g.strict.monotone (le_inf xa ya)
  omega

omit [Fintype L] in
lemma joinEq (xb : x ≤ b) (yb : y ≤ b) (rx : g.rk b = g.rk x + 1)
    (ry : g.rk y = g.rk x) (ne : x ≠ y) : x ⊔ y = b :=
  g.join_other xb yb rx ry ne.symm

lemma matched_unique (ch : Exact g e h) (ht : t ∈ slice g e 3 h)
    (hx : x ∈ slice g t 4 h) (hy : y ∈ slice g t 4 h) (mx : Q g x) (my : Q g y) :
    x = y := by
  have nt : ¬P g t := fun pt =>
    never (mem.mp ht).1 (mem.mp hx).1 (mem.mp hx).2.1 pt mx
  exact card_le_one.mp (ch.perfect t ht nt).le x (mem_filter.mpr ⟨hx,mx⟩)
    y (mem_filter.mpr ⟨hy,my⟩)

lemma vunique (ch : Exact g e h) (hz : z ∈ slice g e 5 h)
    (hx : x ∈ slice g e 3 z) (hy : y ∈ slice g e 3 z) (mx : P g x) (my : P g y) :
    x = y := by
  obtain ⟨r,hx',hy'⟩ := abovePair (i:=3) (mem.mp hz).1 (ch.tri z hz) hx hy
  obtain ⟨rr,xr,rz⟩ := mem.mp hx'
  have hr : r ∈ slice g e 4 h :=
    mem.mpr ⟨rr,(mem.mp hx).2.1.trans xr,rz.trans (mem.mp hz).2.2⟩
  exact card_le_one.mp (ch.independent r hr)
    x (mem_filter.mpr ⟨mem.mpr ⟨(mem.mp hx).1,(mem.mp hx).2.1,xr⟩,mx⟩)
    y (mem_filter.mpr ⟨mem.mpr ⟨(mem.mp hy).1,(mem.mp hy).2.1,(mem.mp hy').2.1⟩,my⟩)

lemma triLow (ch : Exact g e h) (re : g.rk e = 2) (hz : z ∈ slice g e 5 h) :
    (slice g e 3 z).card = 3 :=
  (polygon (i:=3) (by rw [re]) (mem.mp hz).1).trans (ch.tri z hz)

lemma eunique (ch : Exact g e h) (re : g.rk e = 2) (hz : z ∈ slice g e 5 h)
    (hx : x ∈ slice g e 4 z) (hy : y ∈ slice g e 4 z) (mx : Q g x) (my : Q g y) :
    x = y := by
  obtain ⟨t,hx',hy'⟩ := belowPair (i:=3) (by rw [re]) (triLow ch re hz) hx hy
  obtain ⟨rt,et,tx⟩ := mem.mp hx'
  have zh := (mem.mp hz).2.2
  have xh := (mem.mp hx).2.2.trans zh
  have yh := (mem.mp hy).2.2.trans zh
  exact matched_unique ch (mem.mpr ⟨rt,et,tx.trans xh⟩)
    (mem.mpr ⟨(mem.mp hx).1,tx,xh⟩) (mem.mpr ⟨(mem.mp hy).1,(mem.mp hy').2.2,yh⟩) mx my

lemma onBoth (ch : Exact g e h) (re : g.rk e = 2)
    (hz : z ∈ slice g e 5 h) (ht : t ∈ slice g e 3 z) (pt : P g t)
    (hx : x ∈ slice g e 4 z) (mx : Q g x)
    (hr : r ∈ slice g t 4 z) (hy : y ∈ slice g e 3 r) (ne : y ≠ t) :
    y ≤ x := by
  have r' : r ∈ slice g e 4 z :=
    mem.mpr ⟨(mem.mp hr).1,(mem.mp ht).2.1.trans (mem.mp hr).2.1,(mem.mp hr).2.2⟩
  obtain ⟨u,hu,hu'⟩ := belowPair (i:=3) (by rw [re]) (triLow ch re hz) r' hx
  have t' : t ∈ slice g e 3 r :=
    mem.mpr ⟨(mem.mp ht).1,(mem.mp ht).2.1,(mem.mp hr).2.1⟩
  have eq := eqTwo (two (mem.mp r').2.1 (by rw [re]) (mem.mp r').1) hy t' ne
  rw [eq,mem_insert,mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact (mem.mp hu').2.2
  · exact (never (mem.mp ht).1 (mem.mp hx).1 (mem.mp hu').2.2 pt mx).elim

/-- At a marked vertex only one facet can have a matching edge. -/
lemma winner (ch : Exact g e h) (re : g.rk e = 2) (rh : g.rk h = 6)
    (ht : t ∈ slice g e 3 h) (pt : P g t)
    (ha : a ∈ slice g t 5 h) (hb : b ∈ slice g t 5 h) (ca : cut g e a) (cb : cut g e b) :
    a = b := by
  obtain ⟨rt,et,th⟩ := mem.mp ht
  obtain ⟨ra,ta,ah⟩ := mem.mp ha
  obtain ⟨rb,tb,bh⟩ := mem.mp hb
  obtain ⟨r,hr,hr'⟩ := belowPair (i:=4) (by rw [rt]) (simple rt rh th pt) ha hb
  obtain ⟨rr,tr,ra'⟩ := mem.mp hr
  obtain ⟨y,hy,ne⟩ := other (i:=3) (et.trans tr) (by rw [re]) rr t
  obtain ⟨u,hu⟩ := ca
  obtain ⟨w,hw⟩ := cb
  obtain ⟨hu,mu⟩ := mem_filter.mp hu
  obtain ⟨hw,mw⟩ := mem_filter.mp hw
  have yu := onBoth ch re (mem.mpr ⟨ra,et.trans ta,ah⟩)
    (mem.mpr ⟨rt,et,ta⟩) pt hu mu hr hy ne
  have yw := onBoth ch re (mem.mpr ⟨rb,et.trans tb,bh⟩)
    (mem.mpr ⟨rt,et,tb⟩) pt hw mw hr' hy ne
  have eq : u = w := matched_unique ch
    (mem.mpr ⟨(mem.mp hy).1,(mem.mp hy).2.1,(mem.mp hy).2.2.trans (ra'.trans ah)⟩)
    (mem.mpr ⟨(mem.mp hu).1,yu,(mem.mp hu).2.2.trans ah⟩)
    (mem.mpr ⟨(mem.mp hw).1,yw,(mem.mp hw).2.2.trans bh⟩) mu mw
  subst w
  have ru : r ≠ u := fun eq => never rt rr tr pt (eq.symm ▸ mu)
  have rr' := (mem.mp hu).1
  exact (joinEq (g:=g) ra' (mem.mp hu).2.2 (by omega) (by omega) ru).symm.trans
    (joinEq (g:=g) (mem.mp hr').2.2 (mem.mp hw).2.2 (by omega) (by omega) ru)

end SixFlags.Local
