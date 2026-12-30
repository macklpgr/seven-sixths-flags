import Six.Local.SixDegree
/-! Testing a common polygon without choosing a cyclic ordering. -/
noncomputable section
open scoped Classical
open Finset Kalai OrderDual
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {a b c e h t r z x y v w : L} {i j : ℕ}

lemma toMem (hx : x ∈ slice g a i b) (e : i+j=7) :
    toDual x ∈ slice g.dual (toDual b) j (toDual a) := by
  rw [dual e]
  exact hx

lemma fromMem (hx : toDual x ∈ slice g.dual (toDual b) j (toDual a)) (e : i+j=7) :
    x ∈ slice g a i b := by
  rw [dual e] at hx
  exact hx

lemma noOldCut (ht : g.rk t = 3) (pt : P g t) (z : L) : ¬cut g t z := by
  intro cu
  obtain ⟨u,hu,qu⟩ := cut_iff.mp cu
  exact never ht (mem.mp hu).1 (mem.mp hu).2.1 pt qu

lemma oneQ (cz : Facet g v z) (he : e ∈ slice g v 2 z) (hx : x ∈ slice g e 4 z)
    (hy : y ∈ slice g e 4 z) (qx : Q g x) (qy : Q g y) : x = y :=
  show toDual x = toDual y from vunique (L:=Lᵒᵈ) cz (toMem he (show 2+5 = 7 by decide))
    (toMem hx (show 4+3=7 by decide)) (toMem hy (show 4+3=7 by decide))
    ((Pdual g _).mpr qx) ((Pdual g _).mpr qy)

lemma incident_new (cz : Facet g v z)
    (he : e ∈ slice g v 2 z) (hr : r ∈ slice g e 4 z) (ce : cut g e z) :
    ∃ u ∈ slice g e 3 r, cut g u z := by
  obtain ⟨q,hq,qq⟩ := cut_iff.mp ce
  have size := Exact.tri cz _ (toMem he (show 2+5=7 by decide))
  rw [dual (i:=3) (by decide)] at size
  obtain ⟨u,hu,hu'⟩ := belowPair (g:=g) (a:=e) (b:=z) (i:=3)
    (by rw [(mem.mp he).1]) size hr hq
  exact ⟨u,hu,cut_iff.mpr ⟨q,mem.mpr
    ⟨(mem.mp hq).1,(mem.mp hu').2.2,(mem.mp hq).2.2⟩,qq⟩⟩

lemma incident_old (cz : Facet g v z) (he : e ∈ slice g v 2 z)
    (hr : r ∈ slice g e 4 z) (nr : ¬Q g r) :
    ∃ u ∈ old g v r z, e ≤ u := by
  obtain ⟨re,ve,_⟩ := mem.mp he
  obtain ⟨rr,er,_⟩ := mem.mp hr
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (two er (g:=g) (i:=3) (by omega) rr)
  have ha : a ∈ slice g e 3 r := by rw [eq]; simp
  have hb : b ∈ slice g e 3 r := by rw [eq]; simp
  obtain ⟨ra,ea,ar⟩ := mem.mp ha
  obtain ⟨rb,eb,br⟩ := mem.mp hb
  by_cases ca : cut g a z
  · by_cases cb : cut g b z
    · obtain ⟨x,hx,qx⟩ := cut_iff.mp ca
      obtain ⟨y,hy,qy⟩ := cut_iff.mp cb
      obtain ⟨rx,ax,xz⟩ := mem.mp hx
      obtain ⟨ry,by',yz⟩ := mem.mp hy
      have e := oneQ cz he (mem.mpr ⟨rx,ea.trans ax,xz⟩) (mem.mpr ⟨ry,eb.trans by',yz⟩) qx qy
      subst y
      have w := joinEq (g:=g) ar br (by omega) (by omega) ne
      have m := joinEq (g:=g) ax by' (by omega) (by omega) ne
      exact (nr (w.symm.trans m ▸ qx)).elim
    exact ⟨b,mem_filter.mpr ⟨mem.mpr ⟨rb,ve.trans eb,br⟩,cb⟩,eb⟩
  exact ⟨a,mem_filter.mpr ⟨mem.mpr ⟨ra,ve.trans ea,ar⟩,ca⟩,ea⟩

/-- Count the six endpoints of the three ordinary sides. Each vertex
gets one, and an uncut vertex gets two. -/
lemma lengthUpper (cz : Facet g v z) (rv : g.rk v = 1) (rz : g.rk z = 5)
    (hr : r ∈ slice g v 4 z) (nr : ¬Q g r)
    (ht : t ∈ slice g v 3 r) (none : ∀ e ∈ slice g v 2 t, ¬cut g e z) :
    (slice g v 3 r).card ≤ 4 := by
  obtain ⟨rr,_,rz'⟩ := mem.mp hr
  obtain ⟨rt,vt,tr⟩ := mem.mp ht
  have d (s) (hs : s ∈ old g v r z) : ((slice g v 2 r).filter (· ≤ s)).card = 2 := by
    obtain ⟨rs,vs,sr⟩ := mem.mp (mem_filter.mp hs).1
    rw [downFilter sr]
    exact two vs (by rw [rv]) rs
  have localBound (e) (he : e ∈ slice g v 2 r) :
      1 + (if e ≤ t then 1 else 0) ≤ ((old g v r z).filter (e ≤ ·)).card := by
    obtain ⟨re,ve,er⟩ := mem.mp he
    split
    next et =>
      have incl : slice g e 3 r ⊆ (old g v r z).filter (e ≤ ·) := by
        intro u hu
        obtain ⟨ru,eu,ur⟩ := mem.mp hu
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem.mpr ⟨ru,ve.trans eu,ur⟩,?_⟩,eu⟩
        intro cu
        obtain ⟨q,hq,qq⟩ := cut_iff.mp cu
        exact none e (mem.mpr ⟨re,ve,et⟩) (cut_iff.mpr ⟨q,mem.mpr
          ⟨(mem.mp hq).1,eu.trans (mem.mp hq).2.1,(mem.mp hq).2.2⟩,qq⟩)
      simpa only [two er (g:=g) (i:=3) (by omega) rr] using card_le_card incl
    next =>
      obtain ⟨u,hu,eu⟩ := incident_old cz (mem.mpr ⟨re,ve,er.trans rz'⟩)
        (mem.mpr ⟨rr,er,rz'⟩) nr
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,eu⟩⟩
  have l := sum_le_sum localBound
  rw [flip (slice g v 2 r) (old g v r z) (· ≤ ·),sum_const_nat d,old_size cz rv rz hr nr,
    sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,downFilter tr,
    two vt (g:=g) (i:=2) (by omega) rt,polygon (a:=v) (i:=2) (by omega) rr] at l
  norm_num at l
  omega

/-- The new sides through the two ends are distinct because two
different edges cannot have both endpoints in common. -/
lemma lengthLower (cz : Facet g v z) (rv : g.rk v = 1) (rz : g.rk z = 5)
    (hr : r ∈ slice g v 4 z) (ht : t ∈ slice g v 3 r) (pt : P g t)
    (both : ∀ e ∈ slice g v 2 t, cut g e z) :
    5 ≤ (slice g v 3 r).card := by
  obtain ⟨rr,_,rz'⟩ := mem.mp hr
  obtain ⟨rt,vt,tr⟩ := mem.mp ht
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (two vt (g:=g) (i:=2) (by omega) rt)
  have ha : a ∈ slice g v 2 t := by rw [eq]; simp
  have hb : b ∈ slice g v 2 t := by rw [eq]; simp
  obtain ⟨ra,va,at'⟩ := mem.mp ha
  obtain ⟨rb,vb,bt⟩ := mem.mp hb
  obtain ⟨x,hx,cx⟩ := incident_new cz (mem.mpr ⟨ra,va,at'.trans (tr.trans rz')⟩)
    (mem.mpr ⟨rr,at'.trans tr,rz'⟩) (both a ha)
  obtain ⟨y,hy,cy⟩ := incident_new cz (mem.mpr ⟨rb,vb,bt.trans (tr.trans rz')⟩)
    (mem.mpr ⟨rr,bt.trans tr,rz'⟩) (both b hb)
  obtain ⟨rx,ax,xr⟩ := mem.mp hx
  obtain ⟨ry,by',yr⟩ := mem.mp hy
  have xy : x ≠ y := by
    intro u
    subst y
    have w := joinEq (g:=g) at' bt (by omega) (by omega) ne
    have m := joinEq (g:=g) ax by' (by omega) (by omega) ne
    exact noOldCut rt pt z ((w.symm.trans m).symm ▸ cx)
  have le : 1 < ((slice g v 3 r).filter (fun u => cut g u z)).card :=
    one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem.mpr ⟨rx,va.trans ax,xr⟩,cx⟩,
      y,mem_filter.mpr ⟨mem.mpr ⟨ry,vb.trans by',yr⟩,cy⟩,xy⟩
  have side := old_size cz rv rz hr (never rt rr tr pt)
  unfold old at side
  have := card_filter_add_card_filter_not (s:=slice g v 3 r) (fun u => cut g u z)
  omega

/-- At a marked edge we use the incident facets, and the vertex figures
at its two endpoints. No other vertex figure of those facets is needed. -/
def Clean (g : Grading L 7) (v t h : L) : Prop :=
  ∀ z ∈ slice g t 5 h, Facet g v z ∧ ∀ e ∈ slice g v 2 t, Exact g e h

lemma noDouble (rv : g.rk v = 1) (rh : g.rk h = 6) (ht : t ∈ slice g v 3 h)
    (pt : P g t) (c : Clean g v t h) (hz : z ∈ slice g t 5 h) :
    ¬∀ e ∈ slice g v 2 t, cut g e z := by
  intro both
  obtain ⟨rt,vt,th⟩ := mem.mp ht
  obtain ⟨rz,tz,zh⟩ := mem.mp hz
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (slice g t 4 z).card from
    (two tz (g:=g) (i:=4) (by omega) rz) ▸ (by decide : 0 < 2))
  obtain ⟨rr,tr,rz'⟩ := mem.mp hr
  obtain ⟨w,hw,ne⟩ := other (i:=5) (rz'.trans zh) (by rw [rr]) rh z
  obtain ⟨rw,rw',wh⟩ := mem.mp hw
  have hw' : w ∈ slice g t 5 h := mem.mpr ⟨rw,tr.trans rw',wh⟩
  have none (e) (he : e ∈ slice g v 2 t) : ¬cut g e w := by
    obtain ⟨re,ve,et⟩ := mem.mp he
    have ch := (c z hz).2 e he
    intro ce
    exact ne (winner ch re rh (mem.mpr ⟨rt,et,th⟩) pt hw' hz ce (both e he))
  have upper := lengthUpper (c w hw').1 rv rw (mem.mpr ⟨rr,vt.trans tr,rw'⟩)
    (never rt rr tr pt) (mem.mpr ⟨rt,vt,tr⟩) none
  have lower := lengthLower (c z hz).1 rv rz (mem.mpr ⟨rr,vt.trans tr,rz'⟩)
    (mem.mpr ⟨rt,vt,tr⟩) pt both
  omega

end SixFlags.Local
