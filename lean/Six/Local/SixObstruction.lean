import Six.Local.SixPolygon
/-! A marked-edge obstruction in the face lattice, without a
classification theorem for three-polytopes or a cyclic order on a polygon. -/
noncomputable section
open scoped Classical
open Finset Kalai OrderDual
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {a b c e h t r z x y v w : L} {i j : ℕ}

lemma starSize (rt : g.rk t = 3) (rh : g.rk h = 6) (th : t ≤ h) (pt : P g t) :
    (slice g t 5 h).card = 3 :=
  (polygon (i:=4) (by rw [rt]) rh).symm.trans (simple rt rh th pt)

lemma contains_mark (cz : Facet g v z) (rv : g.rk v = 1) (rz : g.rk z = 5) :
    ((slice g v 3 z).filter (P g)).card = 2 := by
  have d := (exactCounts cz (dr rz (show 5+2=7 by decide))
    (dr rv (show 1+6=7 by decide))).2.2.1
  have eq : (slice g.dual (toDual z) 4 (toDual v)).filter (Q g.dual) =
      ((slice g v 3 z).filter (P g) : Finset L) := by
    ext x
    rw [mem_filter,dual (i:=3) (by decide)]
    change (ofDual x ∈ slice g v 3 z ∧ Q g.dual (toDual (ofDual x))) ↔
      ofDual x ∈ ((slice g v 3 z).filter (P g))
    rw [mem_filter,Qdual]
  rw [eq] at d
  exact d

lemma corner (cz : Facet g v z) (hr : r ∈ slice g v 4 z) (mr : Q g r) :
    ∃ e ∈ slice g v 2 r, ∃ t ∈ slice g e 3 z, P g t := by
  obtain ⟨e,he,he'⟩ := Exact.opposite cz _ (toMem hr (show 4+3=7 by decide))
    ((Pdual g _).mpr mr)
  obtain ⟨t,ht,mt⟩ := cut_iff.mp he'
  exact ⟨ofDual e,fromMem he (by decide),ofDual t,fromMem ht (by decide),(Qdual g _).mp mt⟩

lemma marked_neighbor (cz : Facet g v z) (hr : r ∈ slice g v 4 z) (nr : ¬Q g r) :
    ∃ t ∈ slice g v 3 r, P g t := by
  obtain ⟨t,ht⟩ := card_pos.mp
    (show 0 < ((slice g.dual (toDual r) 4 (toDual v)).filter (Q g.dual)).card by
      rw [Exact.perfect cz _ (toMem hr (show 4+3=7 by decide)) (mt (Pdual g _).mp nr)]
      decide)
  obtain ⟨ht,mt⟩ := mem_filter.mp ht
  exact ⟨ofDual t,fromMem ht (by decide),(Qdual g _).mp mt⟩

lemma unchosenFacet (rv : g.rk v = 1) (rh : g.rk h = 6) (ht : t ∈ slice g v 3 h)
    (pt : P g t) (c : Clean g v t h) :
    ∃ z ∈ slice g t 5 h, ∀ e ∈ slice g v 2 t, ¬cut g e z := by
  obtain ⟨rt,vt,th⟩ := mem.mp ht
  have sz := starSize rt rh th pt
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (two vt (g:=g) (i:=2) (by omega) rt)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (slice g t 5 h).card by rw [sz]; decide)
  have ch (e) (he : e ∈ slice g v 2 t) := (c _ hw).2 e
    (mem.mpr ⟨(mem.mp he).1,(mem.mp he).2.1,(mem.mp he).2.2.trans (mem.mp hw).2.1⟩)
  have ha : a ∈ slice g v 2 t := by rw [eq]; simp
  have hb : b ∈ slice g v 2 t := by rw [eq]; simp
  have ta : t ∈ slice g a 3 h := mem.mpr ⟨rt,(mem.mp ha).2.2,th⟩
  have tb : t ∈ slice g b 3 h := mem.mpr ⟨rt,(mem.mp hb).2.2,th⟩
  obtain ⟨x,hx,cx⟩ := (ch a ha).opposite _ ta pt
  obtain ⟨y,hy,cy⟩ := (ch b hb).opposite _ tb pt
  have le : ({x,y} : Finset L).card < (slice g t 5 h).card :=
    lt_of_le_of_lt card_le_two (by omega)
  obtain ⟨z,hz,n⟩ := exists_mem_notMem_of_card_lt_card le
  refine ⟨z,hz,?_⟩
  intro e he ce
  rw [eq,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl
  · exact n (mem_insert.mpr (Or.inl (winner (ch _ ha) (mem.mp ha).1 rh ta pt hz hx ce cx)))
  · exact n (mem_insert.mpr (Or.inr (mem_singleton.mpr
      (winner (ch _ hb) (mem.mp hb).1 rh tb pt hz hy ce cy))))

/-- Each ordinary polygon at a clean marked edge has at least four sides. -/
lemma longAt (rv : g.rk v = 1) (rh : g.rk h = 6) (ht : t ∈ slice g v 3 h)
    (pt : P g t) (c : Clean g v t h) (hr : r ∈ slice g t 4 h) :
    4 ≤ (slice g v 3 r).card := by
  obtain ⟨rt,vt,th⟩ := mem.mp ht
  obtain ⟨rr,tr,rh'⟩ := mem.mp hr
  have sz := starSize rt rh th pt
  have sub : slice g r 5 h ⊆ slice g t 5 h := by
    rw [← upFilter tr]; exact filter_subset _ _
  have sm := two (g:=g) (i:=5) rh' (by omega) rh
  obtain ⟨w,hw,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show (slice g r 5 h).card < (slice g t 5 h).card by omega)
  obtain ⟨e,he,ec⟩ := not_forall.mp (noDouble rv rh ht pt c hw) |>.imp fun e h =>
    show e ∈ slice g v 2 t ∧ ¬cut g e w by simpa [and_assoc] using h
  obtain ⟨re,ve,et⟩ := mem.mp he
  have ch := (c w hw).2 e (mem.mpr ⟨re,ve,et.trans (mem.mp hw).2.1⟩)
  obtain ⟨z,hz,cz⟩ := ch.opposite t (mem.mpr ⟨rt,et,th⟩) pt
  have zw : z ≠ w := fun eq => ec (eq ▸ cz)
  have seteq : insert w (slice g r 5 h) = slice g t 5 h :=
    eq_of_subset_of_card_le (insert_subset hw sub) (by rw [card_insert_of_notMem wn,sm,sz])
  have rz : r ≤ z := by
    have z' := hz
    rw [← seteq,mem_insert] at z'
    exact (mem.mp (z'.resolve_left zw)).2.1
  obtain ⟨rz',tz,_⟩ := mem.mp hz
  have f := (c z hz).1
  have sides := old_size f rv rz' (mem.mpr ⟨rr,vt.trans tr,rz⟩) (never rt rr tr pt)
  obtain ⟨u,hu,cu⟩ := incident_new f (mem.mpr ⟨re,ve,et.trans tz⟩)
    (mem.mpr ⟨rr,et.trans tr,rz⟩) cz
  have pos : 0 < ((slice g v 3 r).filter (fun u => cut g u z)).card :=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨mem.mpr ⟨(mem.mp hu).1,ve.trans (mem.mp hu).2.1,
      (mem.mp hu).2.2⟩,cu⟩⟩
  unfold old at sides
  have := card_filter_add_card_filter_not (s:=slice g v 3 r) (fun u => cut g u z)
  omega

/-- Four ordinary vertices of degree at least four force at least two
marked vertices. This is the only corner-count estimate needed. -/
lemma many (ch : Exact g e h) (re : g.rk e = 2) (rh : g.rk h = 6)
    (long : ∀ t ∈ slice g e 3 h, ¬P g t → 4 ≤ (slice g t 4 h).card) :
    2 ≤ ((slice g e 3 h).filter (P g)).card := by
  have total := countPairs g e h 3 4
  have d (r) (hr : r ∈ slice g e 4 h) : (slice g e 3 r).card = 2 :=
    two (mem.mp hr).2.1 (by rw [re]) (mem.mp hr).1
  rw [sum_const_nat d,← sum_filter_add_sum_filter_not _ (P g)] at total
  have p (t) (ht : t ∈ (slice g e 3 h).filter (P g)) : (slice g t 4 h).card = 3 :=
    simple (mem.mp (mem_filter.mp ht).1).1 rh (mem.mp (mem_filter.mp ht).1).2.2
      (mem_filter.mp ht).2
  rw [sum_const_nat p] at total
  have bound := sum_le_sum (s:=ord g e h) (fun t ht =>
    long t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  rw [sum_const,smul_eq_mul,(exactCounts ch re rh).1] at bound
  have cnt := card_filter_add_card_filter_not (s:=slice g e 4 h) (fun r => touch g e 3 r (P g))
  rw [markedSides ch rh] at cnt
  have n := (exactCounts ch re rh).2.1
  unfold plain at n
  unfold ord at bound
  omega

lemma manyDual (rv : g.rk v = 1) (rh : g.rk h = 6) (hz : z ∈ slice g v 5 h)
    (cz : Facet g v z) (c : ∀ t ∈ slice g v 3 z, P g t → Clean g v t h) :
    2 ≤ ((slice g v 4 z).filter (Q g)).card := by
  obtain ⟨rz,_,zh⟩ := mem.mp hz
  have u := many cz (dr rz (show 5+2=7 by decide)) (dr rv (show 1+6=7 by decide))
  have eq : (slice g.dual (toDual z) 3 (toDual v)).filter (P g.dual) =
      ((slice g v 4 z).filter (Q g) : Finset L) := by
    ext x
    rw [mem_filter,dual (i:=4) (by decide)]
    change (ofDual x ∈ slice g v 4 z ∧ P g.dual (toDual (ofDual x))) ↔
      ofDual x ∈ ((slice g v 4 z).filter (Q g))
    rw [mem_filter,Pdual]
  rw [eq] at u
  apply u
  intro x hx nx
  have hr := fromMem (x:=ofDual x) hx (show 4+3=7 by decide)
  have nr := mt (Pdual g (ofDual x)).mpr nx
  obtain ⟨t,ht,pt⟩ := marked_neighbor cz hr nr
  obtain ⟨rt,vt,tr⟩ := mem.mp ht
  obtain ⟨rr,_,rz'⟩ := mem.mp hr
  have tz := tr.trans rz'
  have l := longAt (t:=t) rv rh (mem.mpr ⟨rt,vt,tz.trans zh⟩) pt
    (c t (mem.mpr ⟨rt,vt,tz⟩) pt) (mem.mpr ⟨rr,tr,rz'.trans zh⟩)
  change 4 ≤ (slice g.dual (toDual (ofDual x)) 4 (toDual v)).card
  rw [dual (i:=3) (by decide)]
  exact l

lemma corner_forced (cz : Facet g v z)
    (hr : r ∈ slice g v 4 z) (mr : Q g r)
    (pair : (slice g v 3 z).filter (P g) = {a,b})
    (none : ∀ e ∈ slice g v 2 a, ¬cut g e z) :
    ∃ e ∈ slice g v 2 b, e ≤ r ∧ cut g e z := by
  obtain ⟨e,he,t,ht,pt⟩ := corner cz hr mr
  obtain ⟨re,ve,er⟩ := mem.mp he
  obtain ⟨rt,et,tz⟩ := mem.mp ht
  have ce : cut g e z := cut_iff.mpr
    ⟨r,mem.mpr ⟨(mem.mp hr).1,er,(mem.mp hr).2.2⟩,mr⟩
  have m : t ∈ (slice g v 3 z).filter (P g) :=
    mem_filter.mpr ⟨mem.mpr ⟨rt,ve.trans et,tz⟩,pt⟩
  rw [pair,mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · exact (none e (mem.mpr ⟨re,ve,et⟩) ce).elim
  exact ⟨e,mem.mpr ⟨re,ve,et⟩,er,ce⟩

/-- In a facet where both marked-edge neighborhoods are clean, every
marked edge has an endpoint on a cut. -/
lemma every_mark (rv : g.rk v = 1) (rh : g.rk h = 6) (hz : z ∈ slice g v 5 h)
    (cz : Facet g v z) (c : ∀ t ∈ slice g v 3 z, P g t → Clean g v t h)
    (ht : t ∈ slice g v 3 z) (pt : P g t) (none : ∀ e ∈ slice g v 2 t, ¬cut g e z) :
    False := by
  obtain ⟨rz,_,zh⟩ := mem.mp hz
  have n := contains_mark cz rv rz
  obtain ⟨b,hb,ne⟩ := otherOfTwo n t
  have pair := eqTwo n (mem_filter.mpr ⟨ht,pt⟩) hb ne.symm
  obtain ⟨hb,pb⟩ := mem_filter.mp hb
  obtain ⟨rb,vb,bz⟩ := mem.mp hb
  obtain ⟨r,mr,s,ms,rs⟩ := one_lt_card.mp (manyDual rv rh hz cz c)
  obtain ⟨hr,qr⟩ := mem_filter.mp mr
  obtain ⟨hs,qs⟩ := mem_filter.mp ms
  obtain ⟨e,he,er,ce⟩ := corner_forced cz hr qr pair none
  obtain ⟨f,hf,fs,cf⟩ := corner_forced cz hs qs pair none
  have ef : e ≠ f := by
    intro eq
    subst f
    exact rs (oneQ cz
      (mem.mpr ⟨(mem.mp he).1,(mem.mp he).2.1,(mem.mp he).2.2.trans bz⟩)
      (mem.mpr ⟨(mem.mp hr).1,er,(mem.mp hr).2.2⟩)
      (mem.mpr ⟨(mem.mp hs).1,fs,(mem.mp hs).2.2⟩) qr qs)
  have ends := eqTwo (two vb (g:=g) (i:=2) (by omega) rb) he hf ef
  apply noDouble rv rh (mem.mpr ⟨rb,vb,bz.trans zh⟩) pb (c b hb pb)
    (mem.mpr ⟨rz,bz,zh⟩)
  intro x hx
  rw [ends,mem_insert,mem_singleton] at hx
  exact hx.elim (fun e => e.symm ▸ ce) (fun e => e.symm ▸ cf)

/-- The obstruction uses only the marked edges of the facets through t. -/
theorem obstruction (rv : g.rk v = 1) (rh : g.rk h = 6) (ht : t ∈ slice g v 3 h)
    (pt : P g t) (c : Clean g v t h)
    (c' : ∀ z ∈ slice g t 5 h, ∀ b ∈ slice g v 3 z, P g b → Clean g v b h) : False := by
  obtain ⟨z,hz,none⟩ := unchosenFacet rv rh ht pt c
  obtain ⟨rz,tz,zh⟩ := mem.mp hz
  obtain ⟨rt,vt,_⟩ := mem.mp ht
  exact every_mark rv rh (mem.mpr ⟨rz,vt.trans tz,zh⟩) (c z hz).1 (c' z hz)
    (mem.mpr ⟨rt,vt,tz⟩) pt none

end SixFlags.Local
