import Six.Figures

/-! The polygonal skeleton of a rank-six grading. Each polygon is
triangulated from one of its vertices. Diagonals carry the polygon
index, so opposite vertices on a diagonal lie in a common plane. -/
noncomputable section
open scoped Classical
open Finset Kalai
open Barany (mid_iff)
namespace SixFlags.Fan

variable {L : Type} [Lattice L] [BoundedOrder L] (u : Grading L 6)

abbrev V := {x : L // u.rk x = 1}
abbrev O := {x : L // u.rk x = 2}
abbrev P := {x : L // u.rk x = 3}

theorem vertex_pos (x : V u) : ⊥ < x.val :=
  bot_lt_iff_ne_bot.mpr (fun e => by have a := x.property; rw [e,u.bot] at a; omega)

private theorem has_apex (p : P u) : ∃ x : V u, x.val ≤ p.val := by
  have n : ⊥ < p.val := bot_lt_iff_ne_bot.mpr (fun e => by
    have a := p.property; rw [e,u.bot] at a; omega)
  obtain ⟨x,_,xp,rx⟩ := u.step n
  exact ⟨⟨x,by rw [rx,u.bot]⟩,xp⟩

def apex (p : P u) : V u := (has_apex u p).choose
theorem apex_le (p : P u) : (apex u p).val ≤ p.val := (has_apex u p).choose_spec

abbrev D := Σ p : P u,
  {v : V u // v.val ≤ p.val ∧ u.rk ((apex u p).val ⊔ v.val) = 3}
abbrev T := Σ p : P u,
  {r : O u // r.val ≤ p.val ∧ ¬ (apex u p).val ≤ r.val}
abbrev E := O u ⊕ D u

private theorem has_ends (r : O u) :
    ∃ x y : V u, x ≠ y ∧ ∀ z : V u, z.val ≤ r.val ↔ z = x ∨ z = y := by
  obtain ⟨x,y,n,eq⟩ := u.diamond (show ⊥ ≤ r.val from bot_le) (by rw [u.bot,r.property])
  have rank {z : L} (hz : z ∈ Set.Ioo ⊥ r.val) : u.rk z = 1 := by
    have l := u.strict hz.1
    have h := u.strict hz.2
    rw [u.bot] at l
    rw [r.property] at h
    omega
  have rx := rank (z:=x) (by rw [eq]; simp)
  have ry := rank (z:=y) (by rw [eq]; simp)
  refine ⟨⟨x,rx⟩,⟨y,ry⟩,fun e => n (congrArg Subtype.val e),fun z => ?_⟩
  have test : z.val ≤ r.val ↔ z.val ∈ Set.Ioo ⊥ r.val := by
    refine ⟨fun h => ⟨vertex_pos u z,h.lt_of_ne ?_⟩,fun h => h.2.le⟩
    intro e
    have f := z.property
    rw [e,r.property] at f
    omega
  rw [test,eq]
  simp [Subtype.ext_iff]

def left (r : O u) : V u := (has_ends u r).choose
def right (r : O u) : V u := (has_ends u r).choose_spec.choose

theorem ends_ne (r : O u) : left u r ≠ right u r :=
  (has_ends u r).choose_spec.choose_spec.1

theorem ends (r : O u) (x : V u) :
    x.val ≤ r.val ↔ x = left u r ∨ x = right u r :=
  (has_ends u r).choose_spec.choose_spec.2 x

def a : E u → V u
  | .inl r => left u r
  | .inr d => apex u d.1

def b : E u → V u
  | .inl r => right u r
  | .inr d => d.2.val

theorem ne (r : E u) : a u r ≠ b u r := by
  cases r with
  | inl r => exact ends_ne u r
  | inr d =>
    change apex u d.1 ≠ d.2.val
    intro eq
    have w := d.2.property.2
    rw [← eq,sup_idem,(apex u d.1).property] at w
    contradiction

theorem diag_end (d : D u) :
    (a u (.inr d)).val ≤ d.1.val ∧ (b u (.inr d)).val ≤ d.1.val :=
  ⟨apex_le u d.1,d.2.property.1⟩

def i (t : T u) := apex u t.1
def j (t : T u) := left u t.2.val
def k (t : T u) := right u t.2.val

theorem below (t : T u) :
    (i u t).val ≤ t.1.val ∧ (j u t).val ≤ t.1.val ∧ (k u t).val ≤ t.1.val :=
  ⟨apex_le u t.1,((ends u t.2.val _).mpr (.inl rfl)).trans t.2.property.1,
   ((ends u t.2.val _).mpr (.inr rfl)).trans t.2.property.1⟩

theorem distinct (t : T u) : i u t ≠ j u t ∧ j u t ≠ k u t ∧ i u t ≠ k u t :=
  ⟨fun h => t.2.property.2 ((ends u t.2.val _).mpr (.inl h)),ends_ne u t.2.val,
   fun h => t.2.property.2 ((ends u t.2.val _).mpr (.inr h))⟩

theorem join_cases (p : P u) (v : V u) (vp : v.val ≤ p.val) (n : apex u p ≠ v) :
    u.rk ((apex u p).val ⊔ v.val) = 2 ∨ u.rk ((apex u p).val ⊔ v.val) = 3 := by
  have l : (apex u p).val < (apex u p).val ⊔ v.val :=
    left_lt_sup.mpr (fun h => n (Subtype.ext (u.eq_rank h
      (v.property.trans (apex u p).property.symm)).symm))
  have a := u.strict l
  have b := u.strict.monotone (sup_le (apex_le u p) vp)
  rw [(apex u p).property] at a
  rw [p.property] at b
  omega

def spoke (p : P u) (v : V u) (vp : v.val ≤ p.val) (n : apex u p ≠ v) : E u :=
  if m : u.rk ((apex u p).val ⊔ v.val) = 2 then
    .inl ⟨_,m⟩
  else
    .inr ⟨p,v,vp,(join_cases u p v vp n).resolve_left m⟩

def e (t : T u) := spoke u t.1 (j u t) (below u t).2.1 (distinct u t).1
def f (t : T u) : E u := .inl t.2.val
def h (t : T u) := spoke u t.1 (k u t) (below u t).2.2 (distinct u t).2.2

theorem spoke_ends (p : P u) (v : V u) (vp : v.val ≤ p.val) (n : apex u p ≠ v) :
    (a u (spoke u p v vp n) = apex u p ∧ b u (spoke u p v vp n) = v) ∨
    (a u (spoke u p v vp n) = v ∧ b u (spoke u p v vp n) = apex u p) := by
  unfold spoke
  split
  next m =>
    let r : O u := ⟨_,m⟩
    have x := (ends u r (apex u p)).mp le_sup_left
    have y := (ends u r v).mp le_sup_right
    rcases x with x|x <;> rcases y with y|y
    · exact (n (x.trans y.symm)).elim
    · exact .inl ⟨x.symm,y.symm⟩
    · exact .inr ⟨y.symm,x.symm⟩
    exact (n (x.trans y.symm)).elim
  exact .inl ⟨rfl,rfl⟩

theorem corners (t : T u) :
    ((a u (e u t) = i u t ∧ b u (e u t) = j u t) ∨
     (a u (e u t) = j u t ∧ b u (e u t) = i u t)) ∧
    ((a u (f u t) = j u t ∧ b u (f u t) = k u t) ∨
     (a u (f u t) = k u t ∧ b u (f u t) = j u t)) ∧
    ((a u (h u t) = k u t ∧ b u (h u t) = i u t) ∨
     (a u (h u t) = i u t ∧ b u (h u t) = k u t)) :=
  ⟨spoke_ends u _ _ _ _,.inl ⟨rfl,rfl⟩,Or.symm (spoke_ends u _ _ _ _)⟩

theorem spoke_private (p : P u) (v : V u) (vp : v.val ≤ p.val) (n : apex u p ≠ v)
    (d : D u) (eq : spoke u p v vp n = .inr d) : p = d.1 := by
  unfold spoke at eq
  split at eq
  · contradiction
  exact congrArg Sigma.fst (Sum.inr.inj eq)

theorem diag_opp (d : D u) (v : V u)
    (hv : ∃ t, (e u t = .inr d ∧ k u t = v) ∨ (f u t = .inr d ∧ i u t = v) ∨
      (h u t = .inr d ∧ j u t = v)) : v.val ≤ d.1.val := by
  obtain ⟨t,⟨m,rfl⟩|⟨m,rfl⟩|⟨m,rfl⟩⟩ := hv
  · rw [← spoke_private u t.1 _ _ _ d m]
    exact (below u t).2.2
  · cases m
  rw [← spoke_private u t.1 _ _ _ d m]
  exact (below u t).2.1

def width : E u → ℕ
  | .inl _ => 4
  | .inr _ => 1

variable [Fintype L]

theorem columns : (∑ r : E u, width u r) = 4 * countRank u 2 + Fintype.card (D u) := by
  rw [Fintype.sum_sum_type]
  simp only [width,sum_const,card_univ,smul_eq_mul,mul_one,Nat.mul_comm _ 4]
  unfold O
  rw [Fintype.card_subtype]
  rfl

def verts (p : P u) := univ.filter (fun x : V u => x.val ≤ p.val)
def sides (p : P u) := univ.filter (fun r : O u => r.val ≤ p.val)

theorem degree_two (p : P u) (x : V u) (xp : x.val ≤ p.val) :
    ((sides u p).filter (fun r => x.val ≤ r.val)).card = 2 := by
  refine Eq.trans ?_ (Barany.mid_count (g:=u) xp (by rw [x.property,p.property]))
  apply card_bij (fun r _ => r.val)
  · intro r hr
    obtain ⟨m,xr⟩ := mem_filter.mp hr
    have rp : r.val ≤ p.val := (mem_filter.mp m).2
    exact mid_iff.mpr ⟨xr.lt_of_ne (fun e => by
      have z := x.property; rw [e,r.property] at z; omega),rp.lt_of_ne (fun e => by
      have z := r.property; rw [e,p.property] at z; omega)⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  intro z hz
  obtain ⟨xz,zp⟩ := mid_iff.mp hz
  have l := u.strict xz
  have m := u.strict zp
  rw [x.property] at l
  rw [p.property] at m
  exact ⟨⟨z,by omega⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,zp.le⟩,xz.le⟩,rfl⟩

theorem two_ends (p : P u) (r : O u) (rp : r.val ≤ p.val) :
    ((verts u p).filter (fun x => x.val ≤ r.val)).card = 2 := by
  apply card_eq_two.mpr
  refine ⟨left u r,right u r,ends_ne u r,?_⟩
  ext x
  simp only [mem_filter,verts,mem_univ,true_and,mem_insert,mem_singleton]
  exact ⟨fun h => (ends u r x).mp h.2,
    fun h => ⟨((ends u r x).mpr h).trans rp,(ends u r x).mpr h⟩⟩

theorem polygon_size (p : P u) : (verts u p).card = (sides u p).card := by
  have s : (verts u p).card * 2 = (sides u p).card * 2 := by
    rw [← sum_const_nat (s:=verts u p) (fun x hx => degree_two u p x (mem_filter.mp hx).2),
      ← sum_const_nat (s:=sides u p) (fun r hr => two_ends u p r (mem_filter.mp hr).2)]
    simp only [card_filter]
    rw [sum_comm]
  omega

def neighbors (p : P u) :=
  ((verts u p).erase (apex u p)).filter (fun v => u.rk ((apex u p).val ⊔ v.val) = 2)

/-- The two neighbors of the apex are in bijection with the two sides
at that vertex. -/
theorem two_neighbors (p : P u) : (neighbors u p).card = 2 := by
  have xp := apex_le u p
  let x := apex u p
  have test (v : V u) {r : L} (vr : v.val ≤ r) (rr : u.rk r = 2) : v.val < r :=
    vr.lt_of_ne (fun h => by have w := v.property; rw [h,rr] at w; omega)
  rw [← degree_two u p x xp]
  apply card_bij (fun v hv => (⟨x.val ⊔ v.val,(mem_filter.mp hv).2⟩ : O u))
  · intro v hv
    have vp := (mem_filter.mp (mem_erase.mp (mem_filter.mp hv).1).2).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sup_le xp vp⟩,le_sup_left⟩
  · intro v hv w hw eq
    let r := x.val ⊔ v.val
    have rr : u.rk r = 2 := (mem_filter.mp hv).2
    have eq' : r = x.val ⊔ w.val := congrArg Subtype.val eq
    obtain ⟨_,_,uniq⟩ := u.other (vertex_pos u x) (test x (r:=r) le_sup_left rr)
      (by rw [rr,u.bot])
    have nv : v.val ≠ x.val :=
      fun h => (mem_erase.mp (mem_filter.mp hv).1).1 (Subtype.ext h)
    have nw : w.val ≠ x.val :=
      fun h => (mem_erase.mp (mem_filter.mp hw).1).1 (Subtype.ext h)
    have e := uniq v.val ⟨vertex_pos u v,test v le_sup_right rr,nv⟩
    have f := uniq w.val ⟨vertex_pos u w,test w (by rw [eq']; exact le_sup_right) rr,nw⟩
    exact Subtype.ext (e.trans f.symm)
  intro r hr
  obtain ⟨m,xr⟩ := mem_filter.mp hr
  have rp : r.val ≤ p.val := (mem_filter.mp m).2
  obtain ⟨v,⟨bv,vr,n⟩,_⟩ := u.other (vertex_pos u x) (test x xr r.property)
    (by rw [u.bot,r.property])
  have rv : u.rk v = 1 := by
    have l := u.strict bv
    have m := u.strict vr
    rw [u.bot] at l
    rw [r.property] at m
    omega
  have j : x.val ⊔ v = r.val :=
    u.join_other xr vr.le (by rw [r.property,x.property]) (rv.trans x.property.symm) n
  have nj : (⟨v,rv⟩ : V u) ∈ neighbors u p := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => n (congrArg Subtype.val e),
      mem_filter.mpr ⟨mem_univ _,vr.le.trans rp⟩⟩,?_⟩
    exact (congrArg u.rk j).trans r.property
  exact ⟨_,nj,Subtype.ext j⟩

theorem polygon_triangles (p : P u) :
    Fintype.card {r : O u // r.val ≤ p.val ∧ ¬ (apex u p).val ≤ r.val} =
      1 + Fintype.card {v : V u // v.val ≤ p.val ∧ u.rk ((apex u p).val ⊔ v.val) = 3} := by
  have x := apex_le u p
  have apex_in : apex u p ∈ verts u p := mem_filter.mpr ⟨mem_univ _,x⟩
  have n := card_filter_add_card_filter_not (s:=(verts u p).erase (apex u p))
    (fun v => u.rk ((apex u p).val ⊔ v.val) = 2)
  have w := two_neighbors u p
  unfold neighbors at w
  rw [w,card_erase_of_mem apex_in] at n
  have d : (((verts u p).erase (apex u p)).filter
      (fun v => ¬ u.rk ((apex u p).val ⊔ v.val) = 2)) =
      univ.filter (fun v : V u => v.val ≤ p.val ∧ u.rk ((apex u p).val ⊔ v.val) = 3) := by
    ext v
    simp only [verts,mem_filter,mem_erase,mem_univ,true_and]
    constructor
    · rintro ⟨⟨ne,vp⟩,ng⟩
      exact ⟨vp,(join_cases u p v vp ne.symm).resolve_left ng⟩
    rintro ⟨vp,rv⟩
    refine ⟨⟨?_,vp⟩,by omega⟩
    rintro rfl
    rw [sup_idem,(apex u p).property] at rv
    contradiction
  rw [d,polygon_size] at n
  have m := card_filter_add_card_filter_not (s:=sides u p)
    (fun r => (apex u p).val ≤ r.val)
  rw [degree_two u p _ x] at m
  unfold sides at m n
  rw [filter_filter] at m
  rw [Fintype.card_subtype,Fintype.card_subtype]
  omega

theorem triangles : Fintype.card (T u) = countRank u 3 + Fintype.card (D u) := by
  unfold T D
  rw [Fintype.card_sigma,Fintype.card_sigma]
  simp_rw [polygon_triangles u]
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  have c : Fintype.card (P u) = countRank u 3 := Fintype.card_subtype _
  rw [c]

end SixFlags.Fan
