import Six.Polygon

/-! # Triangulating polygons from interior points

For each polygon use its normalized realization vector as a center. The sides
and the spokes of these stars give separate parameter spaces. Each spoke has
one parameter, but there is one independent kernel vector per polygon. -/

noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Spokes
open Sweep Cubic
open Fan (V O P left right ends ends_ne)

variable {L : Type} [Lattice L] [BoundedOrder L]
  {E : Type} [AddCommGroup E] [Module ℝ E]
  (g : Grading L 6)

abbrev W := V g ⊕ P g
abbrev Radial := Σ p : P g, {v : V g // v.val ≤ p.val}
abbrev Triangle := Σ p : P g, {e : O g // e.val ≤ p.val}

variable {g}

def src (t : Triangle g) : Radial g :=
  ⟨t.1,left g t.2.val,((Fan.ends g _ _).mpr (.inl rfl)).trans t.2.property⟩

def dst (t : Triangle g) : Radial g :=
  ⟨t.1,right g t.2.val,((Fan.ends g _ _).mpr (.inr rfl)).trans t.2.property⟩

def face : W g → L
  | .inl v => v.val
  | .inr p => p.val

variable (r : g.Realization E)

def coord (w : W g) := point r (face w)

theorem height (w : W g) : r.form ⊥ (coord r w) = 1 := by
  have h : ¬ face w ≤ ⊥ := by
    intro l
    have z := congrArg g.rk (bot_unique l)
    cases w with
    | inl v => rw [face,v.property,g.bot] at z; contradiction
    | inr p => rw [face,p.property,g.bot] at z; contradiction
  rw [coord,point,map_smul,smul_eq_mul,inv_mul_cancel₀ (pos r h).ne']

theorem center_ne (p : P g) {e : L} (he : g.rk e < 3) :
    r.form e (point r p.val) ≠ 0 := by
  have h : ¬ p.val ≤ e := fun l => he.not_ge (p.property ▸ g.strict.monotone l)
  have n : ¬ p.val ≤ ⊥ := fun l => h (l.trans bot_le)
  rw [point,map_smul,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (pos r n).ne') (pos r h).ne'

abbrev outer (e : O g) :=
  evalEnds r (show (left g e).val ≤ ⊤ from le_top)
             (show (right g e).val ≤ ⊤ from le_top)

abbrev inner (s : Radial g) :=
  evalEnds r s.2.property (show s.1.val ≤ s.1.val from le_rfl)

theorem inner_onto (s : Radial g) : Function.Surjective (inner r s) := by
  rintro ⟨a,b⟩
  let v := s.2.val
  let p := s.1
  let f := a • r.form ⊥ + ((b-a) / r.form v.val (point r p.val)) • r.form v.val
  refine ⟨f.domRestrict (plane r p.val),?_⟩
  change (f (point r v.val),f (point r p.val)) = (a,b)
  have ph : r.form ⊥ (point r p.val) = 1 := height r (.inr p)
  have z := center_ne r p (show g.rk v.val < 3 by rw [v.property]; decide)
  simp only [f,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    point_height r v.property,ph,(point_zero r v.property).mpr le_rfl,
    mul_one,mul_zero,add_zero,div_mul_cancel₀ _ z,add_sub_cancel]

abbrev OuterParams := ∀ e : O g, ↥(LinearMap.ker (outer r e))
abbrev InnerParams := ∀ s : Radial g, ↥(LinearMap.ker (inner r s))

def readout : OuterParams r × InnerParams r →ₗ[ℝ] (Triangle g → ℝ) where
  toFun w t :=
    (w.1 t.2.val).val (place r (show t.1.val ≤ ⊤ from le_top)) +
    (w.2 (src t)).val (place r (dst t).2.property) +
    (w.2 (dst t)).val (place r (src t).2.property)
  map_add' u v := by ext; simp; ring
  map_smul' c u := by ext; simp; ring

section Count
variable [FiniteDimensional ℝ E]

theorem inner_width (s : Radial g) : finrank ℝ (LinearMap.ker (inner r s)) = 1 := by
  have h := (inner r s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (inner_onto r s),finrank_top,finrank_prod,finrank_self,
    Subspace.dual_finrank_eq,plane_rank,s.1.property] at h
  omega

theorem outer_width (e : O g) : finrank ℝ (LinearMap.ker (outer r e)) = 4 := by
  rw [outer,channels r _ _ (left g e).property (right g e).property
    (fun h => ends_ne g e (Subtype.ext h)),g.top]

variable [Fintype L]

theorem inner_rank : finrank ℝ (InnerParams r) = Fintype.card (Radial g) := by
  have : ∀ i : Radial g, Module.Free ℝ ↥(inner r i).ker :=
    fun i => Module.Free.of_divisionRing ℝ ↥(inner r i).ker
  unfold InnerParams
  rw [finrank_pi_fintype]
  simp [inner_width]

theorem outer_rank : finrank ℝ (OuterParams r) = 4 * countRank g 2 := by
  have : ∀ i : O g, Module.Free ℝ ↥(outer r i).ker :=
    fun i => Module.Free.of_divisionRing ℝ ↥(outer r i).ker
  unfold OuterParams
  rw [finrank_pi_fintype]
  simp only [outer_width,sum_const,card_univ,smul_eq_mul]
  rw [mul_comm]
  exact congrArg (4 * ·) (Fintype.card_subtype _)

theorem same_size (g : Grading L 6) :
    Fintype.card (Triangle g) = Fintype.card (Radial g) := by
  unfold Triangle Radial
  rw [Fintype.card_sigma,Fintype.card_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact (Fan.polygon_size g p).symm
end Count

/-! The kernel vectors. Choose two forms vanishing at the center whose
restrictions to some side are independent. Their alternating product changes
sign when the vertices of any side are exchanged. -/

theorem forms (p : P g) :
    ∃ f h : Dual ℝ E, f (point r p.val) = 0 ∧ h (point r p.val) = 0 ∧
      ∃ x y : V g, x.val ≤ p.val ∧ y.val ≤ p.val ∧
        f (point r x.val) * h (point r y.val) - h (point r x.val) * f (point r y.val) ≠ 0 := by
  let x := Fan.apex g p
  have xp : x.val ≤ p.val := Fan.apex_le g p
  obtain ⟨e,xe,ep,er⟩ := g.step (xp.lt_of_ne (fun eq => by
    have k := x.property
    rw [eq,p.property] at k
    contradiction))
  rw [x.property] at er
  let o : O g := ⟨e,er⟩
  let a := left g o
  let b := right g o
  have ea : a.val ≤ e := (Fan.ends g o a).mpr (.inl rfl)
  have eb : b.val ≤ e := (Fan.ends g o b).mpr (.inr rfl)
  have ba : r.form a.val (point r b.val) ≠ 0 := fun u =>
    ends_ne g o (Subtype.ext (g.eq_rank ((point_zero r b.property).mp u)
      (b.property.trans a.property.symm)).symm)
  let q := r.form e (point r p.val)
  have qn : q ≠ 0 := center_ne r p (by rw [er]; decide)
  let f := q • r.form ⊥ - r.form e
  let h := q • r.form a.val - r.form a.val (point r p.val) • r.form e
  refine ⟨f,h,?_,?_,a,b,ea.trans ep,eb.trans ep,?_⟩
  · have ph : r.form ⊥ (point r p.val) = 1 := height r (.inr p)
    simp [f,q,ph]
  · simp only [h,q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  · simp only [f,h,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      point_height r a.property,(point_zero r a.property).mpr ea,
      (point_zero r a.property).mpr le_rfl,(point_zero r b.property).mpr eb,
      mul_zero,sub_zero,mul_one,zero_mul]
    exact mul_ne_zero qn (mul_ne_zero qn ba)

def alt (f h : Dual ℝ E) (v : V g) : Dual ℝ E :=
  f (point r v.val) • h - h (point r v.val) • f

theorem alt_skew (f h : Dual ℝ E) (v w : V g) :
    alt r f h v (point r w.val) + alt r f h w (point r v.val) = 0 := by
  simp only [alt,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

/-- One nontrivial, independently scalable dependency per center. -/
theorem dependence :
    ∃ q : InnerParams r,
      (∀ t : Triangle g, (q (src t)).val (place r (dst t).2.property) +
         (q (dst t)).val (place r (src t).2.property) = 0) ∧
      ∀ p : P g, ∃ x : {v : V g // v.val ≤ p.val}, q ⟨p,x⟩ ≠ 0 := by
  choose f h hf hh ok using forms r
  let l (s : Radial g) := alt r (f s.1) (h s.1) s.2.val
  have k (s : Radial g) :
      (l s).domRestrict (plane r s.1.val) ∈ LinearMap.ker (inner r s) := by
    apply LinearMap.mem_ker.mpr
    change (l s (point r s.2.val.val), l s (point r s.1.val)) = (0,0)
    apply Prod.ext
    · simp only [l,alt,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    · simp [l,alt,hf,hh]
  refine ⟨fun s => ⟨_,k s⟩,fun t => alt_skew r (f t.1) (h t.1) (src t).2.val
    (dst t).2.val,fun p => ?_⟩
  obtain ⟨x,y,xp,yp,m⟩ := ok p
  refine ⟨⟨x,xp⟩,fun e => m ?_⟩
  have z := congrArg (fun d : ↥(inner r ⟨p,x,xp⟩).ker => d.val (place r yp)) e
  exact z

def scale (q : InnerParams r) : (P g → ℝ) →ₗ[ℝ] OuterParams r × InnerParams r where
  toFun c := (0,fun s => c s.1 • q s)
  map_add' c d := by ext <;> simp [add_smul]
  map_smul' a c := by ext <;> simp [mul_smul]

theorem nullity [Fintype L] [FiniteDimensional ℝ E] :
    countRank g 3 ≤ finrank ℝ (readout r).ker := by
  obtain ⟨q,zero,nz⟩ := dependence r
  have h (c : P g → ℝ) : scale r q c ∈ (readout r).ker := by
    apply LinearMap.mem_ker.mpr
    ext t
    change (0 : Dual ℝ (plane r ⊤)) (place r (show t.1.val ≤ ⊤ from le_top)) +
      (c t.1 • (q (src t)).val) (place r (dst t).2.property) +
      (c t.1 • (q (dst t)).val) (place r (src t).2.property) = 0
    rw [LinearMap.zero_apply,zero_add,LinearMap.smul_apply,LinearMap.smul_apply,
      ← smul_add,zero,smul_zero]
  let A := (scale r q).codRestrict (readout r).ker h
  have inj : Function.Injective A := by
    intro c d eq
    funext p
    obtain ⟨x,n⟩ := nz p
    have t : c p • q ⟨p,x⟩ = d p • q ⟨p,x⟩ :=
      congrArg (fun v : ↥(readout r).ker => v.val.2 ⟨p,x⟩) eq
    exact smul_left_injective ℝ (M := ↥(inner r ⟨p,x⟩).ker) (m := q ⟨p,x⟩) n t
  have : Module.Finite ℝ ↥(readout r).ker :=
    FiniteDimensional.finiteDimensional_submodule (K:=ℝ) (V:=OuterParams r × InnerParams r) (readout r).ker
  have h' := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,show Fintype.card (P g) = countRank g 3 from Fintype.card_subtype _] at h'
  exact h'

theorem bound_of_onto [Fintype L] [FiniteDimensional ℝ E]
    (onto : Function.Surjective (readout r)) : countRank g 3 ≤ 4 * countRank g 2 := by
  have : Module.Free ℝ (OuterParams r) := Module.Free.of_divisionRing ℝ (OuterParams r)
  have : Module.Free ℝ (InnerParams r) := Module.Free.of_divisionRing ℝ (InnerParams r)
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=ℝ)
    (V:=OuterParams r × InnerParams r) (V₂:=Triangle g → ℝ) (readout r)
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi,finrank_prod,
    inner_rank,outer_rank,same_size] at eq
  have h := nullity r
  omega

def i (t : Triangle g) : W g := .inl (left g t.2.val)
def j (t : Triangle g) : W g := .inl (right g t.2.val)
def k (t : Triangle g) : W g := .inr t.1

def corners (t : Triangle g) : Finset (W g) := {i t,j t,k t}

def allowed (a b c : W g) : Prop :=
  ∃ t : Triangle g, a ∈ corners t ∧ b ∈ corners t ∧ c ∈ corners t

def pair (A : W g → W g → Dual ℝ E) (a b : W g) := A a b + A b a

def cubic (A : W g → W g → Dual ℝ E) (a b c : W g) : ℝ :=
  pair A a b (coord r c) + pair A b c (coord r a) + pair A c a (coord r b)

/-- All three orderings of a repeated pair and all six orderings of a
distinct triple are included. No equation is imposed off the skeleton. -/
def AllTriples : Prop :=
  ∀ w : Triangle g → ℝ, ∃ A : W g → W g → Dual ℝ E,
    (∀ a b c, allowed a b c → (a = b ∨ a = c ∨ b = c) → cubic r A a b c = 0) ∧
    ∀ t, cubic r A (i t) (j t) (k t) = w t

def edgeEq (u : W g → Dual ℝ E) (l : Dual ℝ E) (a b : W g) :=
  l (coord r a) + u a (coord r b) = 0 ∧ l (coord r b) + u b (coord r a) = 0

def coeffs : Prop :=
  ∀ w : Triangle g → ℝ, ∃ (u : W g → Dual ℝ E) (l : O g → Dual ℝ E)
      (m : Radial g → Dual ℝ E),
    (∀ x, u x (coord r x) = 0) ∧
    (∀ e, edgeEq r u (l e) (.inl (left g e)) (.inl (right g e))) ∧
    (∀ s, edgeEq r u (m s) (.inl s.2.val) (.inr s.1)) ∧
    ∀ t, l t.2.val (coord r (k t)) + m (src t) (coord r (j t)) +
         m (dst t) (coord r (i t)) = w t

theorem with_side (e : O g) :
    ∃ t : Triangle g, i t = .inl (left g e) ∧ j t = .inl (right g e) := by
  obtain ⟨p,ep,_,hp⟩ := g.step (lt_top_iff_ne_top.mpr (show e.val ≠ ⊤ from by
    intro eq
    have z := e.property
    rw [eq,g.top] at z
    contradiction))
  rw [e.property] at hp
  exact ⟨⟨⟨p,hp⟩,e,ep.le⟩,rfl,rfl⟩

theorem with_radius (s : Radial g) :
    ∃ t : Triangle g, Sum.inl s.2.val ∈ corners t ∧ Sum.inr s.1 ∈ corners t := by
  obtain ⟨e,ve,ep,he⟩ := g.step (s.2.property.lt_of_ne (fun eq => by
    have z := s.2.val.property
    rw [eq,s.1.property] at z
    contradiction))
  rw [s.2.val.property] at he
  let a : O g := ⟨e,he⟩
  refine ⟨⟨s.1,a,ep⟩,?_,by simp [corners,k]⟩
  rcases (Fan.ends g a s.2.val).mp ve.le with l|l <;> simp [corners,i,j,l]

theorem covered (x : W g) : ∃ t : Triangle g, x ∈ corners t := by
  cases x with
  | inr p =>
    obtain ⟨t,_,m⟩ := with_radius (⟨p,Fan.apex g p,Fan.apex_le g p⟩ : Radial g)
    exact ⟨t,m⟩
  | inl v =>
    obtain ⟨e,ve,_,he⟩ := g.step (lt_top_iff_ne_top.mpr (show v.val ≠ ⊤ from by
      intro eq
      have z := v.property
      rw [eq,g.top] at z
      contradiction))
    rw [v.property] at he
    let a : O g := ⟨e,he⟩
    obtain ⟨t,x,y⟩ := with_side a
    refine ⟨t,?_⟩
    rcases (Fan.ends g a v).mp ve.le with l|l <;> simp [corners,x,y,l]

theorem of_triples (h : AllTriples r) : coeffs r := by
  intro w
  obtain ⟨A,rep,val⟩ := h w
  let u (a : W g) := A a a
  let l (e : O g) := pair A (.inl (left g e)) (.inl (right g e))
  let m (s : Radial g) := pair A (.inl s.2.val) (.inr s.1)
  have edge (t : Triangle g) (a b : W g) (ha : a ∈ corners t) (hb : b ∈ corners t) :
      edgeEq r u (pair A a b) a b := by
    have x := rep a a b ⟨t,ha,ha,hb⟩ (.inl rfl)
    have y := rep b b a ⟨t,hb,hb,ha⟩ (.inl rfl)
    simp only [edgeEq,u,cubic,pair,LinearMap.add_apply] at x y ⊢
    constructor <;> linarith
  refine ⟨u,l,m,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨t,xt⟩ := covered x
    have a := rep x x x ⟨t,xt,xt,xt⟩ (.inl rfl)
    simp only [cubic,pair,LinearMap.add_apply,u] at a ⊢
    linarith
  · intro e
    obtain ⟨t,ti,tj⟩ := with_side e
    exact edge t _ _ (by rw [← ti]; simp [corners]) (by rw [← tj]; simp [corners])
  · intro s
    obtain ⟨t,a,b⟩ := with_radius s
    exact edge t _ _ a b
  · intro t
    change pair A (i t) (j t) (coord r (k t)) + pair A (i t) (k t) (coord r (j t)) +
      pair A (j t) (k t) (coord r (i t)) = w t
    rw [← val]
    simp only [cubic,pair,LinearMap.add_apply]
    ring

theorem old_mem (v : V g) (t : Triangle g) :
    Sum.inl v ∈ corners t ↔ v.val ≤ t.2.val.val := by
  simp [corners,i,j,k,Fan.ends]

theorem center_mem (p : P g) (t : Triangle g) :
    Sum.inr p ∈ corners t ↔ p = t.1 := by
  simp [corners,i,j,k]

theorem corner_inj : Function.Injective (corners (g:=g)) := by
  rintro ⟨p,e,ep⟩ ⟨q,f,fq⟩ eq
  have cp : p = q := (center_mem p ⟨q,f,fq⟩).mp
    (eq ▸ (center_mem p ⟨p,e,ep⟩).mpr rfl)
  subst q
  have ef : e.val ≤ f.val := by
    by_contra hn
    obtain ⟨a,_,ae,ha,af⟩ := g.escape bot_le bot_le hn
    rw [g.bot] at ha
    apply af
    exact (old_mem ⟨a,ha⟩ ⟨p,f,fq⟩).mp (eq ▸ (old_mem ⟨a,ha⟩ ⟨p,e,ep⟩).mpr ae)
  have efg : e = f := Subtype.ext (g.eq_rank ef (e.property.trans f.property.symm))
  subst f
  rfl

/-- Remove the square columns using the height form. -/
def adjust (u : W g → Dual ℝ E) (l : Dual ℝ E) (a b : W g) : Dual ℝ E :=
  l - u a - u b + (u a (coord r b) + u b (coord r a)) • r.form ⊥

theorem adjust_eval (u : W g → Dual ℝ E) (l : Dual ℝ E) (a b c : W g) :
    adjust r u l a b (coord r c) = l (coord r c) - u a (coord r c) - u b (coord r c) +
      (u a (coord r b) + u b (coord r a)) := by
  simp [adjust,height]

theorem adjust_ends {u : W g → Dual ℝ E} {l : Dual ℝ E} {a b : W g}
    (sq : ∀ x, u x (coord r x) = 0) (h : edgeEq r u l a b) :
    (adjust r u l a b (coord r a),adjust r u l a b (coord r b)) = (0,0) := by
  rw [adjust_eval,adjust_eval,sq a,sq b]
  exact Prod.ext (by dsimp; linarith [h.1]) (by dsimp; linarith [h.2])

theorem onto (c : coeffs r) : Function.Surjective (readout r) := by
  intro w
  obtain ⟨u,l,m,sq,old,rad,h⟩ := c w
  let f (e : O g) := adjust r u (l e) (.inl (left g e)) (.inl (right g e))
  let d (s : Radial g) := adjust r u (m s) (.inl s.2.val) (.inr s.1)
  have k₁ (e : O g) : (f e).domRestrict (plane r ⊤) ∈ LinearMap.ker (outer r e) :=
    LinearMap.mem_ker.mpr (adjust_ends r sq (old e))
  have k₂ (s : Radial g) : (d s).domRestrict (plane r s.1.val) ∈ LinearMap.ker (inner r s) :=
    LinearMap.mem_ker.mpr (adjust_ends r sq (rad s))
  refine ⟨(fun e => ⟨_,k₁ e⟩,fun s => ⟨_,k₂ s⟩),?_⟩
  funext t
  change adjust r u (l t.2.val) (i t) (j t) (coord r (k t)) +
    adjust r u (m (src t)) (i t) (k t) (coord r (j t)) +
    adjust r u (m (dst t)) (j t) (k t) (coord r (i t)) = w t
  rw [adjust_eval,adjust_eval,adjust_eval,← h]
  ring

theorem polygon_bound [Fintype L] [FiniteDimensional ℝ E] (c : coeffs r) :
    countRank g 3 ≤ 4 * countRank g 2 :=
  bound_of_onto r (onto r c)

theorem polygon_bound_of_triples [Fintype L] [FiniteDimensional ℝ E] (h : AllTriples r) :
    countRank g 3 ≤ 4 * countRank g 2 :=
  polygon_bound r (of_triples r h)

end SixFlags.Spokes
