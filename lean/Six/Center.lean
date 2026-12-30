import Six.Spokes

/-! # Vanishing on a polygon center

A symmetric balanced matrix on the star of a polygon center is determined by
one entry on an old side. We use the exposed realization to propagate over the
polygon, without choosing a cyclic ordering of its vertices. -/

noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Spokes
open Sweep Cubic
open Fan (V O P left right)
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] (r : g.Realization E)
  (p : P g) (z : W g → W g → ℝ)

namespace Center

theorem shared {v w : V g} (h : allowed (.inr p) (.inl w) (.inl v)) :
    ∃ e : O g, e.val ≤ p.val ∧ v.val ≤ e.val ∧ w.val ≤ e.val := by
  obtain ⟨t,hp,hw,hv⟩ := h
  exact ⟨t.2.val,by rw [(center_mem p t).mp hp]; exact t.2.property,
    (old_mem v t).mp hv,(old_mem w t).mp hw⟩

theorem single {q : P g} {b : W g} (h : allowed (.inr p) (.inr q) b) : q = p := by
  obtain ⟨t,hp,hq,_⟩ := h
  exact ((center_mem q t).mp hq).trans ((center_mem p t).mp hp).symm

theorem unique_other {e : O g} {v w u : V g} (ev : v.val ≤ e.val)
    (ew : w.val ≤ e.val) (eu : u.val ≤ e.val) (wv : w ≠ v) (uv : u ≠ v) : w = u := by
  rcases (Fan.ends g e v).mp ev with a|a <;>
    rcases (Fan.ends g e w).mp ew with b|b <;>
      rcases (Fan.ends g e u).mp eu with c|c <;> first
        | exact b.trans c.symm
        | exact (wv (b.trans a.symm)).elim
        | exact (uv (c.trans a.symm)).elim

variable [Fintype L]
    (supp : ∀ a b, ¬ allowed (.inr p) a b → z a b = 0)
    (balance : ∀ f : Dual ℝ E, ∀ b, ∑ a, f (coord r a) * z a b = 0)

include supp balance in
/-- A zero entry on a side leaves only the other side, its shared vertex
and the center as possible support. These three vectors are independent. -/
theorem vanish_column (v : V g) (e : O g) (ep : e.val ≤ p.val) (ve : v.val ≤ e.val)
    (zero : ∀ w : V g, w.val ≤ e.val → w ≠ v → z (.inl w) (.inl v) = 0) :
    ∀ a, z a (.inl v) = 0 := by
  have ve' : v.val < e.val := ve.lt_of_ne (fun eq => by
    have a := v.property; rw [eq,e.property] at a; contradiction)
  have ep' : e.val < p.val := ep.lt_of_ne (fun eq => by
    have a := e.property; rw [eq,p.property] at a; contradiction)
  obtain ⟨d,⟨vd,dp,_⟩,uniq⟩ := g.other ve' ep' (by rw [p.property,v.property])
  have rd : g.rk d = 2 := by
    have a := g.strict vd
    have b := g.strict dp
    rw [v.property] at a
    rw [p.property] at b
    omega
  have only (w : V g) (n : z (.inl w) (.inl v) ≠ 0) : w.val ≤ d := by
    by_cases vw : w = v
    · exact vw.symm ▸ vd.le
    obtain ⟨f,fp,vf,wf⟩ := shared p (Classical.byContradiction (fun h => n (supp _ _ h)))
    have ne : f.val ≠ e.val := fun h => n (zero w (h ▸ wf) vw)
    have m := uniq f.val ⟨vf.lt_of_ne (fun eq => by
      have a := v.property; rw [eq,f.property] at a; contradiction),
      fp.lt_of_ne (fun eq => by have a := f.property; rw [eq,p.property] at a; contradiction),ne⟩
    exact m ▸ wf
  have center (q : P g) (n : z (.inr q) (.inl v) ≠ 0) : q = p :=
    single p (Classical.byContradiction fun h => n (supp _ _ h))
  have c : z (.inr p) (.inl v) = 0 := by
    have h := balance (r.form d) (.inl v)
    rw [sum_eq_single (Sum.inr p)] at h
    · exact (mul_eq_zero.mp h).resolve_left (center_ne r p (by rw [rd]; decide))
    · intro a _ neq
      by_cases n : z a (.inl v) = 0
      · exact mul_eq_zero_of_right _ n
      apply mul_eq_zero_of_left
      cases a with
      | inl w => exact (point_zero r w.property).mpr (only w n)
      | inr q => exact (neq (congrArg Sum.inr (center q n))).elim
    simp
  have ded (q : P g) : z (.inr q) (.inl v) = 0 := by
    by_contra n
    exact n ((center q n).symm ▸ c)
  have old (w : V g) (wv : w ≠ v) : z (.inl w) (.inl v) = 0 := by
    by_contra n
    have h := balance (r.form v.val) (.inl v)
    rw [sum_eq_single (Sum.inl w)] at h
    · have l : w.val ≤ v.val := (point_zero r w.property).mp ((mul_eq_zero.mp h).resolve_right n)
      exact wv (Subtype.ext (g.eq_rank l (w.property.trans v.property.symm)))
    · intro a _ neq
      cases a with
      | inr q => exact mul_eq_zero_of_right _ (ded q)
      | inl u =>
        by_cases uv : u = v
        · subst u
          exact mul_eq_zero_of_left ((point_zero r v.property).mpr le_rfl) _
        apply mul_eq_zero_of_right
        by_contra nu
        exact neq (congrArg Sum.inl (unique_other (e:=⟨d,rd⟩) vd.le (only u nu) (only w n) uv wv))
    simp
  have all (a : W g) (ne : a ≠ .inl v) : z a (.inl v) = 0 := by
    cases a with
    | inl w => exact old w (fun h => ne (congrArg Sum.inl h))
    | inr q => exact ded q
  intro a
  rcases eq_or_ne a (.inl v) with eq|ne
  · subst a
    have h := balance (r.form ⊥) (.inl v)
    rw [sum_eq_single (Sum.inl v),height,one_mul] at h
    · exact h
    · exact fun b _ l => mul_eq_zero_of_right _ (all b l)
    simp
  exact all a ne

variable [FiniteDimensional ℝ E]

include r in
/-- If a set of vertices of a polygon contains all neighbors of each of its
members, it contains every vertex or is empty. The minimizing vertex for a
linear objective on the set is a local minimum on the whole polygon. -/
theorem connected (B : V g → Prop)
    (inside : ∀ v, B v → v.val ≤ p.val)
    (closed : ∀ v, B v → ∀ e : O g, v.val ≤ e.val → e.val ≤ p.val →
      ∀ u : V g, u.val ≤ e.val → B u)
    (x : V g) (xp : x.val ≤ p.val) (away : ¬ B x) : ∀ v, ¬ B v := by
  intro a ba
  let S := univ.filter B
  let f (v : V g) := r.form x.val (point r v.val)
  obtain ⟨v,hv,minv⟩ := S.exists_min_image f ⟨a,mem_filter.mpr ⟨mem_univ _,ba⟩⟩
  have bv := (mem_filter.mp hv).2
  have vx : ¬ v.val ≤ x.val := fun l => away
    ((show v = x from Subtype.ext (g.eq_rank l (v.property.trans x.property.symm))) ▸ bv)
  let w := r.form x.val - f v • r.form ⊥
  have hp (u : V g) : 0 < r.form ⊥ (r.vec u.val) := pos r (Fan.vertex_pos g u).not_ge
  have fv : 0 < f v := by
    rw [show f v = r.form x.val (point r v.val) from rfl,point,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hp v)) (pos r vx)
  have value (u : V g) : w (point r u.val) = f u - f v := by
    simp [w,f,point_height r u.property]
  have wv : w (r.vec v.val) = 0 := by
    have m := value v
    rw [point,map_smul,smul_eq_mul,sub_self] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero (hp v).ne')
  have ker : plane r v.val ≤ LinearMap.ker w := by
    have k : plane r ⊥ ≤ LinearMap.ker w := by
      rw [show plane r ⊥ = ⊥ from Submodule.finrank_eq_zero.mp
        ((plane_rank r ⊥).trans g.bot)]
      exact bot_le
    intro y hy
    apply LinearMap.mem_ker.mpr
    rw [line_ratio r bot_le (show g.rk v.val = g.rk ⊥ + 1 by rw [v.property,g.bot])
      (r.form ⊥) w (plane_zero r le_rfl) k (hp v).ne' hy,wv,mul_zero]
  have all (i : L) (hi : Atom g v.val p.val i) : 0 ≤ w (r.vec i) := by
    obtain ⟨vi,ip,ri⟩ := hi
    let e : O g := ⟨i,by rw [ri,v.property]⟩
    obtain ⟨u,_,ui,ru,uv⟩ := g.escape (show ⊥ ≤ v.val from bot_le) bot_le vi.not_ge
    rw [g.bot] at ru
    let y : V g := ⟨u,ru⟩
    have by' := closed v bv e vi.le ip y ui
    have m : 0 ≤ w (point r y.val) :=
      (value y).symm ▸ sub_nonneg.mpr (minv y (mem_filter.mpr ⟨mem_univ _,by'⟩))
    rw [point,map_smul,smul_eq_mul] at m
    have wu : 0 ≤ w (r.vec u) := nonneg_of_mul_nonneg_right m (inv_pos.mpr (hp y))
    rw [line_ratio r vi.le ri (r.form v.val) w (plane_zero r le_rfl) ker
      (pos r vi.not_ge).ne' (on_plane r ui)] at wu
    exact nonneg_of_mul_nonneg_right wu (div_pos (pos r uv) (pos r vi.not_ge))
  have b := local_min r (inside v bv) w ker all xp
  rw [show w = r.form x.val - f v • r.form ⊥ from rfl,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,(r.zero _ _).mpr le_rfl] at b
  exact (mul_pos fv (hp x)).not_ge (sub_nonneg.mp b)

end Center

open Center
variable [Fintype L] [FiniteDimensional ℝ E]

/-- A single old side determines the entire balanced matrix at a center. -/
theorem center_vanish (symm : ∀ a b, z a b = z b a)
    (supp : ∀ a b, ¬ allowed (.inr p) a b → z a b = 0)
    (balance : ∀ f : Dual ℝ E, ∀ b, ∑ a, f (coord r a) * z a b = 0)
    (t : Triangle g) (pt : t.1 = p) (zero : z (i t) (j t) = 0) : z = 0 := by
  let B (v : V g) := ∃ a, z a (.inl v) ≠ 0
  have inside (v : V g) (bv : B v) : v.val ≤ p.val := by
    obtain ⟨a,ha⟩ := bv
    have h : allowed (.inr p) a (.inl v) := Classical.byContradiction fun l => ha (supp _ _ l)
    obtain ⟨s,hp,_,hv⟩ := h
    rw [(center_mem p s).mp hp]
    exact ((old_mem v s).mp hv).trans s.2.property
  have closed (v : V g) (bv : B v) (e : O g) (ve : v.val ≤ e.val) (ep : e.val ≤ p.val)
      (u : V g) (ue : u.val ≤ e.val) : B u := by
    by_cases uv : u = v
    · exact uv.symm ▸ bv
    refine ⟨.inl v,fun h => ?_⟩
    obtain ⟨a,ha⟩ := bv
    apply ha
    refine vanish_column r p z supp balance v e ep ve ?_ a
    intro w ew wv
    rw [unique_other ve ew ue wv uv,symm]
    exact h
  let e := t.2.val
  have ep : e.val ≤ p.val := pt ▸ t.2.property
  have l : (left g e).val ≤ e.val := (Fan.ends g _ _).mpr (.inl rfl)
  have h : (right g e).val ≤ e.val := (Fan.ends g _ _).mpr (.inr rfl)
  have away : ¬ B (right g e) := by
    rintro ⟨a,ha⟩
    apply ha
    refine vanish_column r p z supp balance (right g e) e ep h ?_ a
    intro w ew wv
    rw [unique_other h ew l wv (Fan.ends_ne g e)]
    exact zero
  have all := connected r p B inside closed _ (h.trans ep) away
  have old (a : W g) (v : V g) : z a (.inl v) = 0 :=
    Classical.byContradiction fun n => all v ⟨a,n⟩
  have high (q : P g) (a : W g) (n : q ≠ p) : z (.inr q) a = 0 :=
    supp _ _ (fun m => n (single p m))
  funext a b
  change z a b = 0
  cases b with
  | inl v => exact old _ _
  | inr q =>
    by_cases qp : q = p
    · subst q
      cases a with
      | inl v => rw [symm]; exact old _ _
      | inr q =>
        by_cases qp : q = p
        · subst q
          have h' := balance (r.form ⊥) (.inr p)
          rw [sum_eq_single (Sum.inr p),height,one_mul] at h'
          · exact h'
          · intro b _ ne
            apply mul_eq_zero_of_right
            cases b with
            | inl v => rw [symm]; exact old _ _
            | inr y => exact high _ _ (fun m => ne (congrArg Sum.inr m))
          simp
        exact high _ _ qp
    rw [symm]
    exact high _ _ qp

/-- Equality on one side determines equality of two center matrices. -/
theorem center_unique (z' : W g → W g → ℝ)
    (symm : ∀ a b, z a b = z b a) (symm' : ∀ a b, z' a b = z' b a)
    (supp : ∀ a b, ¬ allowed (.inr p) a b → z a b = 0)
    (supp' : ∀ a b, ¬ allowed (.inr p) a b → z' a b = 0)
    (balance : ∀ f : Dual ℝ E, ∀ b, ∑ a, f (coord r a) * z a b = 0)
    (balance' : ∀ f : Dual ℝ E, ∀ b, ∑ a, f (coord r a) * z' a b = 0)
    (t : Triangle g) (pt : t.1 = p) (eq : z (i t) (j t) = z' (i t) (j t)) : z = z' := by
  apply sub_eq_zero.mp
  refine center_vanish r p (z-z') ?_ ?_ ?_ t pt (sub_eq_zero.mpr eq)
  · exact fun a b => congrArg₂ (· - ·) (symm a b) (symm' a b)
  · intro a b n
    simp [supp _ _ n,supp' _ _ n]
  intro f b
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,balance,balance',sub_self]

end SixFlags.Spokes
