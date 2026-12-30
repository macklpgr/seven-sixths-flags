import Six.Relabel

/-! The polygon-center terms in the localization pairing vanish on every
realization. The two upper rays in one chamber give the comparison matrix. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Spokes
open Trace Chambers Cubic
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] (r : g.Realization E)
  [Fintype L] (A : Shell (Labels g) (Chamber g))

structure Actual : Prop where
  live_col : ∀ s v, A.x v s ≠ 0 ↔ live s (labels g v)
  linear : ∀ f ∈ A.forms, ∃ l : Dual ℝ E, ∀ i, f i = l (point r (labels g i))
  spatial : ∀ l : Dual ℝ E, l (point r ⊤) = 0 →
    (fun i => l (point r (labels g i))) ∈ A.forms

variable {A r} (P : Actual r A)
namespace Actual

include P

theorem low (s : Chamber g) (v : W g) :
    A.x (.inl v) s ≠ 0 ↔ v ∈ corners (triangle s) := by
  rw [P.live_col,labels_inl,low_iff]

theorem upper (s : Chamber g) (v : High g) :
    A.x (.inr v) s ≠ 0 ↔ v = third s ∨ v = fourth s := by
  rw [P.live_col,labels_inr,high_iff]

theorem cover (t : Triangle g) : ∃ s, ∀ v ∈ corners t, A.x (.inl v) s ≠ 0 := by
  obtain ⟨s,rfl⟩ := above t
  exact ⟨s,fun v => (P.low s v).mpr⟩

omit P [Fintype L] in
theorem below {p : Fan.P g} {u v : W g} (ok : allowed (.inr p) u v) : face u ≤ p.val := by
  obtain ⟨t,hp,hu,_⟩ := ok
  rw [(center_mem p t).mp hp]
  cases u with
  | inl v => exact ((old_mem v t).mp hu).trans t.2.property
  | inr a => exact ((center_mem a t).mp hu).le

omit P [Fintype L] in
theorem adjust_top {D : L} (lt : D < ⊤) (l : Dual ℝ E) :
    ∃ f : Dual ℝ E, f (point r ⊤) = 0 ∧
      ∀ i, i ≤ D → f (point r i) = l (point r i) := by
  let c := l (point r ⊤) / r.form D (point r ⊤)
  refine ⟨l - c • r.form D,?_,fun i hi => ?_⟩
  · rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ (point_pos r lt.not_ge).ne',sub_self]
  rw [LinearMap.sub_apply,LinearMap.smul_apply,point_on r hi,smul_zero,sub_zero]

theorem extension (p : Fan.P g) (a : Dual ℝ E) :
    ∃ f ∈ A.forms, ∀ u v, allowed (.inr p) u v → f (.inl u) = a (coord r u) := by
  have lt : p.val < ⊤ := lt_top_iff_ne_top.mpr fun e => by
    have eq := p.property; rw [e,g.top] at eq; contradiction
  obtain ⟨f,top,eq⟩ := adjust_top (r:=r) lt a
  exact ⟨_,P.spatial f top,fun _ _ ok => eq _ (below ok)⟩

/-- At the two endpoints of the chosen edge, all five columns are
nonzero in just one chamber. -/
theorem anchor (s : Chamber g) :
    test A s.1 (third s) (fourth s) (.inl (i (triangle s))) (.inl (j (triangle s))) ≠ 0 := by
  let t := triangle s
  have hi : A.x (.inl (i t)) s ≠ 0 := (P.low _ _).mpr (by simp [t,corners])
  have hj : A.x (.inl (j t)) s ≠ 0 := (P.low _ _).mpr (by simp [t,corners])
  have hk : A.x (.inl (.inr s.1)) s ≠ 0 := (P.low _ _).mpr ((center_mem _ _).mpr rfl)
  have ha := (P.upper s (third s)).mpr (.inl rfl)
  have hb := (P.upper s (fourth s)).mpr (.inr rfl)
  rw [test,Shell.pairing,sum_eq_single s]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (A.nz s)
      (mul_ne_zero ha hb)) hk) hi) hj
  · intro u _ n
    by_contra nz
    simp only [Pi.mul_apply,mul_eq_zero,not_or] at nz
    apply n
    symm
    apply live_subset
    intro a h
    obtain ⟨m,ne,rfl⟩ := h
    fin_cases m
    · exact (P.live_col _ _).mp nz.1.2
    · exact (P.live_col _ _).mp nz.2
    · exact (P.live_col _ _).mp nz.1.1.2
    · exact (P.live_col _ _).mp nz.1.1.1.2.1
    · exact (P.live_col _ _).mp nz.1.1.1.2.2
    contradiction
  simp

/-- Any nonzero test entry is supported on a chamber using the same
three upper rays. -/
theorem test_mem (s : Chamber g) (u v : Labels g)
    (ne : test A s.1 (third s) (fourth s) u v ≠ 0) :
    ∃ t : Chamber g, t.1 = s.1 ∧ third t = third s ∧ fourth t = fourth s ∧
      A.x u t ≠ 0 ∧ A.x v t ≠ 0 := by
  obtain ⟨t,_,h⟩ := exists_ne_zero_of_sum_ne_zero ne
  simp only [Pi.mul_apply,ne_eq,mul_eq_zero,not_or] at h
  have c := (center_mem _ _).mp ((P.low _ _).mp h.1.1.2)
  have a := (P.upper _ _).mp h.1.1.1.2.1
  have b := (P.upper _ _).mp h.1.1.1.2.2
  have diff (s t : Chamber g) : third s ≠ fourth t := by
    intro eq
    have d := congrArg (fun w : High g => g.rk w.val) eq
    change g.rk s.2.2.1.val = g.rk t.2.2.2.val at d
    rw [s.2.2.1.property.1,t.2.2.2.property.1] at d
    contradiction
  exact ⟨t,c.symm,(a.resolve_right (diff s t)).symm,
    (b.resolve_left (diff t s).symm).symm,h.1.2,h.2⟩

theorem test_supp (s : Chamber g) (u v : W g) (n : ¬ allowed (.inr s.1) u v) :
    test A s.1 (third s) (fourth s) (.inl u) (.inl v) = 0 := by
  by_contra ne
  obtain ⟨t,ct,_,_,hu,hv⟩ := P.test_mem s _ _ ne
  exact n ⟨triangle t,(center_mem _ _).mpr ct.symm,(P.low _ _).mp hu,(P.low _ _).mp hv⟩

theorem contracted (s : Chamber g) (v : Labels g) (d : L)
    (hd : s.1.val ≤ d) (dt : d ≤ s.2.2.2.val) :
    ∑ a : High g, r.form d (point r a.val) *
      test A s.1 (third s) (fourth s) (.inr a) v = 0 := by
  have ft : s.2.2.2.val < ⊤ := lt_top_iff_ne_top.mpr fun e => by
    have n := s.2.2.2.property.1; rw [e,g.top] at n; contradiction
  obtain ⟨f,top,eq⟩ := adjust_top (r:=r) ft (r.form d)
  have bal := A.pair_balanced (quad_mem A.x (.inr (third s)) (.inr (fourth s)))
  have k := bal.zero _ (P.spatial _ top) (.inl (.inr s.1)) v
  simp_rw [fun i => bal.swap i (.inl (.inr s.1)) v] at k
  change ∑ a, f (point r (labels g a)) * test A s.1 (third s) (fourth s) a v = 0 at k
  rw [Fintype.sum_sum_type] at k
  have zero (u : W g) : f (point r (labels g (.inl u))) *
      test A s.1 (third s) (fourth s) (.inl u) v = 0 := by
    by_cases n : test A s.1 (third s) (fourth s) (.inl u) v = 0
    · rw [n,mul_zero]
    obtain ⟨t,ct,_,_,hu,_⟩ := P.test_mem s _ _ n
    have le := below (p:=s.1) (u:=u) (v:=u)
      ⟨triangle t,(center_mem _ _).mpr ct.symm,(P.low _ _).mp hu,(P.low _ _).mp hu⟩
    rw [labels_inl,eq _ (le.trans (hd.trans dt)),point_on r (le.trans hd),zero_mul]
  simp only [zero,sum_const_zero,zero_add,labels_inr] at k
  apply Eq.trans _ k
  refine sum_congr rfl fun a _ => ?_
  by_cases n : test A s.1 (third s) (fourth s) (.inr a) v = 0
  · rw [n,mul_zero,mul_zero]
  obtain ⟨t,_,rt,ft',ha,_⟩ := P.test_mem s _ _ n
  have le : a.val ≤ s.2.2.2.val := by
    rcases (P.upper _ _).mp ha with e|e
    · rw [e,rt]; exact s.2.2.2.property.2
    rw [e,ft']; exact le_rfl
  rw [eq _ le]

theorem test_high (s : Chamber g) (a : High g) (v : Labels g) :
    test A s.1 (third s) (fourth s) (.inr a) v = 0 := by
  let T := fun b : High g => test A s.1 (third s) (fourth s) (.inr b) v
  have loc (b : High g) (ne : T b ≠ 0) : b = third s ∨ b = fourth s := by
    obtain ⟨t,_,rt,ft,bb,_⟩ := P.test_mem s _ _ ne
    simpa only [rt,ft] using (P.upper t b).mp bb
  have zero : T (fourth s) = 0 := by
    have k := P.contracted s v _ s.2.2.1.property.2 s.2.2.2.property.2
    rw [sum_eq_single (fourth s)] at k
    · apply (mul_eq_zero.mp k).resolve_left
      apply (point_pos r _).ne'
      intro h
      have n := g.strict.monotone h
      change g.rk s.2.2.2.val ≤ g.rk s.2.2.1.val at n
      rw [s.2.2.1.property.1,s.2.2.2.property.1] at n
      omega
    · intro b _ ne
      by_cases n : T b = 0
      · exact mul_eq_zero_of_right _ n
      rw [(loc b n).resolve_right ne,point_on r (show (third s).val ≤ s.2.2.1.val from le_rfl),
        zero_mul]
    simp
  change T a = 0
  by_contra n
  have ac := (loc a n).resolve_right (fun e => n (e.symm ▸ zero))
  subst a
  have k := P.contracted s v _ le_rfl (s.2.2.1.property.2.trans s.2.2.2.property.2)
  rw [sum_eq_single (third s)] at k
  · apply n ((mul_eq_zero.mp k).resolve_left (point_pos r ?_).ne')
    intro h
    have m := g.strict.monotone h
    change g.rk s.2.2.1.val ≤ g.rk s.1.val at m
    rw [s.2.2.1.property.1,s.1.property] at m
    omega
  · intro b _ ne
    by_cases nz : T b = 0
    · exact mul_eq_zero_of_right _ nz
    rw [(loc b nz).resolve_left ne]
    exact mul_eq_zero_of_right _ zero
  simp

theorem centers (p : Fan.P g) : ∃ a b, TestPair A p a b := by
  obtain ⟨t,mt⟩ := covered (.inr p : W g)
  obtain ⟨s,rfl⟩ := above t
  have eq : p = s.1 := (center_mem _ _).mp mt
  subst p
  exact ⟨_,_,⟨⟨triangle s,rfl,P.anchor s⟩,P.test_high s,P.test_supp s⟩⟩

theorem geometry (one : ∃ f, eval A.x f = 1) {h : L → ℝ} (hp : ∀ i, 0 < h i)
    (hl : ∀ i, g.rk i = 1 ∨ g.rk i = 3 → h i = 1)
    (links : ∀ v : Fan.V g, Nonempty (A.Link (h ∘ labels g) (.inl (.inl v)))) :
    Geometry r A (h ∘ labels g) := by
  refine ⟨one,fun i => hp _,?_,?_,P.extension,P.cover,P.centers,links⟩
  · rintro (v|p)
    · exact hl _ (.inl v.property)
    exact hl _ (.inr p.property)
  intro f hf
  obtain ⟨l,e⟩ := P.linear f hf
  exact ⟨l,fun i => e (.inl i)⟩

end Actual
end SixFlags.Spokes
