import Main
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial restrictions and derivative choices in a four-dimensional affine chart.
A polynomial expression suffices: the degree used here is the usual upper bound
obtained from a sum of products, without collecting like terms. -/
noncomputable section
open scoped Classical
open Finset Module Polynomial

namespace Seven.Cut

abbrev D := Fin 4 → ℝ
abbrev P := Dual ℝ D

inductive Expr
| const (a : ℝ)
| coord (v : D)
| plus (f g : Expr)
| times (f g : Expr)

namespace Expr

def deg : Expr → ℕ
| const _ => 0
| coord _ => 1
| plus f g => max f.deg g.deg
| times f g => f.deg + g.deg

def val : Expr → P → ℝ
| const a, _ => a
| coord v, p => p v
| plus f g, p => f.val p + g.val p
| times f g, p => f.val p * g.val p

def line : Expr → P → P → Polynomial ℝ
| const a, _, _ => C a
| coord v, p, d => C (p v) + C (d v) * X
| plus f g, p, d => f.line p d + g.line p d
| times f g, p, d => f.line p d * g.line p d

def grad : Expr → P → D
| const _, _ => 0
| coord v, _ => v
| plus f g, p => f.grad p + g.grad p
| times f g, p => g.val p • f.grad p + f.val p • g.grad p

def diff : Expr → P → Expr
| const _, _ => const 0
| coord v, d => const (d v)
| plus f g, d => plus (f.diff d) (g.diff d)
| times f g, d => plus (times (f.diff d) g) (times f (g.diff d))

theorem line_val (f : Expr) (p d : P) (s : ℝ) :
    (f.line p d).eval s = f.val (p + s • d) := by
  induction f <;> simp only [val, line, eval_C, eval_X, eval_add, eval_mul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, *]
  rw [mul_comm]

theorem line_deg (f : Expr) (p d : P) : (f.line p d).natDegree ≤ f.deg := by
  induction f with
  | const => simp [line, deg]
  | coord v =>
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_mul_le).trans (by simp [deg])))
  | plus f g hf hg => exact (natDegree_add_le _ _).trans (max_le_max hf hg)
  | times f g hf hg => exact natDegree_mul_le.trans (Nat.add_le_add hf hg)

theorem diff_val (f : Expr) (p d : P) : (f.diff d).val p = d (f.grad p) := by
  induction f <;> simp [val, diff, grad, *, mul_comm]

theorem diff_deg (f : Expr) (d : P) : (f.diff d).deg ≤ f.deg := by
  induction f with
  | const => simp [deg, diff]
  | coord => simp [deg, diff]
  | plus f g hf hg => exact max_le_max hf hg
  | times f g hf hg => exact max_le (Nat.add_le_add_right hf _) (Nat.add_le_add_left hg _)

theorem diff_line (f : Expr) (p d : P) : (f.diff d).line p d = derivative (f.line p d) := by
  induction f <;> simp [line, diff, *, derivative_mul]

def jet (f : Expr) : List P → Expr
| [] => f
| d :: w => (f.jet w).diff d

theorem jet_deg (f : Expr) (w : List P) : (f.jet w).deg ≤ f.deg := by
  induction w with
  | nil => exact le_rfl
  | cons d w ih => exact (diff_deg _ d).trans ih

private theorem nonzeroJetLine (f : Expr) (p d : P) (h : f.line p d ≠ 0) :
    ∃ w : List P, (f.jet w).val p ≠ 0 := by
  by_cases hp : f.val p = 0
  · have hd : derivative (f.line p d) ≠ 0 := by
      intro h'
      have e : (f.line p d).coeff 0 = 0 := by
        simpa only [coeff_zero_eq_eval_zero, line_val, zero_smul, add_zero] using hp
      apply h
      rw [eq_C_of_derivative_eq_zero h',e,map_zero]
    have hn : (f.diff d).line p d ≠ 0 := by rwa [diff_line]
    obtain ⟨w, hw⟩ := nonzeroJetLine (f.diff d) p d hn
    have eq : (f.diff d).jet w = f.jet (w ++ [d]) := by
      clear hw
      induction w with
      | nil => rfl
      | cons a w ih => simp only [List.cons_append, jet, ih]
    exact ⟨_,eq ▸ hw⟩
  · exact ⟨[],hp⟩
termination_by (f.line p d).natDegree
decreasing_by rw [diff_line]; exact natDegree_derivative_lt (derivative_ne_zero.mp hd)

theorem nonzeroJet (f : Expr) (hn : ∃ q, f.val q ≠ 0) (p : P) :
    ∃ w : List P, (f.jet w).val p ≠ 0 := by
  obtain ⟨q,hq⟩ := hn
  apply nonzeroJetLine f p (q-p)
  intro h
  have e := line_val f p (q-p) 1
  simp [h] at e
  exact hq e.symm

end Expr

/-- If a direction escapes the tangent hyperplane, a line restriction is
nonzero at strictly lower derivative order than the order at the point. -/
def Jump (f : Expr) (a d : P) (s : ℝ) : Prop :=
  ∃ u : List P, (f.jet u).line a d ≠ 0 ∧
    ∀ w : List P, w.length ≤ u.length → (f.jet w).val (a + s • d) = 0

theorem normal (f : Expr) (hn : ∃ q, f.val q ≠ 0) (p : P) :
    ∃ y : D, y ≠ 0 ∧
    ∀ (a d : P) (s : ℝ), p = a + s • d → f.val p = 0 → d y ≠ 0 → Jump f a d s := by
  by_cases hp : f.val p = 0
  · obtain ⟨w, hw⟩ := f.nonzeroJet hn p
    have ex : ∃ n : ℕ, ∃ v : List P, v.length = n ∧ (f.jet v).val p ≠ 0 :=
      ⟨_, w, rfl, hw⟩
    obtain ⟨v, hv, hvp⟩ := Nat.find_spec ex
    cases v with
    | nil => exact (hvp hp).elim
    | cons c u =>
      rw [Expr.jet, Expr.diff_val] at hvp
      refine ⟨(f.jet u).grad p, fun e => hvp (by rw [e,map_zero]), ?_⟩
      intro a d s e _ hy
      refine ⟨u, ?_, ?_⟩
      · intro h
        apply hy
        rw [← Expr.diff_val, e, ← Expr.line_val, Expr.diff_line, h, derivative_zero, eval_zero]
      · intro w hw
        rw [← e]
        by_contra h
        have m := Nat.find_min' ex (m:=w.length) ⟨w,rfl,h⟩
        rw [List.length_cons] at hv
        omega
  · exact ⟨1, one_ne_zero, fun _ _ _ _ h => (hp h).elim⟩

theorem jumps (f : Expr) (a d : P) :
    ∃ R : Finset ℝ, R.card ≤ f.deg ∧ ∀ s, Jump f a d s → s ∈ R := by
  by_cases ex : ∃ n : ℕ, ∃ w : List P, w.length = n ∧ (f.jet w).line a d ≠ 0
  · obtain ⟨w, hw, hn⟩ := Nat.find_spec ex
    let p := (f.jet w).line a d
    refine ⟨p.roots.toFinset, (card_le_degree_of_subset_roots ?_).trans
      (((f.jet w).line_deg a d).trans (f.jet_deg w)), ?_⟩
    · intro x hx
      exact Multiset.mem_toFinset.mp (show x ∈ p.roots.toFinset from hx)
    · rintro s ⟨u,hu,hz⟩
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      rw [IsRoot, Expr.line_val]
      exact hz _ (hw.trans_le (Nat.find_min' ex ⟨u,rfl,hu⟩))
  · exact ⟨∅,Nat.zero_le _,by rintro s ⟨u,hu,_⟩; exact (ex ⟨_,u,rfl,hu⟩).elim⟩

open Submodule Kalai SixFlags.Sweep

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Choose a vector outside all the subspaces. On a line in a previously
chosen direction, at most one parameter value per old subspace is forbidden. -/
private theorem avoid (S : Finset (Submodule ℝ E)) (proper : ∀ W ∈ S, W ≠ ⊤) :
    ∃ x : E, ∀ W ∈ S, x ∉ W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W S _ ih =>
    obtain ⟨x,hx⟩ := ih fun U h => proper U (mem_insert_of_mem h)
    by_cases h : x ∈ W
    · obtain ⟨y,hy⟩ : ∃ y : E, y ∉ W := by
        by_contra! hall
        exact proper W (mem_insert_self _ _) (eq_top_iff.mpr (fun v _ => hall v))
      have pick (U : ↥S) : ∃ s : ℝ, ∀ t : ℝ, y + t • x ∈ U.val → t = s := by
        by_cases a : ∃ s : ℝ, y + s • x ∈ U.val
        · obtain ⟨s,hs⟩ := a
          refine ⟨s,fun t ht => ?_⟩
          by_contra n
          have r := sub_mem ht hs
          rw [add_sub_add_left_eq_sub,← sub_smul] at r
          exact hx U.val U.property ((U.val.smul_mem_iff (sub_ne_zero.mpr n)).mp r)
        · exact ⟨0, fun t ht => (a ⟨t,ht⟩).elim⟩
      choose f hf using pick
      obtain ⟨t,ht⟩ := (Set.finite_range f).exists_notMem
      refine ⟨y+t • x, ?_⟩
      intro U hu h'
      rcases mem_insert.mp hu with rfl|u
      · exact hy ((U.add_mem_iff_left (smul_mem U t h)).mp h')
      · exact ht ⟨⟨U,u⟩,(hf ⟨U,u⟩ t h').symm⟩
    · exact ⟨x, by simpa [h] using hx⟩

variable [FiniteDimensional ℝ E]

/-- A common complement to a finite family of four-planes. -/
private theorem complement (S : Finset (Submodule ℝ E))
    (dim : finrank ℝ E = 8) (hs : ∀ W ∈ S, finrank ℝ W = 4)
    (k : ℕ) (hk : k ≤ 4) :
    ∃ U : Submodule ℝ E, finrank ℝ U = k ∧ ∀ W ∈ S, U ⊓ W = ⊥ := by
  induction k with
  | zero => exact ⟨⊥,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨U,du,hU⟩ := ih (by omega)
    have sumdim (W) (h : W ∈ S) : finrank ℝ (U ⊔ W : Submodule ℝ E) = k+4 := by
      have e := finrank_sup_add_finrank_inf_eq U W
      rwa [hU W h, finrank_bot, add_zero, du, hs W h] at e
    obtain ⟨x,hx⟩ := avoid (insert U (S.image (fun W => U ⊔ W))) (by
      intro V hv n
      rcases mem_insert.mp hv with rfl|p
      · rw [n,finrank_top,dim] at du
        omega
      · obtain ⟨W,hW,rfl⟩ := mem_image.mp p
        have e := sumdim W hW
        rw [n,finrank_top,dim] at e
        omega)
    have dx := finrank_sup_span_singleton (hx U (mem_insert_self _ _))
    rw [du] at dx
    refine ⟨U ⊔ ℝ ∙ x, dx, ?_⟩
    intro W hW
    have d := finrank_sup_span_singleton (hx (U ⊔ W)
      (mem_insert_of_mem (mem_image_of_mem _ hW)))
    rw [sumdim W hW, sup_right_comm] at d
    have e := finrank_sup_add_finrank_inf_eq (U ⊔ ℝ ∙ x) W
    rw [dx,d,hs W hW] at e
    exact Submodule.finrank_eq_zero.mp (by omega)

end

variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 8} (r : g.Realization E)
  (A B : Finset L)

/-- The affine chart contains one point per upper face, with one parametrized
line through the points over each lower face. The lift takes a normal in the
chart back to a vector in the original four-plane. -/
structure Chart where
  point : L → P
  base : L → P
  dir : L → P
  param : L → L → ℝ
  lift : L → D →ₗ[ℝ] E
  inj : Set.InjOn point A
  meet : ∀ x ∈ A, ∀ b ∈ B, b ≤ x → point x = base b + param b x • dir b
  nonzero : ∀ x ∈ A, ∀ y, y ≠ 0 → lift x y ≠ 0
  inside : ∀ x ∈ A, ∀ y, lift x y ∈ plane r x
  tangent : ∀ x ∈ A, ∀ b ∈ B, b ≤ x → ∀ y, dir b y = 0 → lift x y ∈ plane r b

private theorem projection (hA : ∀ x ∈ A, g.rk x = 4) :
    ∃ (u : E →ₗ[ℝ] D) (l : L → D →ₗ[ℝ] E), ∀ x ∈ A,
      (∀ y, l x y ∈ plane r x) ∧ (∀ y, u (l x y) = y) ∧
      (∀ v ∈ plane r x, l x (u v) = v) := by
  have d : finrank ℝ D = 4 := by simp [D]
  obtain ⟨W,hW,hw⟩ := complement (A.image (plane r)) r.dim (by
    intro T h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [plane_rank,hA x hx]) 4 le_rfl
  have eq : finrank ℝ (E ⧸ W) = finrank ℝ D := by
    have e := W.finrank_quotient_add_finrank
    rw [hW,r.dim] at e
    omega
  let i := LinearEquiv.ofFinrankEq _ _ eq
  let u := i.toLinearMap.comp W.mkQ
  have eqk : LinearMap.ker u = W := by
    ext v
    change i (W.mkQ v) = 0 ↔ _
    rw [map_eq_zero_iff _ i.injective, ← LinearMap.mem_ker, ker_mkQ]
  have ex (x : L) : ∃ l : D →ₗ[ℝ] E, x ∈ A →
      (∀ y, l y ∈ plane r x) ∧ (∀ y, u (l y) = y) ∧
      (∀ v ∈ plane r x, l (u v) = v) := by
    by_cases hx : x ∈ A
    · let T := plane r x
      have k : Function.Injective (u.domRestrict T) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro v hv
        have he : v.val ∈ W ⊓ T := ⟨eqk ▸ LinearMap.mem_ker.mpr (show u v.val = 0 from hv),v.2⟩
        rw [show W ⊓ T = ⊥ from hw _ (mem_image_of_mem _ hx)] at he
        exact Subtype.ext he
      let j := (u.domRestrict T).linearEquivOfInjective k
        (by rw [d]; exact (plane_rank r x).trans (hA _ hx))
      refine ⟨T.subtype.comp j.symm.toLinearMap, fun _ => ⟨fun y => (j.symm y).2,
        fun y => j.apply_symm_apply y, fun v hv => ?_⟩⟩
      exact congrArg Subtype.val (j.symm_apply_apply ⟨v,hv⟩)
    · exact ⟨0, fun h => (hx h).elim⟩
  choose l hl using ex
  exact ⟨u,l,hl⟩

omit [FiniteDimensional ℝ E] in
private theorem distinctPoints (hA : ∀ x ∈ A, g.rk x = 4)
    (u : E →ₗ[ℝ] D) (l : L → D →ₗ[ℝ] E)
    (hl : ∀ x ∈ A, (∀ y, l x y ∈ plane r x) ∧ (∀ y, u (l x y) = y) ∧
      (∀ v ∈ plane r x, l x (u v) = v)) :
    ∃ h : Dual ℝ E, Set.InjOn (fun x => h.comp (l x)) A := by
  let pairs := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let v (p : L × L) := r.vec p.1 - l p.2 (u (r.vec p.1))
  let K (p : L × L) := LinearMap.ker (Dual.eval ℝ E (v p))
  have proper : ∀ W ∈ pairs.image K, W ≠ ⊤ := by
    intro W hw n
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,xy⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have vn : v (x,y) ≠ 0 := by
      intro he
      have e : r.vec x = l y (u (r.vec x)) := sub_eq_zero.mp he
      apply peer ((hA _ hx).trans (hA _ hy).symm) xy
      apply (r.zero x y).mp
      rw [e]
      exact LinearMap.mem_ker.mp (plane_zero r le_rfl ((hl y hy).1 _))
    obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero ℝ vn
    apply hf
    exact (show f ∈ K (x,y) by rw [n]; exact mem_top)
  obtain ⟨h,hn⟩ := avoid _ proper
  refine ⟨h, ?_⟩
  intro x hx y hy he
  by_contra ne
  apply hn (K (x,y)) (mem_image_of_mem _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩))
  change h (r.vec x - l y (u (r.vec x))) = 0
  rw [map_sub,sub_eq_zero]
  have e : h (l x (u (r.vec x))) = h (l y (u (r.vec x))) :=
    LinearMap.congr_fun he _
  rwa [(hl x hx).2.2 _ (on_plane r le_rfl)] at e

/-- Choose the chart by projecting first to four coordinates invertibly on
all upper faces. An extra height functional gives their distinct graph
equations. For a lower face the ambiguity in the equation is one-dimensional. -/
theorem chart (hA : ∀ x ∈ A, g.rk x = 4) (hB : ∀ b ∈ B, g.rk b = 3) :
    Nonempty (Chart r A B) := by
  obtain ⟨u,l,hl⟩ := projection r A hA
  obtain ⟨h,inj⟩ := distinctPoints r A hA u l hl
  let p (x : L) := h.comp (l x)
  have param (b : L) : ∃ (a d : P) (s : L → ℝ), b ∈ B → ∀ x ∈ A, b ≤ x →
      p x = a + s x • d ∧ ∀ y, d y = 0 → l x y ∈ plane r b := by
    by_cases e : b ∈ B ∧ ∃ t ∈ A, b ≤ t
    · obtain ⟨hb,t,ht,bt⟩ := e
      let U := (plane r b).map u
      have du : finrank ℝ U = 3 := by
        have m : Function.Injective (u.domRestrict (plane r b)) := by
          intro v w e
          apply Subtype.ext
          rw [← (hl t ht).2.2 v (plane_le r bt v.property),
              ← (hl t ht).2.2 w (plane_le r bt w.property)]
          exact congrArg (l t) e
        unfold U
        rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj m,
          plane_rank,hB _ hb]
      have da : finrank ℝ U.dualAnnihilator = 1 := by
        have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq U
        rw [du, show finrank ℝ D = 4 by simp [D]] at eq
        omega
      obtain ⟨d, hd, nd⟩ := exists_mem_ne_zero_of_ne_bot
        (show U.dualAnnihilator ≠ ⊥ by intro e; rw [e,finrank_bot] at da; contradiction)
      have span : ℝ ∙ d = U.dualAnnihilator :=
        eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hd)
          ((finrank_span_singleton nd).trans da.symm)
      have coeff (x : L) : ∃ s : ℝ, x ∈ A → b ≤ x → p x = p t + s • d := by
        by_cases e : x ∈ A ∧ b ≤ x
        · obtain ⟨hx,bx⟩ := e
          have m : p x - p t ∈ U.dualAnnihilator := by
            apply (mem_dualAnnihilator _).mpr
            rintro _ ⟨v,hv,rfl⟩
            change h (l x (u v)) - h (l t (u v)) = 0
            rw [(hl x hx).2.2 _ (plane_le r bx hv), (hl t ht).2.2 _ (plane_le r bt hv),
              sub_self]
          rw [← span,mem_span_singleton] at m
          obtain ⟨s,hs⟩ := m
          exact ⟨s,fun _ _ => by rw [hs, add_sub_cancel]⟩
        · exact ⟨0,fun hx bx => (e ⟨hx,bx⟩).elim⟩
      choose s hs using coeff
      refine ⟨p t,d,s,fun _ x hx bx => ⟨hs x hx bx,?_⟩⟩
      intro y hy
      have my : y ∈ U := by
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=U),
          mem_dualCoannihilator, ← span]
        intro f hf
        obtain ⟨c,rfl⟩ := mem_span_singleton.mp hf
        rw [LinearMap.smul_apply,hy,smul_zero]
      obtain ⟨v,hv,rfl⟩ := mem_map.mp my
      rwa [(hl x hx).2.2 v (plane_le r bx hv)]
    · exact ⟨0,0,0,fun hb x hx bx => (e ⟨hb,x,hx,bx⟩).elim⟩
  choose a d s hs using param
  exact ⟨⟨p,a,d,s,l,inj,fun x hx b hb bx => (hs b hb x hx bx).1,
    fun x hx y hy e => hy (by rw [← (hl x hx).2.1 y,e,map_zero]),
    fun x hx => (hl x hx).1, fun x hx b hb bx => (hs b hb x hx bx).2⟩⟩

end Seven.Cut
