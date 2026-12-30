import Mathlib.LinearAlgebra.Basis.VectorSpace
import Six.Figures
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Cubic
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {x y b : L}
open Sweep

def point (r : g.Realization E) (x : L) :=
  (r.form ⊥ (r.vec x))⁻¹ • r.vec x

omit [Fintype L] [FiniteDimensional ℝ E] in
theorem point_height (r : g.Realization E) (rx : g.rk x = 1) :
    r.form ⊥ (point r x) = 1 := by
  have h : ¬ x ≤ ⊥ := fun l => by rw [bot_unique l,g.bot] at rx; contradiction
  rw [point,map_smul,smul_eq_mul,inv_mul_cancel₀ (pos r h).ne']

omit [Fintype L] [FiniteDimensional ℝ E] in
theorem point_zero (r : g.Realization E) (rx : g.rk x = 1) :
    r.form y (point r x) = 0 ↔ x ≤ y := by
  have h : ¬ x ≤ ⊥ := fun l => by rw [bot_unique l,g.bot] at rx; contradiction
  simp [point,smul_eq_mul,(pos r h).ne',r.zero]

def place (r : g.Realization E) (l : x ≤ b) : plane r b :=
  ⟨point r x,Submodule.smul_mem _ _ (on_plane r l)⟩

def evalEnds (r : g.Realization E) (a : x ≤ b) (c : y ≤ b) :
    Dual ℝ (plane r b) →ₗ[ℝ] ℝ × ℝ :=
  (Dual.eval ℝ _ (place r a)).prod (Dual.eval ℝ _ (place r c))

omit [Fintype L] [FiniteDimensional ℝ E] in
theorem eval_onto (r : g.Realization E) (a : x ≤ b) (c : y ≤ b)
    (rx : g.rk x = 1) (ry : g.rk y = 1) (ne : x ≠ y) :
    Function.Surjective (evalEnds r a c) := by
  rintro ⟨u,v⟩
  have lx : r.form y (point r x) ≠ 0 := fun z =>
    ne (g.eq_rank ((point_zero r rx).mp z) (rx.trans ry.symm))
  have ly : r.form x (point r y) ≠ 0 := fun z =>
    ne (g.eq_rank ((point_zero r ry).mp z) (ry.trans rx.symm)).symm
  let f := (u / r.form y (point r x)) • r.form y +
    (v / r.form x (point r y)) • r.form x
  refine ⟨f.domRestrict (plane r b),?_⟩
  change (f (point r x),f (point r y)) = (u,v)
  simp only [f,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    (point_zero r rx).mpr le_rfl,(point_zero r ry).mpr le_rfl,
    div_mul_cancel₀ _ lx,div_mul_cancel₀ _ ly,mul_zero,add_zero,zero_add]

omit [Fintype L] in
theorem channels (r : g.Realization E) (a : x ≤ b) (c : y ≤ b)
    (rx : g.rk x = 1) (ry : g.rk y = 1) (ne : x ≠ y) :
    finrank ℝ (LinearMap.ker (evalEnds r a c)) = g.rk b - 2 := by
  have l := (evalEnds r a c).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (eval_onto r a c rx ry ne),finrank_top,
    finrank_prod,finrank_self,Subspace.dual_finrank_eq,plane_rank] at l
  omega

/-- The carrier of an original edge is the full homogeneous space.
For a new diagonal it is the span of its original polygon. -/
structure Frame (g : Grading L 6) where
  I : Type
  T : Type
  finiteI : Fintype I
  finiteT : Fintype T
  a : I → L
  b : I → L
  parent : I → L
  left : ∀ j, a j ≤ parent j
  right : ∀ j, b j ≤ parent j
  low : ∀ j, g.rk (a j) = 1
  high : ∀ j, g.rk (b j) = 1
  ne : ∀ j, a j ≠ b j
  i : T → L
  j : T → L
  k : T → L
  e : T → I
  f : T → I
  d : T → I
  le1 : ∀ t, k t ≤ parent (e t)
  le2 : ∀ t, i t ≤ parent (f t)
  le3 : ∀ t, j t ≤ parent (d t)
  ends : ∀ t,
    ((a (e t) = i t ∧ b (e t) = j t) ∨ (a (e t) = j t ∧ b (e t) = i t)) ∧
    ((a (f t) = j t ∧ b (f t) = k t) ∨ (a (f t) = k t ∧ b (f t) = j t)) ∧
    ((a (d t) = k t ∧ b (d t) = i t) ∨ (a (d t) = i t ∧ b (d t) = k t))

attribute [instance] Frame.finiteI Frame.finiteT
namespace Frame
variable (s : Frame g) (r : g.Realization E)

abbrev Params := ∀ u : s.I, ↥(LinearMap.ker (evalEnds r (s.left u) (s.right u)))

def readout : s.Params r →ₗ[ℝ] (s.T → ℝ) where
  toFun w t :=
    (w (s.e t)).val (place r (s.le1 t)) +
    (w (s.f t)).val (place r (s.le2 t)) +
    (w (s.d t)).val (place r (s.le3 t))
  map_add' u v := by ext; simp; ring
  map_smul' c u := by ext; simp; ring

omit [Fintype L] in
theorem readout_rank (onto : Function.Surjective (s.readout r)) :
    Fintype.card s.T ≤ ∑ u : s.I, (g.rk (s.parent u) - 2) := by
  have a := LinearMap.finrank_le_finrank_of_surjective onto
  unfold Params at a
  have : ∀ i : s.I, Module.Free ℝ ↥(evalEnds r (s.left i) (s.right i)).ker := fun i => Module.Free.of_divisionRing ℝ ↥(evalEnds r (s.left i) (s.right i)).ker
  rw [finrank_pi,finrank_pi_fintype] at a
  apply a.trans
  exact le_of_eq (sum_congr rfl fun u _ =>
    channels r (s.left u) (s.right u) (s.low u) (s.high u) (s.ne u))

def coeffs : Prop :=
  ∀ w : s.T → ℝ, ∃ (u : L → Dual ℝ E) (l : s.I → Dual ℝ E),
    (∀ x, g.rk x = 1 → u x (point r x) = 0) ∧
    (∀ a, l a (point r (s.a a)) + u (s.a a) (point r (s.b a)) = 0 ∧
          l a (point r (s.b a)) + u (s.b a) (point r (s.a a)) = 0) ∧
    ∀ t, l (s.e t) (point r (s.k t)) + l (s.f t) (point r (s.i t)) +
         l (s.d t) (point r (s.j t)) = w t

def adjust (u : L → Dual ℝ E) (l : s.I → Dual ℝ E) (a : s.I) : Dual ℝ E :=
  l a - u (s.a a) - u (s.b a) +
    (u (s.a a) (point r (s.b a)) + u (s.b a) (point r (s.a a))) • r.form ⊥

omit [Fintype L] [FiniteDimensional ℝ E] in
theorem adjust_eval (u : L → Dual ℝ E) (l : s.I → Dual ℝ E) (a : s.I)
    (rx : g.rk x = 1) :
    s.adjust r u l a (point r x) = l a (point r x) - u (s.a a) (point r x) -
      u (s.b a) (point r x) + (u (s.a a) (point r (s.b a)) +
        u (s.b a) (point r (s.a a))) := by
  simp [adjust,point_height r rx]

omit [Fintype L] [FiniteDimensional ℝ E] in
theorem onto (h : s.coeffs r) : Function.Surjective (s.readout r) := by
  intro w
  obtain ⟨u,l,v,p,c⟩ := h w
  have k (a : s.I) : (s.adjust r u l a).domRestrict (plane r (s.parent a)) ∈
      LinearMap.ker (evalEnds r (s.left a) (s.right a)) := by
    apply LinearMap.mem_ker.mpr
    change (s.adjust r u l a (point r (s.a a)),s.adjust r u l a (point r (s.b a))) = (0,0)
    rw [s.adjust_eval r u l _ (s.low a), s.adjust_eval r u l _ (s.high a),
      v _ (s.low a),v _ (s.high a)]
    exact Prod.ext (by dsimp; linarith [(p a).1]) (by dsimp; linarith [(p a).2])
  refine ⟨fun a => ⟨_,k a⟩,?_⟩
  ext t
  change s.adjust r u l (s.e t) (point r (s.k t)) +
    s.adjust r u l (s.f t) (point r (s.i t)) + s.adjust r u l (s.d t) (point r (s.j t)) = w t
  have rk (a : s.I) {x y} (d : (s.a a = x ∧ s.b a = y) ∨ (s.a a = y ∧ s.b a = x)) :
      g.rk x = 1 := by
    rcases d with d | d
    · rw [← d.1,s.low]
    rw [← d.2,s.high]
  obtain ⟨e,f,d⟩ := s.ends t
  rw [s.adjust_eval r u l _ (rk _ d),s.adjust_eval r u l _ (rk _ e),
    s.adjust_eval r u l _ (rk _ f),← c]
  rcases e with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases f with ⟨m,n⟩ | ⟨m,n⟩ <;>
    rcases d with ⟨o,p⟩ | ⟨o,p⟩ <;> rw [a,b,m,n,o,p] <;> ring

end Frame
end SixFlags.Cubic
