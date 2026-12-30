import Six.Links
import Six.Tensor
import Six.Center
import Six.Homogeneous

/-! Connecting the finite localization calculation to actual face numbers.
The polygon centers use the two upper rays of a chamber as a test pair.
No assumptions about vanishing of arbitrary stresses enter the data. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Spokes
open Trace
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] (r : g.Realization E)
  [Fintype L] {H M : Type} [Fintype H] [Fintype M]

abbrev Rays (g : Grading L 6) (H : Type) := W g ⊕ H

def extend (z : Cube (W g)) : Cube (Rays g H)
  | .inl a, .inl b, .inl c => z a b c
  | _, _, _ => 0

omit [Fintype L] [Fintype H] in
theorem extend_swap (z : Cube (W g)) (s : ∀ a b c, z a b c = z b a c) (a b c : Rays g H) :
    extend z a b c = extend z b a c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact s _ _ _

omit [Fintype L] [Fintype H] in
theorem extend_turn (z : Cube (W g)) (s : ∀ a b c, z a b c = z a c b) (a b c : Rays g H) :
    extend z a b c = extend z a c b := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact s _ _ _

theorem extend_balance {z : Cube (W g)} (e : Equilibrium r z)
    (f : Rays g H → ℝ) (a : Dual ℝ E) (eq : ∀ v, f (.inl v) = a (coord r v))
    (b c : Rays g H) : ∑ i, f i * extend z i b c = 0 := by
  rw [Fintype.sum_sum_type]
  cases b <;> cases c <;> simp [extend,eq,e.balance a]

def test (A : Shell (Rays g H) M) (p : Fan.P g) (a b : H) :=
  A.pairing (A.x (.inr a) * A.x (.inr b)) (.inl (.inr p))

/-- A higher pair meets the center in the star of a polygon cycle.
The test on one lower edge is a single nonzero localization summand. -/
structure TestPair (A : Shell (Rays g H) M) (p : Fan.P g) (a b : H) : Prop where
  anchor : ∃ t : Triangle g, t.1 = p ∧ test A p a b (.inl (i t)) (.inl (j t)) ≠ 0
  high : ∀ d : H, ∀ v, test A p a b (.inr d) v = 0
  supp : ∀ u v, ¬ allowed (.inr p) u v → test A p a b (.inl u) (.inl v) = 0

structure Geometry (A : Shell (Rays g H) M) (h : Rays g H → ℝ) : Prop where
  unit : ∃ f, eval A.x f = 1
  pos : ∀ i, 0 < h i
  height : ∀ v, h (.inl v) = 1
  restriction : ∀ f ∈ A.forms, ∃ a : Dual ℝ E, ∀ v, f (.inl v) = a (coord r v)
  extension : ∀ p : Fan.P g, ∀ a : Dual ℝ E, ∃ f ∈ A.forms,
    ∀ u v, allowed (.inr p) u v → f (.inl u) = a (coord r u)
  cover : ∀ t : Triangle g, ∃ s, ∀ u ∈ corners t, A.x (.inl u) s ≠ 0
  centers : ∀ p, ∃ a b, TestPair A p a b
  links : ∀ v : Fan.V g, Nonempty (A.Link h (.inl (.inl v)))

variable {r} {A : Shell (Rays g H) M} {h : Rays g H → ℝ} (D : Geometry r A h)

theorem test_sym (A : Shell (Rays g H) M) (p : Fan.P g) (a b : H) (u v) :
    test A p a b u v = test A p a b v u :=
  (A.pair_balanced (quad_mem _ _ _)).turn _ _ _

include D in
theorem test_balance (p : Fan.P g) (a b : H) (q : TestPair A p a b)
    (l : Dual ℝ E) (v : W g) :
    ∑ u, l (coord r u) * test A p a b (.inl u) (.inl v) = 0 := by
  obtain ⟨f,hf,eq⟩ := D.extension p l
  have bal := A.pair_balanced (quad_mem A.x (.inr a) (.inr b))
  have k := bal.zero f hf (.inl (.inr p)) (.inl v)
  simp_rw [fun i => bal.swap i (.inl (.inr p)) (.inl v)] at k
  change ∑ i, f i * test A p a b i (.inl v) = 0 at k
  rw [Fintype.sum_sum_type] at k
  simp only [q.high,mul_zero,sum_const_zero,add_zero] at k
  apply Eq.trans _ k
  refine sum_congr rfl fun u _ => ?_
  by_cases ok : allowed (.inr p) u v
  · rw [eq u v ok]
  rw [q.supp u v ok,mul_zero,mul_zero]

variable [FiniteDimensional ℝ E]

include D in
theorem match_center (p : Fan.P g) (a b : H) (q : TestPair A p a b)
    {z : Cube (W g)} (e : Equilibrium r z) :
    ∃ c, ∀ u v, extend z (.inl (.inr p)) u v = c * test A p a b u v := by
  obtain ⟨t,pt,ne⟩ := q.anchor
  let c := z (.inr p) (i t) (j t) / test A p a b (.inl (i t)) (.inl (j t))
  let m : W g → W g → ℝ := fun u v => c * test A p a b (.inl u) (.inl v)
  have eq : z (.inr p) = m := by
    apply center_unique r p _ _ (e.turn _) _ _ _ _ _ t pt (div_mul_cancel₀ _ ne).symm
    · intro u v
      exact congrArg (c * ·) (test_sym _ _ _ _ _ _)
    · exact fun u v n => Classical.byContradiction fun nz => n (e.support _ _ _ nz)
    · exact fun u v n => by simp [m,q.supp u v n]
    · intro f v
      simp_rw [fun u => e.swap (.inr p) u v]
      exact e.balance f _ _
    · intro f v
      simp only [m,← mul_left_comm c (f _),← mul_sum,test_balance D p a b q,mul_zero]
  refine ⟨c,fun u v => ?_⟩
  cases u with
  | inr d => simp [extend,q.high]
  | inl u =>
    cases v with
    | inl v => exact congrFun (congrFun eq u) v
    | inr d => rw [test_sym,q.high,mul_zero]; rfl

include D in
theorem triples_of_geometry : AllTriples r := by
  apply triples_of_equilibrium
  intro z e t
  have b : A.Balanced (extend z) := by
    refine ⟨extend_swap _ e.swap,extend_turn _ e.turn,fun f hf => ?_⟩
    obtain ⟨a,ha⟩ := D.restriction f hf
    exact extend_balance r e f a ha
  have sup : A.supported univ (extend z) := by
    rintro (u|u) (v|v) (d|d) nz <;> try exact (nz rfl).elim
    obtain ⟨l,hu,hv,hd⟩ := e.support u v d nz
    obtain ⟨s,hs⟩ := D.cover l
    exact ⟨s,mem_univ _,hs _ hu,hs _ hv,hs _ hd⟩
  have pr : Shell.Primitive h (extend z) :=
    extend_balance r e h (r.form ⊥) (fun v => (D.height v).trans (height r v).symm)
  have link := Classical.choice (D.links (Fan.left g t.2.val))
  refine A.vanish_vertex D.unit D.pos b sup pr ?_ _ link (.inl (j t)) (.inl (k t))
  rintro ((v|p)|q)
  · exact Or.inl (D.links v)
  · obtain ⟨a,b,q⟩ := D.centers p
    obtain ⟨c,hc⟩ := match_center D p a b q e
    exact Or.inr (Or.inl ⟨.inr a,.inr b,c,rfl,hc⟩)
  exact Or.inr (Or.inr fun _ _ => rfl)

include D in
theorem count_of_geometry : countRank g 3 ≤ 4 * countRank g 2 :=
  polygon_bound_of_triples r (triples_of_geometry D)

end SixFlags.Spokes
