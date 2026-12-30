import Six.Channels
import extremal.Triangulate
import Six.Local.SixCombine

noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Fan
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] (u : Grading L 6)

def carrier : E u → L
  | .inl _ => ⊤
  | .inr d => d.1.val

omit [Fintype L] in
theorem inside (r : E u) (x : V u)
    (hx : ∃ t, (e u t = r ∧ k u t = x) ∨ (f u t = r ∧ i u t = x) ∨
      (h u t = r ∧ j u t = x)) : x.val ≤ carrier u r := by
  cases r with
  | inl a => exact le_top
  | inr d => exact diag_opp u d x hx

def frame : Cubic.Frame u where
  I := E u
  T := T u
  finiteI := inferInstance
  finiteT := inferInstance
  a r := (a u r).val
  b r := (b u r).val
  parent := carrier u
  left r := by cases r with
    | inl _ => exact le_top
    | inr d => exact (diag_end u d).1
  right r := by cases r with
    | inl _ => exact le_top
    | inr d => exact (diag_end u d).2
  low r := (a u r).property
  high r := (b u r).property
  ne r l := ne u r (Subtype.ext l)
  i t := (i u t).val
  j t := (j u t).val
  k t := (k u t).val
  e := e u
  f := f u
  d := h u
  le1 t := inside u _ _ ⟨t,.inl ⟨rfl,rfl⟩⟩
  le2 t := inside u _ _ ⟨t,.inr (.inl ⟨rfl,rfl⟩)⟩
  le3 t := inside u _ _ ⟨t,.inr (.inr ⟨rfl,rfl⟩)⟩
  ends t := by simpa only [Subtype.ext_iff] using corners u t

theorem frame_rank {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (r : u.Realization W) (c : (frame u).coeffs r) :
    Fintype.card (T u) ≤ 4 * countRank u 2 + Fintype.card (D u) := by
  rw [← columns]
  apply ((frame u).readout_rank r ((frame u).onto r c)).trans
  apply le_of_eq
  refine sum_congr rfl ?_
  intro j _
  change u.rk (carrier u j) - 2 = width u j
  cases j with
  | inl r => rw [carrier,u.top]; rfl
  | inr d => rw [carrier,d.1.property]; rfl

end SixFlags.Fan

namespace SixFlags
/-- Coefficient form of the required degree-three surjectivity on the
polygonal skeleton. This is the residual external geometric statement. -/
def CubicSurjectivity : Prop :=
  ∀ {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
    {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (r : g.Realization W), (Fan.frame g).coeffs r

theorem polygons_of_cubics (hl : CubicSurjectivity) : PolygonInequality := by
  intro L _ _ _ g W _ _ _ r
  have c := Fan.frame_rank g r (hl r)
  rw [Fan.triangles] at c
  exact Nat.le_of_add_le_add_right c

open Kalai.Hull in
theorem six_of_cubics (hl : CubicSurjectivity)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) :
    Nat.card (ProperFlags P 6) ≤ 8978450801040000000 * ordinaryCount P :=
  six_of_five (polygons_of_cubics hl) poly dim

end SixFlags
