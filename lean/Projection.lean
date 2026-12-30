import Main

/-! Projection along a line recovered from the intersection of two face spans.
The quotient configuration omits zero images. The lift of each face still
includes every collapsed generator, even for the bottom face. -/

noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module

namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {g : Grading L 8} (r : g.Realization E) (z : Submodule ℝ E)

/-- The full lifts of the faces of a six-dimensional projection. -/
structure Projection where
  Q : Type
  V : Type
  [lat : Lattice Q]
  [bnd : BoundedOrder Q]
  [finite : Fintype Q]
  [add : AddCommGroup V]
  [mod : Module ℝ V]
  [fin : FiniteDimensional ℝ V]
  grading : Grading Q 7
  real : grading.Realization V
  lift : Q ↪o L
  rank (x : Q) : g.rk (lift x) = grading.rk x + if z ≤ plane r (lift x) then 1 else 0
  descend (x : L) (h : z ≤ plane r x) : ∃ y, lift y = x
  size : Fintype.card Q - 1 ≤ Fintype.card L - 1

attribute [instance] Projection.lat Projection.bnd Projection.finite Projection.add
  Projection.mod Projection.fin

end Seven
