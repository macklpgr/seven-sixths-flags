import Six.Conclusion
import Six.Index

/-! # The polygon inequality and the six-dimensional flag bound -/
open Module Kalai
namespace SixFlags

theorem polygon_inequality : PolygonInequality := by
  apply polygon_of_links
  intro L _ _ _ g E _ _ _ r A V h q coarse v hv active
  exact V.link coarse v hv active

/-- The number of polygons in a real five-polytope is at most four times its edge count. -/
theorem five_polygons : FivePolygons :=
  five_polygons_of_lattice polygon_inequality

open Kalai.Hull in
theorem six_of_five_polygons
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) :
    Nat.card (ProperFlags P 6) ≤ 10^17 * ordinaryCount P :=
  six_of_configuration (Cubic.configuration_iff.mpr five_polygons) poly dim

end SixFlags
