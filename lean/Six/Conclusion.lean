import Six.Weak

/-!
# From the vertex links to the polygon count

Changing the order of the ray labels preserves the chambers, the
restricted quadratic form and its negative index. For the count we
place vertices and polygon centers first. Every old vertex is incident
to a triangle and hence has a nonempty star.
-/
noncomputable section
open scoped Classical
open Module Kalai
namespace SixFlags
open Trace Chambers Spokes

namespace Trace.Shell
variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]
  {A : Shell I M} {h : I → ℝ}

/-- Transport the existing link data, including its positive direction,
without changing the local matrix or its index set. -/
def Link.relabel (e : J ≃ I) (i : J) (D : A.Link h (e i)) :
    (A.relabel e).Link (h ∘ e) i where
  J := D.J
  finite := D.finite
  U := D.U
  T := D.T
  matrix := D.matrix
  lift := D.lift
  linear := by
    intro u hu
    obtain ⟨f,hf⟩ := D.linear u hu
    refine ⟨f ∘ e,?_⟩
    rw [A.eval_relabel]
    exact hf
  mult := by
    intro v
    obtain ⟨f,hf⟩ := D.mult v
    refine ⟨f ∘ e,?_⟩
    rw [A.eval_relabel,A.eval_relabel]
    exact hf
  gram := D.gram
  prim := D.prim
  index := D.index

end Trace.Shell

theorem vertex_active {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {g : Grading L 6} {E : Type} [AddCommGroup E] [Module ℝ E]
    {r : g.Realization E} {A : Shell L (Chamber g)} (V : Valid r A) (v : Fan.V g) :
    Nonempty (A.Star v.val) := by
  obtain ⟨t,mem⟩ := covered (.inl v : W g)
  obtain ⟨s,rfl⟩ := Spokes.above t
  exact ⟨⟨s,(V.actual.low s (.inl v)).mpr mem⟩⟩

theorem polygon_of_links
    (links : ∀ {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
      {g : Grading L 6} {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
      (r : g.Realization E) (A : Shell L (Chamber g)) (_ : Valid r A)
      (h : L → ℝ) (q : Chamber g → Dual ℝ E), Coarse r h q →
      ∀ v : L, g.rk v = 1 → Nonempty (A.Star v) → Nonempty (A.Link h v)) :
    PolygonInequality := by
  intro L _ _ _ g E _ _ _ r
  obtain ⟨A,V⟩ := valid_exists r
  obtain ⟨h,q,coarse,hp,hl⟩ := coarse_exists r
  apply count_of_geometry (r := r) (A := A.relabel (labels g)) (h := h ∘ labels g)
  apply V.actual.geometry (A.unit_relabel (labels g) V.unit) hp hl
  intro v
  obtain ⟨D⟩ := links r A V h q coarse v.val v.property (vertex_active V v)
  exact ⟨Trace.Shell.Link.relabel (A := A) (h := h) (labels g) (.inl (.inl v)) D⟩

end SixFlags
