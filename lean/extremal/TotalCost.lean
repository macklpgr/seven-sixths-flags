import Six.Zero
import extremal.Penalties

/-! Total cost of cells in a rank-seven realization. Only the two
five-dimensional shadow inequalities enter as extra hypotheses. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem laws_of_shadow (r : g.Realization E)
    (s : (polyTable g).H ≤ 4*(polyTable g).L) :
    (polyTable g).Laws (Fintype.card L - 1) (f23 g) :=
  ⟨table_count g, table_rows (euler_above r), table_incidence g,
    table_euler_bounds (euler_below r) le_rfl, by have := table_count g; omega, table_long r, table_marked r⟩

omit [Fintype L] in
theorem dual_dual_grading (g : Grading L 7) : g.dual.dual = g := by
  have h : g.dual.dual.rk = g.rk := by
    funext x
    exact Nat.sub_sub_self (g.le_rank x)
  generalize g.dual.dual = q at *
  cases g
  cases q
  simp only at h
  cases h
  rfl

def totals_of_shadow (r : g.Realization E)
    (s : (polyTable g).H ≤ 4*(polyTable g).L)
    (p : (polyTable g.dual).H ≤ 4*(polyTable g.dual).L) :
    Six.Totals (polyTable g) (polyTable g.dual) (Fintype.card L - 1) (f23 g) := by
  have right := laws_of_shadow r.dual p
  rw [dual_incidence] at right
  have t := table_simple (euler_above r.dual)
  rw [dual_dual_grading] at t
  exact (census (fun h => interval_euler r h) (euler_above r)).totals
    (laws_of_shadow r s) right (table_simple (euler_above r)) t

/-- Nonnegativity of the two local differences permits exact cancellation
before summation, with no truncated subtraction in the resulting identity. -/
theorem cost_eq {e h : L} (re : g.rk e = 2) (rh : g.rk h = 6) :
    cost g e h + 3*numP g e h + 4*numQ g e h =
      (slice g e 5 h).card + (slice g e 3 h).card +
      9*delta g e h + 7*adj g e h + 6*excessQ g e h := by
  have c := cover_bound re h
  have m := mark_bound re rh
  unfold cost waste uncovered
  omega

theorem total_cost_eq (g : Grading L 7) :
    allCells g (cost g) + 3*allCells g (numP g) + 4*allCells g (numQ g) =
      allCells g (fun e h => (slice g e 5 h).card) +
      allCells g (fun e h => (slice g e 3 h).card) +
      9*allCells g (delta g) + 7*allCells g (adj g) + 6*allCells g (excessQ g) := by
  simp only [allCells, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ he => sum_congr rfl fun _ hh =>
    cost_eq (level_iff.mp he) (up_iff.mp hh).1

theorem total_cost_sharp (r : g.Realization E)
    (s : (polyTable g).H ≤ 4*(polyTable g).L)
    (p : (polyTable g.dual).H ≤ 4*(polyTable g.dual).L) :
    allCells g (cost g) ≤ 149370 * (Fintype.card L - 1) := by
  let t := totals_of_shadow r s p
  let N := Fintype.card L - 1
  have f : 2*mass g 2 5 ≤ 5*f23 g + 7364*N := t.triangles
  have n : orders g ≤ 4*f23 g + 8842*N := t.orders
  have x : weight g ≤ 6*mass g 2 5 + 8880*N := t.excess
  have d : allCells g (delta g) ≤ 8880*N := by have := totalDelta g; omega
  have a : allCells g (adj g) ≤ 36*N := total_adj r
  have q : allCells g (excessQ g) ≤ 72*N := total_excessQ r
  have left := t.one.marks
  have right := t.two.marks
  have z := total_cost_eq g
  rw [totalFaces,totalVertices,totalP (euler_above r)] at z
  have b := totalQ (euler_above r.dual)
  omega

theorem total_cost (r : g.Realization E)
    (s : (polyTable g).H ≤ 4*(polyTable g).L)
    (p : (polyTable g.dual).H ≤ 4*(polyTable g.dual).L) :
    allCells g (cost g) ≤ 150000 * (Fintype.card L - 1) := by
  exact (total_cost_sharp r s p).trans (Nat.mul_le_mul_right _ (by decide))

end SixFlags.Local
