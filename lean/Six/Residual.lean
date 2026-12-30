import Six.Polygon
/-! A direct unconditional estimate in terms of the two excess counts.
The estimate covers arbitrary realizations. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {e h t z r x y : L}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def need (g : Grading L 7) : ℕ :=
  (polyTable g).faces.card + ((polyTable g).H - 4*(polyTable g).L + 5)/6

def budget (g : Grading L 7) : ℕ :=
  max (Fintype.card L - 1) (max (need g) (need g.dual))

theorem laws_of_need (r : g.Realization E) {n : ℕ} (hn : Fintype.card L - 1 ≤ n)
    (w : need g ≤ n) : (polyTable g).Laws n (f23 g) :=
  ⟨(table_count g).trans hn,table_rows (euler_above r),table_incidence g,
    table_euler_bounds (euler_below r) hn,by unfold need at w; omega,table_long r,table_marked r⟩

def totals_of_need (r : g.Realization E) {n : ℕ} (hn : Fintype.card L - 1 ≤ n)
    (w : need g ≤ n) (d : need g.dual ≤ n) :
    Six.Totals (polyTable g) (polyTable g.dual) n (f23 g) := by
  have right := laws_of_need r.dual hn d
  rw [dual_incidence] at right
  have t := table_simple (euler_above r.dual)
  rw [dual_dual_grading] at t
  exact ⟨laws_of_need r hn w,right,table_simple (euler_above r),t,
    weight g,mass g 2 5,orders g,(level g 1).card,(level_count g (by decide)).trans hn,
    chain_eq g,mass_euler (fun l => interval_euler r l),lengths_eq g,cells_eq (euler_above r)⟩

theorem cost_of_need (r : g.Realization E) {n : ℕ} (hn : Fintype.card L - 1 ≤ n)
    (w : need g ≤ n) (p : need g.dual ≤ n) :
    allCells g (cost g) ≤ 149370 * n := by
  let t := totals_of_need r hn w p
  have f : 2*mass g 2 5 ≤ 5*f23 g + 7364*n := t.triangles
  have v : orders g ≤ 4*f23 g + 8842*n := t.orders
  have x : weight g ≤ 6*mass g 2 5 + 8880*n := t.excess
  have d : allCells g (delta g) ≤ 8880*n := by have := totalDelta g; omega
  have a : allCells g (adj g) ≤ 36*n := (total_adj r).trans (Nat.mul_le_mul_left _ hn)
  have q : allCells g (excessQ g) ≤ 72*n := (total_excessQ r).trans (Nat.mul_le_mul_left _ hn)
  have left := t.one.marks
  have right := t.two.marks
  have z := total_cost_eq g
  rw [totalFaces,totalVertices,totalP (euler_above r)] at z
  have b := totalQ (euler_above r.dual)
  omega

theorem flags_of_need (r : g.Realization E) {n : ℕ} (hn : Fintype.card L - 1 ≤ n)
    (w : need g ≤ n) (p : need g.dual ≤ n) : g.flags ≤ Six.constant * n := by
  have a := local_flag_bound g
  have b := either_exceptional_flags r (exceptional_size r) (exceptional_size r.dual)
  have c := cost_of_need r hn w p
  have d := cost_of_need r.dual hn p (by rw [dual_dual_grading]; exact w)
  unfold Six.constant
  omega

theorem residual (r : g.Realization E) : g.flags ≤ Six.constant * budget g :=
  flags_of_need r (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end SixFlags.Local
