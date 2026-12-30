import Six.Pressure
namespace Six
open Table
variable {α γ : Type} {x : Table α} {y : Table γ} {I N : ℕ}

structure Profile (x : Table α) (N I : ℕ) : Prop where
  small : x.D ≤ 240*N
  sides : 4*x.L ≤ I + 1504*N
  high : x.A ≤ 4*I + 2956*N
  marks : I ≤ x.K + 5840*N
  product : x.cross ≤ 4356*N

theorem profile (h : x.Laws N I) (d : x.D ≤ 240*N) : Profile x N I := by
  have a := h.count
  have b := h.shadow
  have c := h.euler
  have f := evaluate h
  have e := (pressure h).2
  have w := discard h d
  obtain ⟨m,n,_,k⟩ := costs h
  constructor <;> omega

/-- S counts edge–polygon–three-face–four-face chains.
T counts edge–four-face pairs. n is the total order of the cells. -/
structure Totals (x : Table α) (y : Table γ) (N I : ℕ) where
  left : x.Laws N I
  right : y.Laws N I
  simple : x.D ≤ 2*y.bad
  dualSimple : y.D ≤ 2*x.bad
  S : ℕ
  T : ℕ
  n : ℕ
  f0 : ℕ
  vertices : f0 ≤ N
  chain : S + 9*I = 3*x.A + 3*y.A + x.cross
  euler : 2*x.H + y.A ≤ 2*T + 2*x.L + 2*y.L + 4*f0
  lengths : 6*T ≤ S
  cells : 2*n + 2*x.A = 4*x.L + S

namespace Totals
variable (t : Totals x y N I)
include t
theorem one : Profile x N I :=
  profile t.left (t.simple.trans (Nat.mul_le_mul_left _ (pressure t.right).1) |>.trans
    (by omega))

theorem two : Profile y N I :=
  profile t.right (t.dualSimple.trans (Nat.mul_le_mul_left _ (pressure t.left).1) |>.trans
    (by omega))

theorem excess : t.S ≤ 6*t.T + 8880*N := by
  have h1 := t.euler
  have h2 := t.chain
  have h3 := t.left.euler
  have h4 := t.one.sides
  have h5 := t.two.sides
  have h6 := t.one.product
  have h7 := t.vertices
  omega

theorem triangles : 2*t.T ≤ 5*I + 7364*N := by
  have a := t.one.high
  have b := t.two.high
  have c := t.one.product
  have d := t.chain
  have e := t.lengths
  omega

theorem orders : t.n ≤ 4*I + 8842*N := by
  have a := t.one.high
  have b := t.two.high
  have c := t.one.product
  have d := t.chain
  have e := t.cells
  have f := t.one.sides
  omega
end Totals

/-- P marks are simple vertices. Q marks are edges reduced to a
matching. The fields count local events, with no asymptotic notation. -/
structure Defects (t : Totals x y N I) where
  sides : ℕ
  adjacent : ℕ
  erased : ℕ
  unmatched : ℕ
  emptyTri : ℕ
  missed : ℕ
  longFaces : sides + 24*t.T ≤ 4*t.S
  adjacency : adjacent ≤ 36*N
  matching : erased ≤ 72*N
  ends : unmatched + x.K + 3*y.K = t.n + 2*erased
  marks : emptyTri + missed + 2*x.K + 3*y.K ≤
    2*t.T + 2*erased + sides + 6*adjacent

namespace Defects
variable {t : Totals x y N I} (b : Defects t)
def total := b.sides + b.adjacent + b.erased + b.unmatched + b.emptyTri + b.missed

theorem sum_bound : b.total ≤ 150000*N := by
  have s := b.longFaces
  have a := b.adjacency
  have e := b.matching
  have v := b.ends
  have w := b.marks
  have j := t.excess
  have l := t.triangles
  have n := t.orders
  have p := t.one.marks
  have q := t.two.marks
  unfold total
  omega
end Defects
end Six
