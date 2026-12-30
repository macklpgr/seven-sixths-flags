import Six.Balance

noncomputable section
namespace SixFlags
/-- The remaining aggregate inputs from Sections 5 and 6. -/
structure Census {α γ : Type} (x : Six.Table α) (y : Six.Table γ) (N I : ℕ) where
  S : ℕ
  T : ℕ
  n : ℕ
  f0 : ℕ
  vertices : f0 ≤ N
  chain : S + 9*I = 3*x.A + 3*y.A + x.cross
  euler : 2*x.H + y.A ≤ 2*T + 2*x.L + 2*y.L + 4*f0
  lengths : 6*T ≤ S
  cells : 2*n + 2*x.A = 4*x.L + S

def Census.totals {α γ : Type} {x : Six.Table α} {y : Six.Table γ} {N I : ℕ}
    (c : Census x y N I) (l : x.Laws N I) (r : y.Laws N I)
    (s : x.D ≤ 2*y.bad) (d : y.D ≤ 2*x.bad) : Six.Totals x y N I :=
  ⟨l,r,s,d,c.S,c.T,c.n,c.f0,c.vertices,c.chain,c.euler,c.lengths,c.cells⟩

end SixFlags

def Six.constant : ℕ := 8978450801040000000
