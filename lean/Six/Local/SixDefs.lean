import extremal.SixRows
/-! Defect-free cells on actual intervals. -/
noncomputable section
open scoped Classical
open Finset Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}

def slice (g : Grading L 7) (a : L) (i : ℕ) (b : L) : Finset L :=
  univ.filter (fun x => g.rk x = i ∧ a ≤ x ∧ x ≤ b)

@[simp] lemma mem {a b x : L} {i : ℕ} :
    x ∈ slice g a i b ↔ g.rk x = i ∧ a ≤ x ∧ x ≤ b := by simp [slice]

def P (g : Grading L 7) (x : L) : Prop := 3 < p g x ∧ d g x = 4
def Q (g : Grading L 7) (x : L) : Prop := 3 < q g x ∧ (below g 3 x).card = 4

def cut (g : Grading L 7) (e z : L) : Prop :=
  ((slice g e 4 z).filter (Q g)).Nonempty

/-- Conditions from vanishing s, a, r, u, y, z in the interval [e,h].
Marks are taken before deletion. Both endpoints are actual lattice elements. -/
structure Exact (g : Grading L 7) (e h : L) : Prop where
  euler : (slice g e 3 h).card + (slice g e 5 h).card = (slice g e 4 h).card + 2
  tri : ∀ z ∈ slice g e 5 h, (slice g e 4 z).card = 3
  independent : ∀ r ∈ slice g e 4 h, ((slice g e 3 r).filter (P g)).card ≤ 1
  perfect : ∀ t ∈ slice g e 3 h, ¬P g t → ((slice g t 4 h).filter (Q g)).card = 1
  covered : ∀ z ∈ slice g e 5 h, ((slice g e 3 z).filter (P g)).Nonempty ∨ cut g e z
  opposite : ∀ t ∈ slice g e 3 h, P g t → ∃ z ∈ slice g t 5 h, cut g e z

end SixFlags.Local
