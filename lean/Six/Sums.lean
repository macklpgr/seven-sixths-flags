import Six.Census
import Six.Local.SixDefs
import extremal.Sweep
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}

def adj (g : Grading L 7) (e h : L) :=
  ∑ b ∈ slice g e 4 h, (((slice g e 3 b).filter (P g)).card - 1)

def excessQ (g : Grading L 7) (e h : L) :=
  ∑ t ∈ slice g e 3 h, (((slice g t 4 h).filter (Q g)).card - 1)

theorem triple (g : Grading L 7) (i j k : ℕ) (w : L → L → L → ℕ) :
    (∑ e ∈ level g i, ∑ h ∈ above g k e, ∑ b ∈ slice g e j h, w e b h) =
    ∑ b ∈ level g j, ∑ e ∈ below g i b, ∑ h ∈ above g k b, w e b h := by
  rw [← turn g i j (fun e b => ∑ h ∈ above g k b, w e b h)]
  apply sum_congr rfl
  intro e _
  have eq (h) : slice g e j h = (above g j e).filter fun b => b ≤ h := by
    ext; simp [and_assoc]
  simp only [eq,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [← sum_filter]
  have q : (above g k e).filter (fun h => b ≤ h) = above g k b := by
    ext h
    simp only [mem_filter,up_iff]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,(up_iff.mp hb).2.trans t.2⟩,t.2⟩⟩
  rw [q]

theorem switch (g : Grading L 7) (e h : L) (i j : ℕ) (w : L → L → ℕ) :
    (∑ t ∈ slice g e i h, ∑ z ∈ slice g t j h, w t z) =
    ∑ z ∈ slice g e j h, ∑ t ∈ slice g e i z, w t z := by
  have l (t) (ht : t ∈ slice g e i h) :
      slice g t j h = (slice g e j h).filter (fun z => t ≤ z) := by
    ext z
    simp only [mem_filter,mem]
    exact ⟨fun a => ⟨⟨a.1,(mem.mp ht).2.1.trans a.2.1,a.2.2⟩,a.2.1⟩,
      fun a => ⟨a.1.1,a.2,a.1.2.2⟩⟩
  have r (z) (hz : z ∈ slice g e j h) :
      slice g e i z = (slice g e i h).filter (fun t => t ≤ z) := by
    ext t
    simp only [mem_filter,mem]
    exact ⟨fun a => ⟨⟨a.1,a.2.1,a.2.2.trans (mem.mp hz).2.2⟩,a.2.2⟩,
      fun a => ⟨a.1.1,a.1.2.1,a.2⟩⟩
  simp only [sum_congr rfl (fun t ht => congrArg (fun s => ∑ z ∈ s, w t z) (l t ht)),
    sum_congr rfl (fun z hz => congrArg (fun s => ∑ t ∈ s, w t z) (r z hz)),sum_filter]
  rw [sum_comm]
