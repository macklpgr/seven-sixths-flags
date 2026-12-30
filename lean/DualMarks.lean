import Planar
/-! Two applications of the selective tree estimate on a dual three-face. -/
noncomputable section
open scoped Classical
open Finset Module Kalai SixFlags.Sweep
open Barany (mids mid_iff transpose)
namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 8} (r : g.Realization E) {T : L}

def badFacets (z : Submodule ℝ E) (T : L) :=
  (under g 3 T).filter (fun b => ¬ z ≤ plane r b)

include r
theorem dualMarks (ht : g.rk T = 4) (M : Finset L) (ms : M ⊆ under g 3 T)
    (F : Finset L) (i k : ℕ) (fi : F ⊆ under g i T)
    (cost : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → (F.filter (fun b => b ≤ x ∧ b ≤ y)).card ≤ k) :
    ∑ b ∈ F, ((M.filter (b ≤ ·)).card - 1) ≤ 3*k*M.card := by
  have e : g.dual.rk (OrderDual.toDual T) = 4 := by change 8 - g.rk T = 4; omega
  apply selective r.dual (OrderDual.toDual T) ⊤ (show Finset Lᵒᵈ from M)
    (show Finset Lᵒᵈ from F) k le_top _ _ _ cost
  · rw [finrank_top,r.dual.dim,e]
  · intro x hx
    obtain ⟨rx,xt⟩ := mem_under.mp (ms hx)
    change g.rk (OrderDual.ofDual x) = 3 at rx
    refine ⟨show OrderDual.ofDual x < T from xt.lt_of_ne (fun q => by exact (by decide : (4 : ℕ) ≠ 3) (ht.symm.trans ((congrArg g.rk q).symm.trans rx))),?_,le_top⟩
    rw [e]
    change 8 - g.rk (OrderDual.ofDual x) = _
    omega
  · exact fun _ h => (mem_under.mp (fi h)).2

theorem edgeLimit (ht : g.rk T = 4) (M : Finset L) (ms : M ⊆ under g 3 T)
    (F : Finset L) (fs : F ⊆ under g 2 T) (both : ∀ e ∈ F, mids e T ⊆ M) :
    F.card ≤ 3*M.card := by
  have cost (x) (hx : x ∈ M) (y) (hy : y ∈ M) (ne : x ≠ y) :
      (F.filter (fun b => b ≤ x ∧ b ≤ y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ax,ay⟩ := mem_filter.mp ha
    obtain ⟨hb,bx,by'⟩ := mem_filter.mp hb
    by_contra n
    exact ne (unique_mid (g:=g) (k:=2) (mem_under.mp (ms hx)).1 (mem_under.mp (ms hy)).1
      (mem_under.mp (fs ha)).1 (mem_under.mp (fs hb)).1 ax ay bx by' n)
  have q := dualMarks r ht M ms F 2 1 fs cost
  have l (e) (he : e ∈ F) : 1 ≤ (M.filter (e ≤ ·)).card - 1 := by
    obtain ⟨re,et⟩ := mem_under.mp (fs he)
    have s : mids e T ⊆ M.filter (e ≤ ·) :=
      fun _ h => mem_filter.mpr ⟨both e he h,(mid_iff.mp h).1.le⟩
    have := card_le_card s
    rw [diamondCount (g:=g) et (by omega)] at this
    omega
  simpa using (sum_le_sum l).trans q

theorem threeFace (ht : g.rk T = 4) :
    (under g 2 T).card ≤ 3*(under g 3 T).card := by
  apply edgeLimit r ht _ Subset.rfl _ Subset.rfl
  intro e he b hb
  obtain ⟨eb,bt⟩ := mid_iff.mp hb
  have := g.strict eb
  have := g.strict bt
  have := (mem_under.mp he).1
  exact mem_under.mpr ⟨by omega,bt.le⟩

theorem lengths (ht : g.rk T = 4) :
    ∑ b ∈ under g 3 T, (under g 2 b).card ≤ 6*(under g 3 T).card := by
  have e := transpose (under g 2 T) (under g 3 T) (· ≤ ·)
  have left (a) (ha : a ∈ under g 2 T) :
      ((under g 3 T).filter (a ≤ ·)).card = 2 := by
    obtain ⟨ra,at'⟩ := mem_under.mp ha
    rw [middle (by rw [ra]) ht]
    exact diamondCount (g:=g) at' (by omega)
  have right (b) (hb : b ∈ under g 3 T) :
      ((under g 2 T).filter (· ≤ b)).card = (under g 2 b).card := by
    apply congrArg Finset.card
    ext a
    simp only [mem_filter,mem_under]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (mem_under.mp hb).2⟩,h.2⟩⟩
  rw [sum_congr rfl left,sum_congr rfl right,sum_const,smul_eq_mul] at e
  have := threeFace r ht
  omega

theorem vertexMarks (ht : g.rk T = 4) (M : Finset L) (ms : M ⊆ under g 3 T) :
    ∑ v ∈ under g 1 T, ((M.filter (v ≤ ·)).card - 1) ≤ 6*M.card := by
  apply dualMarks r ht M ms _ 1 2 Subset.rfl
  intro x hx y hy ne
  have s : (under g 1 T).filter (fun v => v ≤ x ∧ v ≤ y) ⊆ under g 1 (x ⊓ y) := by
    intro v hv
    obtain ⟨hv,vx,vy⟩ := mem_filter.mp hv
    exact mem_under.mpr ⟨(mem_under.mp hv).1,le_inf vx vy⟩
  apply (card_le_card s).trans
  have rx := (mem_under.mp (ms hx)).1
  have ry := (mem_under.mp (ms hy)).1
  have l := g.strict (show x ⊓ y < x from inf_le_left.lt_of_not_ge
    (fun e => ne (g.eq_rank (e.trans inf_le_right) (rx.trans ry.symm))))
  by_cases h : g.rk (x ⊓ y) = 2
  · exact (endsCount h).le
  have u : under g 1 (x ⊓ y) ⊆ {x ⊓ y} := by
    intro v hv
    obtain ⟨rv,vxy⟩ := mem_under.mp hv
    have := g.strict.monotone vxy
    exact mem_singleton.mpr (g.eq_rank vxy (by omega))
  exact (card_le_card u).trans (by simp)

end Seven
