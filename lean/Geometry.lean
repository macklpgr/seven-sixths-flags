import extremal.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independence in a two-dimensional quotient and endpoint decoding. -/
noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module

namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {g : Grading L d} (r : g.Realization E)

omit [FiniteDimensional ℝ E] in
theorem reflect {x y : L} (h : plane r x ≤ plane r y) : x ≤ y :=
  (r.zero x y).mp (LinearMap.mem_ker.mp (plane_zero r le_rfl (h (on_plane r le_rfl))))

theorem peer {x y : L} (h : g.rk x = g.rk y) (n : x ≠ y) :
    ¬ x ≤ y := fun l => n (g.eq_rank l h)

theorem three {x y z : L} {S W : Submodule ℝ E}
    (hx : r.vec x ∈ W) (hy : r.vec y ∈ W) (hz : r.vec z ∈ W)
    (fx : S ≤ LinearMap.ker (r.form x)) (fy : S ≤ LinearMap.ker (r.form y))
    (fz : S ≤ LinearMap.ker (r.form z))
    (s : S ≤ W) (xy : g.rk x = g.rk y) (xz : g.rk x = g.rk z)
    (p : x ≠ y) (q : x ≠ z) (u : y ≠ z) :
    finrank ℝ S + 3 ≤ finrank ℝ W := by
  have hxy := pos r (peer xy p)
  have hyx := pos r (peer xy.symm p.symm)
  have hxz := pos r (peer xz q)
  have hzx := pos r (peer xz.symm q.symm)
  have hyz := pos r (peer (xy.symm.trans xz) u)
  have hzy := pos r (peer (xz.symm.trans xy) u.symm)
  let A := W ⊓ LinearMap.ker (r.form x)
  let B := A ⊓ LinearMap.ker (r.form y)
  have ha : A < W := inf_le_left.lt_of_not_ge (fun h =>
    hyx.ne' (LinearMap.mem_ker.mp (h hy).2))
  have hb : B < A := inf_le_left.lt_of_not_ge (fun h =>
    hxy.ne' (LinearMap.mem_ker.mp (h ⟨hx, LinearMap.mem_ker.mpr ((r.zero x x).mpr le_rfl)⟩).2))
  let v := (r.form x (r.vec z) * r.form y (r.vec x)) • r.vec y +
           (r.form y (r.vec z) * r.form x (r.vec y)) • r.vec x -
           (r.form x (r.vec y) * r.form y (r.vec x)) • r.vec z
  have hv : v ∈ B := by
    refine ⟨⟨sub_mem (add_mem (smul_mem W _ hy) (smul_mem W _ hx)) (smul_mem W _ hz),
             LinearMap.mem_ker.mpr ?_⟩, LinearMap.mem_ker.mpr ?_⟩
    · simp only [v,map_sub,map_add,map_smul,smul_eq_mul,(r.zero x x).mpr le_rfl]
      ring
    · simp only [v,map_sub,map_add,map_smul,smul_eq_mul,(r.zero y y).mpr le_rfl]
      ring
  have hv' : 0 < r.form z v := by
    simp only [v,map_sub,map_add,map_smul,smul_eq_mul,(r.zero z z).mpr le_rfl,mul_zero,sub_zero]
    exact add_pos (mul_pos (mul_pos hzx hxy) hyz) (mul_pos (mul_pos hzy hyx) hxz)
  have hc : S < B := (le_inf (le_inf s fx) fy).lt_of_not_ge (fun h =>
    hv'.ne' (LinearMap.mem_ker.mp (fz (h hv))))
  have := finrank_lt_finrank_of_lt ha
  have := finrank_lt_finrank_of_lt hb
  have := finrank_lt_finrank_of_lt hc
  omega

theorem atMostTwo (s : Finset L) (S W : Submodule ℝ E)
    (sw : S ≤ W) (dim : finrank ℝ W ≤ finrank ℝ S + 2)
    (k : ℕ) (rk : ∀ x ∈ s, g.rk x = k)
    (vec : ∀ x ∈ s, r.vec x ∈ W)
    (form : ∀ x ∈ s, S ≤ LinearMap.ker (r.form x)) :
    s.card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,hx,y,hy,z,hz,p,q,u⟩ := two_lt_card.mp bad
  have := three r (vec x hx) (vec y hy) (vec z hz) (form x hx) (form y hy) (form z hz)
    sw ((rk x hx).trans (rk y hy).symm) ((rk x hx).trans (rk z hz).symm) p q u
  omega

omit [FiniteDimensional ℝ E] in
theorem strict_span {x y : L} (h : g.rk x = g.rk y) (n : x ≠ y) :
    plane r x < plane r x ⊔ plane r y :=
  le_sup_left.lt_of_not_ge (fun f => peer h.symm n.symm (reflect r (le_sup_right.trans f)))

theorem step_rank {x y b : L} {k : ℕ}
    (rx : g.rk x = k+1) (ry : g.rk y = k+1) (rb : g.rk b = k)
    (bx : b ≤ x) (by' : b ≤ y) (n : x ≠ y) :
    finrank ℝ (plane r x ⊔ plane r y : Submodule ℝ E) = k+2 := by
  have h := finrank_lt_finrank_of_lt (strict_span r (rx.trans ry.symm) n)
  have a := finrank_mono (le_inf (plane_le r bx) (plane_le r by'))
  have c := finrank_sup_add_finrank_inf_eq (plane r x) (plane r y)
  rw [plane_rank,rx] at h
  rw [plane_rank,rb] at a
  rw [plane_rank,plane_rank,rx,ry] at c
  omega

theorem span_two {x a b : L} {k : ℕ}
    (rx : g.rk x = k+1) (ra : g.rk a = k) (rb : g.rk b = k)
    (ax : a ≤ x) (bx : b ≤ x) (n : a ≠ b) :
    plane r a ⊔ plane r b = plane r x := by
  refine eq_of_le_of_finrank_le (sup_le (plane_le r ax) (plane_le r bx)) ?_
  have h := finrank_lt_finrank_of_lt (strict_span r (ra.trans rb.symm) n)
  rw [plane_rank,ra] at h
  rw [plane_rank,rx]
  omega

end Seven
