import Kalai.RealSupport

/-! The half-space test for every interval of a rank-sized nonnegative
realization. Its proof only requires linear algebra and diamond exchanges. -/
noncomputable section
open scoped Classical
open Finset Module Submodule Kalai

namespace SixFlags.Sweep
variable {L : Type} [Lattice L] [BoundedOrder L] {m : ℕ} {g : Grading L m}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (r : g.Realization E)

def plane (a : L) := span ℝ (r.vec '' Set.Iic a)

omit [FiniteDimensional ℝ E] in
theorem on_plane {i a : L} (hi : i ≤ a) : r.vec i ∈ plane r a :=
  subset_span (Set.mem_image_of_mem _ hi)

omit [FiniteDimensional ℝ E] in
theorem plane_le {a b : L} (hab : a ≤ b) : plane r a ≤ plane r b :=
  span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hab))

omit [FiniteDimensional ℝ E] in
theorem plane_zero {a b : L} (hab : a ≤ b) : plane r a ≤ LinearMap.ker (r.form b) := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact LinearMap.mem_ker.mpr ((r.zero _ _).mpr (le_trans hi hab))

omit [FiniteDimensional ℝ E] in
theorem pos {i a : L} (hi : ¬ i ≤ a) : 0 < r.form a (r.vec i) :=
  lt_of_le_of_ne (r.nn _ _) (Ne.symm (mt (r.zero _ _).mp hi))

omit [FiniteDimensional ℝ E] in
theorem plane_strict {a b : L} (h : a < b) : plane r a < plane r b := by
  apply (plane_le r h.le).lt_of_not_ge
  intro e
  exact h.not_ge ((r.zero _ _).mp (LinearMap.mem_ker.mp
    (plane_zero r le_rfl (e (on_plane r le_rfl)))))

theorem plane_lower (a : L) : g.rk a ≤ finrank ℝ (plane r a) := by
  by_cases h : a = ⊥
  · rw [h,g.bot]; exact Nat.zero_le _
  obtain ⟨b,_,ba,e⟩ := g.backStep (bot_lt_iff_ne_bot.mpr h)
  have := plane_lower b
  have := finrank_lt_finrank_of_lt (plane_strict r ba)
  omega
termination_by g.rk a
decreasing_by exact g.strict ba

theorem plane_upper (a : L) : finrank ℝ (plane r a) ≤ g.rk a := by
  by_cases h : a = ⊤
  · rw [h,g.top]; exact (Submodule.finrank_le _).trans_eq r.dim
  obtain ⟨b,ab,_,e⟩ := g.step (lt_top_iff_ne_top.mpr h)
  have := plane_upper b
  have := finrank_lt_finrank_of_lt (plane_strict r ab)
  omega
termination_by m - g.rk a
decreasing_by have := g.strict ab; have := g.le_rank b; omega

theorem plane_rank (a : L) : finrank ℝ (plane r a) = g.rk a :=
  le_antisymm (plane_upper r a) (plane_lower r a)

theorem hyperplane {c b : L} (cb : c ≤ b) (d : g.rk b = g.rk c + 1)
    (f : E →ₗ[ℝ] ℝ) (hc : plane r c ≤ LinearMap.ker f) (nz : f (r.vec b) ≠ 0) :
    plane r b ⊓ LinearMap.ker f = plane r c := by
  have l : plane r b ⊓ LinearMap.ker f < plane r b :=
    inf_le_left.lt_of_not_ge (fun h => nz (LinearMap.mem_ker.mp (h (on_plane r le_rfl)).2))
  symm
  apply (le_inf (plane_le r cb) hc).eq_of_not_lt
  intro he
  have h₁ := finrank_lt_finrank_of_lt he
  have h₂ := finrank_lt_finrank_of_lt l
  rw [plane_rank] at h₁ h₂
  omega

theorem line_ratio {c b : L} (cb : c ≤ b) (d : g.rk b = g.rk c + 1)
    (f w : E →ₗ[ℝ] ℝ) (hc : plane r c ≤ LinearMap.ker f)
    (hw : plane r c ≤ LinearMap.ker w) (nz : f (r.vec b) ≠ 0)
    {z : E} (hz : z ∈ plane r b) :
    w z = f z / f (r.vec b) * w (r.vec b) := by
  have h : z - (f z / f (r.vec b)) • r.vec b ∈ plane r c := by
    rw [← hyperplane r cb d f hc nz]
    refine ⟨sub_mem hz (smul_mem _ _ (on_plane r le_rfl)),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have e := LinearMap.mem_ker.mp (hw h)
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at e
  exact e

def Atom (g : Grading L m) (a b i : L) := a < i ∧ i ≤ b ∧ g.rk i = g.rk a + 1
def Wall (g : Grading L m) (a b c : L) := a ≤ c ∧ c < b ∧ g.rk b = g.rk c + 1

/-- When restricted to a wall, its own bounding inequalities are inherited
from the original ones, up to strictly positive factors. -/
theorem inherit_wall {a b c : L} (hc : Wall g a b c) {z : E}
    (hz : z ∈ plane r c) (hn : ∀ d, Wall g a b d → 0 ≤ r.form d z)
    (d : L) (hd : Wall g a c d) : 0 ≤ r.form d z := by
  obtain ⟨_,cb,rb⟩ := hc
  obtain ⟨ad,dc,rc⟩ := hd
  obtain ⟨u,⟨du,ub,ne⟩,_⟩ := g.other dc cb (by omega)
  have ru := g.strict du
  have ru' := g.strict ub
  have nu : ¬ c ≤ u := fun h => ne (g.eq_rank h (by omega)).symm
  have e := line_ratio r dc.le rc (r.form u) (r.form d)
    (plane_zero r du.le) (plane_zero r le_rfl) (pos r nu).ne' hz
  rw [e]
  exact mul_nonneg (div_nonneg (hn u ⟨ad.trans du.le,ub,by omega⟩) (r.nn _ _)) (r.nn _ _)

variable [Fintype L]

/-- A form vanishing at the lower face, nonnegative on the first layer,
is nonnegative on all vectors satisfying the wall inequalities.
Subtract a maximal multiple of a first-layer vector and recurse on a wall. -/
theorem cone_test {a b : L} (ab : a ≤ b) (w : E →ₗ[ℝ] ℝ)
    (hw : plane r a ≤ LinearMap.ker w)
    (hi : ∀ i, Atom g a b i → 0 ≤ w (r.vec i))
    (z : E) (hz : z ∈ plane r b) (hn : ∀ d, Wall g a b d → 0 ≤ r.form d z) :
    0 ≤ w z := by
  rcases ab.eq_or_lt with h | l
  · subst b
    exact (LinearMap.mem_ker.mp (hw hz)).ge
  obtain ⟨f,af,fb,rf⟩ := g.backStep l
  obtain ⟨i,ai,ib,ri,nf⟩ := g.escape af l.le fb.not_ge
  let S := univ.filter (fun x => Wall g a b x ∧ ¬ i ≤ x)
  have ns : S.Nonempty := ⟨f,mem_filter.mpr ⟨mem_univ _,⟨af,fb,rf⟩,nf⟩⟩
  obtain ⟨c,hc,least⟩ := S.exists_min_image (fun x => r.form x z / r.form x (r.vec i)) ns
  obtain ⟨wc,nc⟩ := (mem_filter.mp hc).2
  let t := r.form c z / r.form c (r.vec i)
  have tn : 0 ≤ t := div_nonneg (hn _ wc) (r.nn _ _)
  let z' := z - t • r.vec i
  have cz : z' ∈ plane r c := by
    rw [← hyperplane r wc.2.1.le wc.2.2 (r.form c) (plane_zero r le_rfl)
      (pos r wc.2.1.not_ge).ne']
    refine ⟨sub_mem hz (smul_mem _ _ (on_plane r ib)),LinearMap.mem_ker.mpr ?_⟩
    unfold z' t
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (pos r nc).ne',sub_self]
  have wn (d) (hd : Wall g a b d) : 0 ≤ r.form d z' := by
    unfold z'
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    by_cases h : i ≤ d
    · rw [(r.zero _ _).mpr h,mul_zero]; exact hn d hd
    exact (le_div_iff₀ (pos r h)).mp (least d (mem_filter.mpr ⟨mem_univ _,hd,h⟩))
  have lower := cone_test wc.1 w hw
    (fun j h => hi j ⟨h.1,h.2.1.trans wc.2.1.le,h.2.2⟩) z' cz
    (inherit_wall r wc cz wn)
  unfold z' at lower
  rw [map_sub,map_smul,smul_eq_mul,sub_nonneg] at lower
  exact (mul_nonneg tn (hi i ⟨ai,ib,ri⟩)).trans lower
termination_by g.rk b
decreasing_by exact g.strict wc.2.1

theorem local_min {a b : L} (ab : a ≤ b) (w : E →ₗ[ℝ] ℝ)
    (hw : plane r a ≤ LinearMap.ker w)
    (hi : ∀ i, Atom g a b i → 0 ≤ w (r.vec i))
    {j : L} (hj : j ≤ b) : 0 ≤ w (r.vec j) :=
  cone_test r ab w hw hi _ (on_plane r hj) (fun _ _ => r.nn _ _)

end SixFlags.Sweep
