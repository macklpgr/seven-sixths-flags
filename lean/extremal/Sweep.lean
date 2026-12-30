import extremal.Cone

/-! Sweep a signed height past one positive vertex. A small adjustment to
the tilt breaks ties without changing any other sign. -/
noncomputable section
open scoped Classical
open Finset Module Submodule Kalai
namespace SixFlags.Sweep
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  {m : ℕ} {g : Grading L m} {E : Type} [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] (r : g.Realization E)

def up (a b : L) (w : E →ₗ[ℝ] ℝ) :=
  univ.filter (fun i => Atom g a b i ∧ 0 < w (r.vec i))

def high (a b : L) (w : E →ₗ[ℝ] ℝ) :=
  univ.filter (fun x => a ≤ x ∧ x ≤ b ∧ ∀ j, Atom g a x j → 0 < w (r.vec j))

omit [FiniteDimensional ℝ E] in
@[simp] theorem mem_up {a b i : L} {w : E →ₗ[ℝ] ℝ} :
    i ∈ up r a b w ↔ Atom g a b i ∧ 0 < w (r.vec i) := by simp [up]

omit [FiniteDimensional ℝ E] in
@[simp] theorem mem_high {a b x : L} {w : E →ₗ[ℝ] ℝ} :
    x ∈ high r a b w ↔ a ≤ x ∧ x ≤ b ∧ ∀ j, Atom g a x j → 0 < w (r.vec j) := by
  simp [high]

omit [Fintype L] [FiniteDimensional ℝ E] in
theorem atom_nle {a b i j : L} (hi : Atom g a b i) (hj : Atom g a b j)
    (ji : j ≠ i) : ¬ j ≤ i :=
  fun e => ji (g.eq_rank e (hj.2.2.trans hi.2.2.symm))

/-- The new height vanishes at the chosen vertex only. Its strictly
positive vertices are precisely the old ones except for this vertex. -/
theorem tilt {a b : L} {w : E →ₗ[ℝ] ℝ} (hw : plane r a ≤ LinearMap.ker w)
    (h : (up r a b w).Nonempty) :
    ∃ i ∈ up r a b w, ∃ v : E →ₗ[ℝ] ℝ, plane r i ≤ LinearMap.ker v ∧
    ∀ j, Atom g a b j → j ≠ i →
      (0 < w (r.vec j) ∧ 0 < v (r.vec j)) ∨ (w (r.vec j) ≤ 0 ∧ v (r.vec j) < 0) := by
  obtain ⟨i,hi,min⟩ := (up r a b w).exists_min_image
    (fun i => w (r.vec i) / r.form a (r.vec i)) h
  obtain ⟨ia,ip⟩ := (mem_up r).mp hi
  let c := w (r.vec i) / r.form a (r.vec i)
  have cp : 0 < c := div_pos ip (pos r ia.1.not_ge)
  let A := univ.filter (Atom g a b)
  have n : A.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,ia⟩⟩
  obtain ⟨k,hk,mn⟩ := A.exists_min_image
    (fun j => (c * r.form a (r.vec j)) / (r.form i (r.vec j) + 1)) n
  let t := c * r.form a (r.vec k) / (r.form i (r.vec k) + 1)
  have tp : 0 < t := div_pos (mul_pos cp (pos r (mem_filter.mp hk).2.1.not_ge))
    (add_pos_of_nonneg_of_pos (r.nn _ _) zero_lt_one)
  let v := w - c • r.form a + t • r.form i
  have ev (z : E) : v z = w z - c*r.form a z + t*r.form i z := rfl
  have ha : plane r a ≤ LinearMap.ker v := by
    intro z hz
    rw [LinearMap.mem_ker,ev,LinearMap.mem_ker.mp (hw hz),
      LinearMap.mem_ker.mp (plane_zero r le_rfl hz),
      LinearMap.mem_ker.mp (plane_zero r ia.1.le hz)]
    simp
  have vi : v (r.vec i) = 0 := by
    rw [ev,(r.zero i i).mpr le_rfl,mul_zero,add_zero]
    unfold c
    rw [div_mul_cancel₀ _ (pos r ia.1.not_ge).ne',sub_self]
  have vk : plane r i ≤ LinearMap.ker v := by
    intro z hz
    rw [LinearMap.mem_ker,line_ratio r ia.1.le ia.2.2 (r.form a) v
      (plane_zero r le_rfl) ha (pos r ia.1.not_ge).ne' hz,vi,mul_zero]
  refine ⟨i,hi,v,vk,fun j ja ji => ?_⟩
  rw [ev]
  rcases lt_or_ge 0 (w (r.vec j)) with jp | jn
  · have le : c * r.form a (r.vec j) ≤ w (r.vec j) :=
      (le_div_iff₀ (pos r ja.1.not_ge)).mp (min j ((mem_up r).mpr ⟨ja,jp⟩))
    exact Or.inl ⟨jp,add_pos_of_nonneg_of_pos (sub_nonneg.mpr le)
      (mul_pos tp (pos r (atom_nle ia ja ji)))⟩
  have le : t * (r.form i (r.vec j) + 1) ≤ c * r.form a (r.vec j) :=
    (le_div_iff₀ (add_pos_of_nonneg_of_pos (r.nn _ _) zero_lt_one)).mp
      (mn j (mem_filter.mpr ⟨mem_univ _,ja⟩))
  rw [mul_add,mul_one] at le
  exact Or.inr ⟨jn,by linarith only [jn,le,tp]⟩

/- A first-layer ray in the link corresponds to an ordinary edge
with a second endpoint. Heights through the chosen vertex have
the same sign on the ray and at that second endpoint. -/
omit [Fintype L] in
theorem to_edge {a b i y : L} (hi : Atom g a b i) (hy : Atom g i b y)
    {v : E →ₗ[ℝ] ℝ} (hv : plane r i ≤ LinearMap.ker v) :
    ∃ j, Atom g a b j ∧ j ≠ i ∧ (0 < v (r.vec y) ↔ 0 < v (r.vec j)) := by
  obtain ⟨j,aj,jy,rj,nj⟩ := g.escape hi.1.le (hi.1.le.trans hy.1.le) hy.1.not_ge
  refine ⟨j,⟨aj,jy.trans hy.2.1,rj⟩,fun e => nj e.le,?_⟩
  rw [line_ratio r hy.1.le hy.2.2 (r.form i) v
    (plane_zero r le_rfl) hv (pos r hy.1.not_ge).ne' (on_plane r jy)]
  have h := div_pos (pos r nj) (pos r hy.1.not_ge)
  exact (mul_pos_iff_of_pos_left h).symm

theorem link_nonempty {a b i : L} (hi : Atom g a b i)
    {v : E →ₗ[ℝ] ℝ} (hv : plane r i ≤ LinearMap.ker v) :
    (up r i b v).Nonempty ↔ (up r a b v).Nonempty := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hy,p⟩ := (mem_up r).mp hy
    obtain ⟨j,hj,_,e⟩ := to_edge r hi hy hv
    exact ⟨j,(mem_up r).mpr ⟨hj,e.mp p⟩⟩
  rintro ⟨j,hj⟩
  obtain ⟨hj,p⟩ := (mem_up r).mp hj
  by_contra empty
  have e : plane r i ≤ LinearMap.ker (-v) := by
    intro z hz
    rw [LinearMap.mem_ker,LinearMap.neg_apply,LinearMap.mem_ker.mp (hv hz),neg_zero]
  have hn (y) (hy : Atom g i b y) : 0 ≤ (-v) (r.vec y) := by
    rw [LinearMap.neg_apply,neg_nonneg]
    exact le_of_not_gt (fun h => empty ⟨y,(mem_up r).mpr ⟨hy,h⟩⟩)
  have z := local_min r hi.2.1 _ e hn hj.2.1
  rw [LinearMap.neg_apply,neg_nonneg] at z
  exact p.not_ge z

/-- The positive faces split into those still positive after the tilt
and a fresh copy of the positive faces of the link. -/
theorem split_high {a b i : L} {v w : E →ₗ[ℝ] ℝ} (hi : i ∈ up r a b w)
    (hv : plane r i ≤ LinearMap.ker v)
    (signs : ∀ j, Atom g a b j → j ≠ i →
      (0 < w (r.vec j) ∧ 0 < v (r.vec j)) ∨ (w (r.vec j) ≤ 0 ∧ v (r.vec j) < 0)) :
    up r a b v = (up r a b w).erase i ∧
    high r a b w = high r a b v ∪ high r i b v ∧
    Disjoint (high r a b v) (high r i b v) := by
  obtain ⟨ia,ip⟩ := (mem_up r).mp hi
  have vi : v (r.vec i) = 0 := LinearMap.mem_ker.mp (hv (on_plane r le_rfl))
  have recover (j) (ja : Atom g a b j) (vj : 0 ≤ v (r.vec j)) : 0 < w (r.vec j) := by
    by_cases e : j = i
    · exact e.symm ▸ ip
    exact ((signs j ja e).resolve_right (fun h => h.2.not_ge vj)).1
  have preserve (j) (ja : Atom g a b j) (ji : j ≠ i) (wj : 0 < w (r.vec j)) :
      0 < v (r.vec j) :=
    ((signs j ja ji).resolve_right (fun h => wj.not_ge h.1)).2
  have outside (x) (hx : x ∈ high r a b v) : ¬ i ≤ x :=
    fun ix => (mem_high r |>.mp hx).2.2 i ⟨ia.1,ix,ia.2.2⟩ |>.ne' <| vi
  refine ⟨?_,?_,disjoint_left.mpr (fun {x} hx hy => outside x hx ((mem_high r).mp hy).1)⟩
  · ext j
    rw [mem_erase,mem_up,mem_up]
    constructor
    · rintro ⟨ja,p⟩
      exact ⟨fun e => p.ne' (e.symm ▸ vi),ja,recover j ja p.le⟩
    rintro ⟨ji,ja,p⟩
    exact ⟨ja,preserve j ja ji p⟩
  ext x
  rw [mem_union,mem_high]
  constructor
  · rintro ⟨ax,xb,wx⟩
    by_cases ix : i ≤ x
    · right
      refine (mem_high r).mpr ⟨ix,xb,fun y hy => ?_⟩
      obtain ⟨j,ja,ji,e⟩ := to_edge r (a:=a) (b:=x) ⟨ia.1,ix,ia.2.2⟩ hy hv
      exact e.mpr (preserve j ⟨ja.1,ja.2.1.trans xb,ja.2.2⟩ ji (wx j ja))
    left
    refine (mem_high r).mpr ⟨ax,xb,fun j ja => ?_⟩
    exact preserve j ⟨ja.1,ja.2.1.trans xb,ja.2.2⟩
      (fun e => ix (e ▸ ja.2.1)) (wx j ja)
  rintro (hx|hx)
  · obtain ⟨ax,xb,vx⟩ := (mem_high r).mp hx
    exact ⟨ax,xb,fun j ja => recover j ⟨ja.1,ja.2.1.trans xb,ja.2.2⟩ (vx j ja).le⟩
  obtain ⟨ix,xb,vx⟩ := (mem_high r).mp hx
  exact ⟨ia.1.le.trans ix,xb,fun j ja => recover j ⟨ja.1,ja.2.1.trans xb,ja.2.2⟩
    (local_min r ix v hv (fun y hy => (vx y hy).le) ja.2.1)⟩

/-- Euler valuation of the subcomplex lying strictly in a half-space.
When there is no positive vertex the only remaining face is the base. -/
theorem alternating {a b : L} (ab : a ≤ b) (w : E →ₗ[ℝ] ℝ)
    (hw : plane r a ≤ LinearMap.ker w) :
    (∑ x ∈ high r a b w, (-1 : ℤ)^g.rk x) =
      if (up r a b w).Nonempty then 0 else (-1 : ℤ)^g.rk a := by
  by_cases h : (up r a b w).Nonempty
  · obtain ⟨i,hi,v,hv,signs⟩ := tilt r hw h
    have ai := ((mem_up r).mp hi).1
    obtain ⟨_,ss,ds⟩ := split_high r hi hv signs
    have first := alternating ab v (le_trans (plane_le r ai.1.le) hv)
    have second := alternating ai.2.1 v hv
    rw [ite_eq_left h,ss,sum_union ds,first,second,ai.2.2,pow_succ]
    by_cases p : (up r a b v).Nonempty <;> simp [link_nonempty r ai hv,p]
  have e : high r a b w = {a} := by
    ext x
    rw [mem_high,mem_singleton]
    constructor
    · rintro ⟨ax,xb,wx⟩
      obtain hax|l := ax.eq_or_lt
      · exact hax.symm
      obtain ⟨j,aj,jx,rj⟩ := g.step l
      exact (h ⟨j,(mem_up r).mpr ⟨⟨aj,jx.trans xb,rj⟩,wx j ⟨aj,jx,rj⟩⟩⟩).elim
    rintro rfl
    exact ⟨le_rfl,ab,fun _ hi => (hi.1.not_ge hi.2.1).elim⟩
  rw [ite_eq_right h,e,sum_singleton]
termination_by (m - g.rk a, (up r a b w).card)
decreasing_by
  · apply Prod.Lex.right
    have hh := (split_high r hi hv signs).1
    rw [hh]
    exact card_erase_lt_of_mem hi
  · apply Prod.Lex.left
    have := g.le_rank i
    have := ai.2.2
    omega

end SixFlags.Sweep

namespace SixFlags
open Sweep
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  {m : ℕ} {g : Grading L m} {E : Type} [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E]

/-- Euler's formula in every nontrivial interval, in arbitrary rank. -/
theorem interval_euler (r : g.Realization E) {a b : L} (l : a < b) :
    (∑ x ∈ (univ.filter (fun x : L => a ≤ x ∧ x ≤ b)), (-1 : ℤ)^g.rk x) = 0 := by
  have all : high r a b (r.form a) = univ.filter (fun x : L => a ≤ x ∧ x ≤ b) := by
    ext x
    rw [mem_high,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun _ hi => pos r hi.1.not_ge⟩⟩
  obtain ⟨i,ai,ib,ri⟩ := g.step l
  have one : (up r a b (r.form a)).Nonempty :=
    ⟨i,(mem_up r).mpr ⟨⟨ai,ib,ri⟩,pos r ai.not_ge⟩⟩
  have s := alternating r l.le (r.form a) (plane_zero r le_rfl)
  rw [all,ite_eq_left one] at s
  exact s

end SixFlags
