import Six.FanData
import Six.Derivative
import Six.Carriers

/-! # Support integrals on actual chamber stars

Average the supporting forms through a face. Subtracting that average
leaves zero on the face and nonnegative coefficients on its extensions,
strictly positive whenever at least one incident support misses the ray.
The degree recurrence then reduces positivity to a chain of such choices. -/

noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Chambers.Valid
open Cubic Trace

variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6} [Fintype L]
  {E : Type} [AddCommGroup E] [Module ℝ E] {r : g.Realization E}
  {A : Shell L (Chamber g)} (V : Valid r A)
  {h : L → ℝ} {q : Chamber g → Dual ℝ E}
  {D : Finset L} {n : ℕ}

include V

private theorem support_average (top : ∀ s, q s (point r ⊤) = 0)
    (touch : ∀ s i, live s i → q s (point r i) = h i)
    (low : ∀ s i, (∃ t : Chamber g, live t i) → q s (point r i) ≤ h i)
    (occ : occurs g D) :
    ∃ u ∈ A.forms, (∀ i ∈ D, h i = u i) ∧
      ∀ i, occurs g (insert i D) → 0 ≤ h i - u i ∧
        ((0 < h i - u i) ↔
          ∃ s : Chamber g, (∀ j ∈ D, live s j) ∧ q s (point r i) < h i) := by
  let S := univ.filter fun s : Chamber g => ∀ j ∈ D, live s j
  have mem (s) : s ∈ S ↔ ∀ j ∈ D, live s j := by simp [S]
  have pos : 0 < (S.card : ℝ) := by
    obtain ⟨s,inc⟩ := occ
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨s,(mem s).mpr inc⟩)
  let f (s : Chamber g) (i : L) := q s (point r i)
  let u := (S.card : ℝ)⁻¹ • ∑ s ∈ S, f s
  have form (s) : f s ∈ A.forms := by
    rw [V.linear]
    exact ⟨q s,top s,fun _ => rfl⟩
  have gap (i) : h i - u i = (S.card : ℝ)⁻¹ * ∑ s ∈ S, (h i - f s i) := by
    simp only [u,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sum_sub_distrib,sum_const,
      nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ pos.ne']
  refine ⟨u,Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun s _ => form s)),?_,?_⟩
  · intro i hi
    rw [← sub_eq_zero,gap]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun s hs =>
      sub_eq_zero.mpr (touch _ _ ((mem s).mp hs i hi)).symm)
  intro i inc
  obtain ⟨t,it⟩ := inc
  have nn (s) (_ : s ∈ S) : 0 ≤ h i - f s i :=
    sub_nonneg.mpr (low _ _ ⟨t,it i (mem_insert_self _ _)⟩)
  rw [gap]
  refine ⟨mul_nonneg (inv_pos.mpr pos).le (sum_nonneg nn),?_,?_⟩
  · intro l
    have ps := pos_of_mul_pos_right l (inv_pos.mpr pos).le
    obtain ⟨s,hs,nz⟩ := exists_ne_zero_of_sum_ne_zero ps.ne'
    exact ⟨s,(mem s).mp hs,sub_pos.mp ((nn s hs).lt_of_ne (Ne.symm nz))⟩
  rintro ⟨s,hs,lt⟩
  exact mul_pos (inv_pos.mpr pos) (sum_pos' nn ⟨s,(mem s).mpr hs,sub_pos.mpr lt⟩)

theorem shift (sh : Strict r h q) (occ : occurs g D) :
    ∃ u ∈ A.forms, (∀ i ∈ D, h i = u i) ∧
      ∀ i, i ∉ D → occurs g (insert i D) → 0 < h i - u i := by
  obtain ⟨u,hu,eq,more⟩ := V.support_average (h:=h) (q:=q) (fun s => (sh s).1)
    (fun s i l => ((sh s).2 i (used_rank l)).2.mpr l)
    (fun s i e => ((sh s).2 i (used_rank e.choose_spec)).1) occ
  refine ⟨u,hu,eq,fun i out inc => (more i inc).2.mpr ?_⟩
  obtain ⟨s,si⟩ := inc
  have li := si i (mem_insert_self _ _)
  obtain ⟨t,miss,keep⟩ := neighbor s i li
  refine ⟨t,fun j hj => keep _ (fun e => out (e ▸ hj)) (si _ (mem_insert_of_mem hj)),?_⟩
  have b := (sh t).2 i (used_rank li)
  exact b.1.lt_of_ne (fun e => miss (b.2.mp e))

theorem coarse_shift (ch : Coarse r h q) (occ : occurs g D) :
    ∃ u ∈ A.forms, (∀ i ∈ D, h i = u i) ∧
      ∀ i, i ∉ D → occurs g (insert i D) → 0 ≤ h i - u i ∧
        (0 < h i - u i ↔ free g D i) := by
  obtain ⟨u,hu,eq,more⟩ := V.support_average (h:=h) (q:=q) (fun s => (ch s).1)
    (fun s i l => ((ch s).2 i (used_rank l)).2.mpr (.inl l))
    (fun s i e => ((ch s).2 i (used_rank e.choose_spec)).1) occ
  refine ⟨u,hu,eq,fun i _ inc => ⟨(more i inc).1,(more i inc).2.trans ?_⟩⟩
  obtain ⟨t,it⟩ := inc
  have li := it i (mem_insert_self _ _)
  have b (s) := (ch s).2 i (used_rank li)
  constructor
  · rintro ⟨s,hs,lt⟩
    exact ⟨s,hs,fun e => lt.ne ((b s).2.mpr e)⟩
  rintro ⟨s,hs,miss⟩
  exact ⟨s,hs,(b s).1.lt_of_ne (fun e => miss ((b s).2.mp e))⟩

private theorem mass_zero (h : L → ℝ) (n : ℕ) (s : Chamber g)
    (miss : ¬ ∀ i ∈ D, live s i) : A.mass D h n s = 0 := by
  push Not at miss
  obtain ⟨i,hi,no⟩ := miss
  have eq := not_ne_iff.mp (mt (V.col s i).mp no)
  rw [Shell.mass,prod_eq_zero hi eq,mul_zero,zero_mul]

theorem integral_zero (h : L → ℝ) (n : ℕ) (miss : ¬ occurs g D) :
    A.integral D h n = 0 :=
  sum_eq_zero fun s _ => V.mass_zero h n s (fun m => miss ⟨s,m⟩)

private theorem terminal (h : L → ℝ) (size : D.card = 5) (occ : occurs g D) :
    0 < A.integral D h 0 := by
  have term (s : Chamber g) (inc : ∀ i ∈ D, live s i) :
      0 < A.mass D h 0 s := by
    have sub : D ⊆ raysAt A.x s :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,(V.col s i).mpr (inc i hi)⟩
    have eq := eq_of_subset_of_card_le sub (by rw [raysAt_card,A.size,size])
    rw [Shell.mass,pow_zero,mul_one,eq]
    exact V.sign s
  obtain ⟨s,inc⟩ := occ
  refine sum_pos' ?_ ⟨s,mem_univ _,term _ inc⟩
  intro t _
  by_cases m : ∀ i ∈ D, live t i
  · exact (term _ m).le
  exact (V.mass_zero h 0 t m).ge

/-- Terms for old or incompatible rays vanish in the degree recurrence. -/
private theorem coefficient {u : L → ℝ} (eq : ∀ i ∈ D, h i = u i)
    (low : ∀ i, i ∉ D → occurs g (insert i D) → 0 ≤ h i - u i)
    (good : ∀ i, i ∉ D → occurs g (insert i D) → 0 ≤ A.integral (insert i D) h n)
    (i : L) : 0 ≤ (h i - u i) * A.integral (insert i D) h n := by
  by_cases hi : i ∈ D
  · rw [eq i hi,sub_self,zero_mul]
  by_cases inc : occurs g (insert i D)
  · exact mul_nonneg (low i hi inc) (good i hi inc)
  rw [V.integral_zero h n inc,mul_zero]

/-- Every face of the strict subdivision has positive degree. -/
theorem strict_integral (sh : Strict r h q) (size : D.card + n = 5)
    (occ : occurs g D) : 0 < A.integral D h n := by
  induction n generalizing D with
  | zero => exact V.terminal h size occ
  | succ n ih =>
    obtain ⟨u,hu,eq,gt⟩ := V.shift sh occ
    have pos (i : L) (out : i ∉ D) (inc : occurs g (insert i D)) :
        0 < A.integral (insert i D) h n :=
      ih (by rw [card_insert_of_notMem out]; omega) inc
    rw [A.recurrence (n:=n) (by omega) hu eq]
    refine sum_pos' (fun i _ => V.coefficient eq (fun j o l => (gt j o l).le)
      (fun j o l => (pos j o l).le) i) ?_
    obtain ⟨s,sub⟩ := occ
    obtain ⟨i,out,li⟩ := Carrier.missing s (D:=D) (by omega)
    have inc : occurs g (insert i D) := ⟨s,Carrier.add_live sub li⟩
    exact ⟨i,mem_univ _,mul_pos (gt i out inc) (pos i out inc)⟩

/-- No incidence hypothesis is needed for the weak inequality. -/
theorem coarse_nonneg (ch : Coarse r h q) (size : D.card + n = 5) :
    0 ≤ A.integral D h n := by
  induction n generalizing D with
  | zero =>
    by_cases occ : occurs g D
    · exact (V.terminal h size occ).le
    exact (V.integral_zero h 0 occ).ge
  | succ n ih =>
    by_cases occ : occurs g D
    · obtain ⟨u,hu,eq,more⟩ := V.coarse_shift ch occ
      rw [A.recurrence (n:=n) (by omega) hu eq]
      refine sum_nonneg fun i _ => V.coefficient eq (fun j o l => (more j o l).1) ?_ i
      exact fun j o _ => ih (by rw [card_insert_of_notMem o]; omega)
    exact (V.integral_zero h (n+1) occ).ge

omit V [Fintype L] in
theorem extendable_occurs (ex : extendable g D n) : occurs g D := by
  cases n with
  | zero => exact ex
  | succ n =>
    obtain ⟨_,_,⟨s,sub,_⟩,_⟩ := ex
    exact ⟨s,sub⟩

/-- A chain of free extensions contributes a positive summand at every step. -/
theorem coarse_integral (ch : Coarse r h q) (size : D.card + n = 5)
    (ex : extendable g D n) : 0 < A.integral D h n := by
  induction n generalizing D with
  | zero => exact V.terminal h size ex
  | succ n ih =>
    obtain ⟨u,hu,eq,more⟩ := V.coarse_shift ch (extendable_occurs ex)
    obtain ⟨i,out,freeI,next⟩ := ex
    have inc := extendable_occurs next
    rw [A.recurrence (n:=n) (by omega) hu eq]
    refine sum_pos' (fun j _ => V.coefficient eq (fun k o l => (more k o l).1) ?_ j)
      ⟨i,mem_univ _,mul_pos ((more i out inc).2.mpr freeI) (ih ?_ next)⟩
    · exact fun k o _ => V.coarse_nonneg ch (by rw [card_insert_of_notMem o]; omega)
    rw [card_insert_of_notMem out]
    omega

end SixFlags.Chambers.Valid
