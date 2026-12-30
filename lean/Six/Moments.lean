import Six.Trace

/-!
# Vanishing below the top degree

In dimension d+1, opposite contributions on each wall give vanishing
for squarefree monomials of degree d. A global linear form vanishing
on a smaller face gives the descending induction. Dual coordinates
remove repeated factors in arbitrary monomials. Both forms come from
the same chamberwise coordinate hypothesis used in Shell.
-/
noncomputable section
open Finset
open scoped Classical
namespace SixFlags.Trace

variable {I M : Type} [Fintype I] [Fintype M]

def raysAt (x : I → M → ℝ) (s : M) := univ.filter fun i => x i s ≠ 0

/-- A wall in a chamber has two incident chambers. Their localized
squarefree terms have opposite signs and equal magnitude. -/
def WallCancellation (x : I → M → ℝ) (w : M → ℝ) (d : ℕ) : Prop :=
  ∀ D : Finset I, D.card = d → (∃ s, D ⊆ raysAt x s) →
    ∃ s t : M, s ≠ t ∧ (∀ u, D ⊆ raysAt x u ↔ u = s ∨ u = t) ∧
      w s * (∏ i ∈ D, x i s) + w t * (∏ i ∈ D, x i t) = 0

/-- Two uses of global linear forms on a face. A nonzero constant
evaluation suffices in place of the normalized value 1. -/
structure MomentForms (x : I → M → ℝ) (d : ℕ) : Prop where
  normal : ∀ D : Finset I, D.card < d → (∃ s, D ⊆ raysAt x s) →
    ∃ (f : I → ℝ) (c : ℝ), c ≠ 0 ∧ (∀ j ∈ D, f j = 0) ∧ ∀ s, eval x f s = c
  dual : ∀ D : Finset I, D.card < d → (∃ s, D ⊆ raysAt x s) →
    ∀ i ∈ D, ∃ (f : I → ℝ) (c : ℝ), f i = 1 ∧
      (∀ j ∈ D, j ≠ i → f j = 0) ∧ ∀ s, eval x f s = c

variable {x : I → M → ℝ} {w : M → ℝ} {d : ℕ}

/-- A squarefree factor indexed by D and an arbitrary list of extra
factors. The list may include any ray of D, with repetitions. -/
def moment (x : I → M → ℝ) (w : M → ℝ) (D : Finset I) (L : List I) : ℝ :=
  ∑ s, w s * (∏ i ∈ D, x i s) * (L.map fun i => x i s).prod

omit [Fintype M] in
/-- Chamber coordinates give both forms. For the normal choose a
coordinate of the chamber outside D. Its constant evaluation is its
nonzero value in that chamber. -/
theorem MomentForms.of_coord
    (size : ∀ s, (raysAt x s).card = d + 1)
    (F : Submodule ℝ (I → ℝ))
    (const : ∀ f ∈ F, ∃ c, ∀ s, eval x f s = c)
    (coord : ∀ s i, x i s ≠ 0 → ∃ f ∈ F, f i = 1 ∧
      ∀ j, x j s ≠ 0 → j ≠ i → f j = 0) : MomentForms x d := by
  constructor
  · rintro D small ⟨s,hs⟩
    obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (raysAt x s).card from by rw [size]; omega)
    have ne := (mem_filter.mp hi).2
    obtain ⟨f,hf,one,zero⟩ := coord s i ne
    obtain ⟨c,hc⟩ := const _ hf
    refine ⟨f,c,?_,fun j hj => zero _ (mem_filter.mp (hs hj)).2
      (fun e => out (e ▸ hj)),hc⟩
    rw [← hc s,eval,sum_eq_single i]
    · rwa [one,one_mul]
    · intro j _ ji
      by_cases hj : x j s = 0
      · rw [hj,mul_zero]
      rw [zero _ hj ji,zero_mul]
    simp
  rintro D _ ⟨s,hs⟩ i hi
  obtain ⟨f,hf,one,zero⟩ := coord s i (mem_filter.mp (hs hi)).2
  obtain ⟨c,hc⟩ := const _ hf
  exact ⟨f,c,one,fun j hj => zero j (mem_filter.mp (hs hj)).2,hc⟩

omit [Fintype M] in
theorem raysAt_card (s : M) :
    (raysAt x s).card = (univ.filter fun i => 0 < x i s).card +
      (univ.filter fun i => x i s < 0).card := by
  let P := univ.filter fun i => 0 < x i s
  let N := univ.filter fun i => x i s < 0
  have cover : raysAt x s = P ∪ N := by
    ext i
    simp only [raysAt,P,N,mem_filter,mem_union,mem_univ,true_and]
    exact ne_iff_lt_or_gt.trans or_comm
  rw [cover]
  exact card_union_of_disjoint (disjoint_left.mpr fun i p n =>
    (mem_filter.mp p).2.not_gt (mem_filter.mp n).2)

omit [Fintype M] in
private theorem absent (D : Finset I) (s : M) (h : ¬ D ⊆ raysAt x s) :
    (∏ i ∈ D, x i s) = 0 := by
  obtain ⟨i,hi,miss⟩ := not_subset.mp h
  exact prod_eq_zero hi (Classical.byContradiction fun ne =>
    miss (mem_filter.mpr ⟨mem_univ _,ne⟩))

private theorem moment_absent (D : Finset I) (L : List I)
    (h : ¬ ∃ s, D ⊆ raysAt x s) : moment x w D L = 0 := by
  apply sum_eq_zero
  intro s _
  rw [absent D s (fun m => h ⟨s,m⟩),mul_zero,zero_mul]

omit [Fintype I] in
private theorem moment_insert (D : Finset I) (L : List I) (i : I) (hi : i ∉ D) :
    moment x w D (i :: L) = moment x w (insert i D) L := by
  apply sum_congr rfl
  intro s _
  rw [prod_insert hi,List.map_cons,List.prod_cons]
  ring

/-- Evaluating a global form commutes with the localized sum. -/
theorem moment_eval (D : Finset I) (L : List I) (f : I → ℝ) (c : ℝ)
    (hc : ∀ s, eval x f s = c) :
    ∑ i, f i * moment x w D (i :: L) = c * moment x w D L := by
  simp only [moment,List.map_cons,List.prod_cons,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← hc s,eval,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem WallCancellation.wall (walls : WallCancellation x w d) (D : Finset I)
    (size : D.card = d) : moment x w D [] = 0 := by
  by_cases h : ∃ s, D ⊆ raysAt x s
  · obtain ⟨s,t,ne,inc,cancel⟩ := walls D size h
    simp only [moment,List.map_nil,List.prod_nil,mul_one]
    rw [← sum_subset (subset_univ ({s,t} : Finset M)) _,sum_pair ne,cancel]
    intro u _ hu
    have m : ¬ D ⊆ raysAt x u := fun m => hu (by simpa using (inc u).mp m)
    rw [absent D u m,mul_zero]
  exact moment_absent _ _ h

/-- Squarefree moments vanish by descending from the walls. -/
theorem WallCancellation.squarefree (walls : WallCancellation x w d)
    (forms : MomentForms x d) (D : Finset I) (size : D.card ≤ d) :
    moment x w D [] = 0 := by
  suffices ∀ n : ℕ, ∀ E : Finset I, E.card + n = d → moment x w E [] = 0 from
    this (d - D.card) D (by omega)
  intro n
  induction n with
  | zero =>
    intro E h
    exact walls.wall E h
  | succ n ih =>
    intro E h
    by_cases cover : ∃ s, E ⊆ raysAt x s
    · obtain ⟨f,c,ne,zero,hc⟩ := forms.normal E (by omega) cover
      apply (mul_eq_zero.mp (show c * moment x w E [] = 0 from ?_)).resolve_left ne
      rw [← moment_eval E [] f c hc]
      apply sum_eq_zero
      intro i _
      by_cases mem : i ∈ E
      · rw [zero _ mem,zero_mul]
      have next : (insert i E).card + n = d := by rw [card_insert_of_notMem mem]; omega
      rw [moment_insert _ _ _ mem,ih _ next,mul_zero]
    exact moment_absent E [] cover

/-- With a repeated factor i, use the dual coordinate of i to write
its contribution in terms of shorter lists, moving any other nonzero
coefficient into the squarefree set. -/
theorem WallCancellation.vanish (walls : WallCancellation x w d)
    (forms : MomentForms x d) (D : Finset I) (L : List I)
    (size : D.card + L.length ≤ d) : moment x w D L = 0 := by
  induction L generalizing D with
  | nil => exact walls.squarefree forms D size
  | cons i L ih =>
    rw [List.length_cons] at size
    have next (j) (hj : j ∉ D) : moment x w D (j :: L) = 0 := by
      rw [moment_insert _ _ _ hj]
      exact ih _ (by rw [card_insert_of_notMem hj]; omega)
    by_cases hi : i ∈ D
    · by_cases cover : ∃ s, D ⊆ raysAt x s
      · obtain ⟨f,c,one,zero,hc⟩ := forms.dual D (by omega) cover i hi
        have h := moment_eval (w := w) D L f c hc
        rw [ih D (by omega),mul_zero,sum_eq_single i,one,one_mul] at h
        · exact h
        · intro j _ ne
          by_cases hj : j ∈ D
          · rw [zero j hj ne,zero_mul]
          rw [next j hj,mul_zero]
        simp
      exact moment_absent D _ cover
    exact next _ hi

/-- All column moments below the dimension of the fan, allowing any
order and repetitions of the factors. -/
theorem WallCancellation.moments (walls : WallCancellation x w d)
    (forms : MomentForms x d) (L : List I) (size : L.length ≤ d) :
    ∑ s, w s * (L.map fun i => x i s).prod = 0 := by
  simpa only [moment,prod_empty,mul_one] using
    walls.vanish forms ∅ L (by rw [card_empty,zero_add]; exact size)

/-- The fourth moment identity used by the five-dimensional shell. -/
theorem WallCancellation.four (walls : WallCancellation x w 4)
    (forms : MomentForms x 4) (a b c e : I) :
    ∑ s, w s * (x a s * x b s) * x c s * x e s = 0 := by
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using
    walls.moments forms [a,b,c,e] (by simp)

/-- Supply Shell.four directly from the other shell coordinate fields
and the two incident chamber terms at each wall. -/
theorem four_of_walls (walls : WallCancellation x w 4)
    (size : ∀ s, (univ.filter fun i => 0 < x i s).card +
      (univ.filter fun i => x i s < 0).card = 5)
    (F : Submodule ℝ (I → ℝ))
    (const : ∀ f ∈ F, ∃ c, ∀ s, eval x f s = c)
    (coord : ∀ s i, x i s ≠ 0 → ∃ f ∈ F, f i = 1 ∧
      ∀ j, x j s ≠ 0 → j ≠ i → f j = 0) :
    ∀ a b c e, ∑ s, w s * (x a s * x b s) * x c s * x e s = 0 :=
  walls.four (MomentForms.of_coord (fun s => (raysAt_card s).trans (size s)) F const coord)

end SixFlags.Trace
