import Six.Inertia

/-! Count negative localization weights by the singleton sets of positive
and negative coordinates. Only one direction of the shelling criterion
is needed, so no exact formula for the number of singletons is assumed. -/
noncomputable section
open Finset Module
namespace SixFlags.Stress
variable {I J : Type} [Fintype I] [Fintype J]

def posRays (x : J → I → ℝ) (s : I) := univ.filter fun j => 0 < x j s

def negRays (x : J → I → ℝ) (s : I) := univ.filter fun j => x j s < 0

omit [Fintype I] [Fintype J] in
private theorem new_column (x : J → I → ℝ) (o : I → ℝ) (P : I → Finset J)
    (active : ∀ t j, j ∈ P t → x j t ≠ 0)
    (new : ∀ s t, o s < o t → ∃ j ∈ P t, x j s = 0)
    (t : I) (ht : (P t).card = 1) :
    ∃ j, x j t ≠ 0 ∧ ∀ s, o s < o t → x j s = 0 := by
  obtain ⟨j,hj⟩ := card_eq_one.mp ht
  refine ⟨j,active t j (by rw [hj]; exact mem_singleton_self j),fun s lt => ?_⟩
  obtain ⟨k,hk,e⟩ := new s t lt
  rw [hj,mem_singleton] at hk
  exact hk ▸ e

private theorem singleton_count (x : J → I → ℝ) (o : I → ℝ) (P : I → Finset J)
    (inj : Function.Injective o)
    (active : ∀ t j, j ∈ P t → x j t ≠ 0)
    (new : ∀ s t, o s < o t → ∃ j ∈ P t, x j s = 0)
    (c : I) (empty : P c = ∅) (F : Finset J) (onF : ∀ j ∈ F, x j c ≠ 0) :
    (univ.filter fun t => (P t).card = 1).card ≤ Fintype.card J - F.card := by
  classical
  let S := univ.filter fun t => (P t).card = 1
  have pick (t : S) : ∃ j, x j t ≠ 0 ∧ ∀ s, o s < o t → x j s = 0 :=
    new_column x o P active new t.val (mem_filter.mp t.property).2
  choose j live old using pick
  have first (t : S) : o c < o t := by
    rcases lt_trichotomy (o c) (o t) with lt|eq|lt
    · exact lt
    · have eq' : t.val = c := inj eq.symm
      have h := (mem_filter.mp t.property).2
      rw [eq',empty,card_empty] at h
      contradiction
    obtain ⟨k,hk,_⟩ := new _ _ lt
    rw [empty] at hk
    exact False.elim (notMem_empty k hk)
  let ray : S → {r // r ∉ F} :=
    fun t => ⟨j t,fun h => onF _ h (old t c (first t))⟩
  have one : Function.Injective ray := by
    intro s t h
    have eq : j s = j t := congrArg Subtype.val h
    rcases lt_trichotomy (o s) (o t) with lt|eqo|lt
    · exact False.elim (live s (eq.symm ▸ old t _ lt))
    · exact Subtype.ext (inj eqo)
    exact False.elim (live t (eq ▸ old s _ lt))
  have h := Fintype.card_le_of_injective ray one
  rw [Fintype.card_coe,Fintype.card_subtype_compl,Fintype.card_coe] at h
  exact h

/-- A triangular family of evaluated columns is independent on its
diagonal set. Use the earliest nonzero coefficient in a dependence. -/
theorem triangular_finrank (U : Submodule ℝ (I → ℝ)) (o : I → ℝ)
    (inj : Function.Injective o) (S : Finset I)
    (tri : ∀ t ∈ S, ∃ v ∈ U, v t ≠ 0 ∧ ∀ s, o s < o t → v s = 0) :
    S.card ≤ finrank ℝ U := by
  classical
  have col (t : S) : ∃ v : U, v.val t ≠ 0 ∧ ∀ s, o s < o t → v.val s = 0 := by
    obtain ⟨v,hv,h⟩ := tri t.val t.property
    exact ⟨⟨v,hv⟩,h⟩
  choose v diag vanish using col
  have li : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h t
    by_contra gt
    obtain ⟨s,hs,m⟩ := (univ.filter fun i => g i ≠ 0).exists_min_image
      (fun i => o i.val) ⟨t,mem_filter.mpr ⟨mem_univ _,gt⟩⟩
    let ev : U →ₗ[ℝ] ℝ := (LinearMap.proj s.val).comp U.subtype
    have eq := congrArg ev h
    rw [map_sum,map_zero] at eq
    simp only [map_smul,smul_eq_mul] at eq
    change (∑ i, g i * (v i).val s.val) = 0 at eq
    rw [sum_eq_single s _ (fun n => False.elim (n (mem_univ _)))] at eq
    · exact (mul_ne_zero (mem_filter.mp hs).2 (diag s)) eq
    intro i _ ne
    by_cases hi : g i = 0
    · rw [hi,zero_mul]
    have hle : o s.val ≤ o i.val := m i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have lt := hle.lt_of_ne (fun e => ne (Subtype.ext (inj e.symm)))
    rw [vanish i _ lt,mul_zero]
  simpa only [Fintype.card_coe] using li.fintype_card_le_finrank

omit [Fintype J] in
private theorem singleton_rank (x : J → I → ℝ) (o : I → ℝ) (P : I → Finset J)
    (inj : Function.Injective o)
    (active : ∀ t j, j ∈ P t → x j t ≠ 0)
    (new : ∀ s t, o s < o t → ∃ j ∈ P t, x j s = 0)
    (c : I) (empty : P c = ∅)
    (U : Submodule ℝ (I → ℝ)) (one : (1 : I → ℝ) ∈ U) (cols : ∀ j, x j ∈ U) :
    (univ.filter fun t => (P t).card = 1).card + 1 ≤ finrank ℝ U := by
  classical
  have notin : c ∉ univ.filter fun t => (P t).card = 1 := by simp [empty]
  rw [← card_insert_of_notMem notin]
  apply triangular_finrank U o inj
  intro t ht
  rcases mem_insert.mp ht with h|h
  · subst t
    refine ⟨1,one,one_ne_zero,fun s lt => ?_⟩
    obtain ⟨j,hj,_⟩ := new s c lt
    rw [empty] at hj
    exact False.elim (notMem_empty _ hj)
  obtain ⟨j,hj⟩ := new_column x o P active new t (mem_filter.mp h).2
  exact ⟨x j,cols j,hj⟩

/-- For each sign, cones with one coordinate of that sign inject into
rays outside the initial cone in the corresponding order. The stronger
second inequality retains the forward singleton count for the index test. -/
theorem localization_signs (x : J → I → ℝ) (o w : I → ℝ)
    (inj : Function.Injective o)
    (shell : ∀ s t, o s < o t →
      (∃ j ∈ posRays x t, x j s = 0) ∧ (∃ j ∈ negRays x s, x j t = 0))
    (four : ∀ s, (posRays x s).card + (negRays x s).card = 4)
    (sign : ∀ s, w s < 0 ↔ (posRays x s).card = 1 ∨ (posRays x s).card = 3)
    (first last : I) (start : posRays x first = ∅) (stop : negRays x last = ∅) :
    (univ.filter fun s => w s < 0).card ≤ 2 * (Fintype.card J - 4) ∧
    (univ.filter fun s => w s < 0).card + 4 ≤
      (univ.filter fun s => (posRays x s).card = 1).card + Fintype.card J := by
  classical
  have pos (t j) (hj : j ∈ posRays x t) : x j t ≠ 0 := (mem_filter.mp hj).2.ne'
  have neg (t j) (hj : j ∈ negRays x t) : x j t ≠ 0 := (mem_filter.mp hj).2.ne
  have f := four first
  have l := four last
  rw [start,card_empty,zero_add] at f
  rw [stop,card_empty,add_zero] at l
  have lower := card_le_univ (negRays x first)
  rw [f] at lower
  have a := singleton_count x o (posRays x) inj pos
    (fun s t h => (shell s t h).1) first start (negRays x first) (neg first)
  have b := singleton_count x (fun i => -o i) (negRays x)
    (fun _ _ e => inj (neg_injective e)) neg
    (fun s t h => (shell t s (neg_lt_neg_iff.mp h)).2)
    last stop (posRays x last) (pos last)
  rw [f] at a
  rw [l] at b
  have cover : (univ.filter fun s => w s < 0) ⊆
      (univ.filter fun s => (posRays x s).card = 1) ∪
      (univ.filter fun s => (negRays x s).card = 1) := by
    intro s hs
    apply mem_union.mpr
    rcases (sign s).mp (mem_filter.mp hs).2 with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,by have := four s; omega⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  omega

/-- The dimension bound required by support_inertia. The constant
column and the forward singleton columns suffice for a lower bound
on the dimension of U. No equality in the sign count is needed. -/
theorem localization_index (x : J → I → ℝ) (o w : I → ℝ)
    (inj : Function.Injective o)
    (shell : ∀ s t, o s < o t →
      (∃ j ∈ posRays x t, x j s = 0) ∧ (∃ j ∈ negRays x s, x j t = 0))
    (four : ∀ s, (posRays x s).card + (negRays x s).card = 4)
    (sign : ∀ s, w s < 0 ↔ (posRays x s).card = 1 ∨ (posRays x s).card = 3)
    (first last : I) (start : posRays x first = ∅) (stop : negRays x last = ∅)
    (U : Submodule ℝ (I → ℝ)) (one : (1 : I → ℝ) ∈ U) (cols : ∀ j, x j ∈ U)
    (M : Matrix J J ℝ) (ker : finrank ℝ M.mulVecLin.ker ≤ 4) :
    (univ.filter fun i => w i < 0).card + finrank ℝ M.mulVecLin.ker + 1 ≤
      finrank ℝ U + Fintype.card J := by
  have le := (localization_signs x o w inj shell four sign first last start stop).2
  have rank := singleton_rank x o (posRays x) inj (fun _ _ hj => (mem_filter.mp hj).2.ne')
    (fun s t h => (shell s t h).1) first start U one cols
  omega

end SixFlags.Stress
