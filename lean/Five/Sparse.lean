import Kalai.Diamond

/-! Counting exposed pairs of homogeneous points. No topological planarity theorem is assumed. -/
noncomputable section
open scoped Classical
open Finset Module Kalai.Exposed
namespace Barany

theorem transpose {α β : Type} (s : Finset α) (t : Finset β) (r : α → β → Prop) :
    ∑ a ∈ s, (t.filter (r a)).card = ∑ b ∈ t, (s.filter (fun a => r a b)).card := by
  simp only [card_filter]
  rw [sum_comm]

theorem rows {α β : Type} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    {a b : ℕ} (hs : ∀ i ∈ s, a ≤ (t.filter (r i)).card)
    (ht : ∀ j ∈ t, (s.filter (fun i => r i j)).card ≤ b) :
    s.card * a ≤ t.card * b := by
  calc
    _ = ∑ _i ∈ s, a := by simp
    _ ≤ ∑ i ∈ s, (t.filter (r i)).card := sum_le_sum hs
    _ = _ := transpose s t r
    _ ≤ ∑ _j ∈ t, b := sum_le_sum ht
    _ = _ := by simp

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {v : ι → E}

/-- A selected graph, realized by exposed pairs of the configuration. -/
structure Drawing (v : ι → E) (G : Finset (Face v)) (c : ℕ) : Prop where
  one : ∀ i, IsFace v {i}
  two : ∀ Y ∈ G, Y.val.toFinset.card = 2
  color : c = 3 ∨ (c = 2 ∧ ∃ R : ι → Prop, ∀ Y ∈ G, (Y.val.toFinset.filter R).card = 1)

omit [FiniteDimensional ℝ E] in
private theorem rank_le_size (Y : Face v) : rank v Y ≤ Y.val.toFinset.card := by
  have h := finrank_span_le_card (R := ℝ) (v '' Y.val)
  rw [Set.toFinset_image] at h
  exact h.trans card_image_le

omit [Fintype ι] [FiniteDimensional ℝ E] in
private theorem rank_one (i : ι) (h : IsFace v {i}) (hh : E →ₗ[ℝ] ℝ)
    (hv : ∀ j, hh (v j) = 1) : rank v ⟨{i},h⟩ = 1 := by
  have hi : v i ≠ 0 := fun e => by have z := hv i; rw [e,map_zero] at z; exact zero_ne_one z
  change finrank ℝ ↥(Submodule.span ℝ (v '' ({i} : Set ι))) = 1
  rw [Set.image_singleton,finrank_span_singleton hi]

private theorem rank_two {G : Finset (Face v)} {c : ℕ} (D : Drawing v G c)
    (hh : E →ₗ[ℝ] ℝ) (hv : ∀ j, hh (v j) = 1) (Y : Face v) (hy : Y ∈ G) :
    rank v Y = 2 := by
  have h := rank_le_size Y
  rw [D.two Y hy] at h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Y.val.toFinset.card by rw [D.two Y hy]; decide)
  have hl : (⟨{i},D.one i⟩ : Face v) < Y := by
    refine (show (⟨{i},D.one i⟩ : Face v) ≤ Y from
      Set.singleton_subset_iff.mpr (Set.mem_toFinset.mp hi)).lt_of_ne ?_
    intro e
    have h2 := D.two Y hy
    rw [← e] at h2
    simp at h2
  have lt := rank_strict v hl
  rw [rank_one i _ hh hv] at lt
  omega

private theorem two_at (X : Face v) (hx : rank v X = 3)
    {G : Finset (Face v)} {c : ℕ} (D : Drawing v G c)
    (hh : E →ₗ[ℝ] ℝ) (hv : ∀ j, hh (v j) = 1) (i : ι) (hi : i ∈ X.val) :
    ((G.filter (· ≤ X)).filter (fun Y => i ∈ Y.val)).card ≤ 2 := by
  let I : Face v := ⟨{i},D.one i⟩
  have ri : rank v I = 1 := rank_one i _ hh hv
  obtain ⟨A,B,_,he⟩ := diamond v (show I ≤ X from Set.singleton_subset_iff.mpr hi)
    (by omega)
  refine le_trans (card_le_card (t := {A,B}) ?_) card_le_two
  intro Y hy
  obtain ⟨hy0,hiY⟩ := mem_filter.mp hy
  obtain ⟨hy,hYX⟩ := mem_filter.mp hy0
  have yr := rank_two D hh hv Y hy
  have hI : I ≤ Y := Set.singleton_subset_iff.mpr hiY
  have hmem : Y ∈ Set.Ioo I X := ⟨hI.lt_of_ne (fun e => by rw [e] at ri; omega),
    hYX.lt_of_ne (fun e => by rw [e] at yr; omega)⟩
  rw [he] at hmem
  simpa using hmem

private theorem in_plane (X : Face v) (hx : rank v X = 3)
    {G : Finset (Face v)} {c : ℕ} (D : Drawing v G c)
    (hh : E →ₗ[ℝ] ℝ) (hv : ∀ j, hh (v j) = 1) :
    (G.filter (· ≤ X)).card + 2*c ≤ c*X.val.toFinset.card := by
  let U := X.val.toFinset
  let H := G.filter (· ≤ X)
  have k : 3 ≤ U.card := hx ▸ rank_le_size X
  have inX (Y : Face v) (hy : Y ∈ H) : Y ≤ X := (mem_filter.mp hy).2
  have sub (Y : Face v) (hy : Y ∈ H) : U.filter (· ∈ Y.val) = Y.val.toFinset := by
    ext i
    simp only [U,mem_filter,Set.mem_toFinset,and_iff_right_iff_imp]
    exact fun h => inX Y hy h
  have deg := rows H U (fun Y i => i ∈ Y.val) (a := 2) (b := 2)
    (fun Y h => by rw [sub Y h,D.two Y (mem_filter.mp h).1])
    (fun i h => two_at X hx D hh hv i (Set.mem_toFinset.mp h))
  change H.card + 2*c ≤ c*U.card
  rcases D.color with hc | ⟨hc,R,hR⟩
  · subst c; omega
  subst c
  have cross (P : ι → Prop) [DecidablePred P] (hp : ∀ Y ∈ G, (Y.val.toFinset.filter P).card = 1) :
      H.card * 1 ≤ (U.filter P).card * 2 := by
    apply rows H (U.filter P) (fun Y i => i ∈ Y.val)
    · intro Y h
      have eq : (U.filter P).filter (· ∈ Y.val) = Y.val.toFinset.filter P := by
        rw [← sub Y h]
        ext
        simp [and_left_comm,and_comm]
      rw [eq,hp Y (mem_filter.mp h).1]
    · exact fun i h => two_at X hx D hh hv i (Set.mem_toFinset.mp (mem_filter.mp h).1)
  have r := cross R hR
  let P : ι → Prop := fun i => ¬ R i
  have split (Z : Finset ι) : (Z.filter R).card + (Z.filter P).card = Z.card := by
    convert card_filter_add_card_filter_not (s := Z) R using 2
  have b := cross P (fun Y hy => by
    have e := split Y.val.toFinset
    rw [D.two Y hy,hR Y hy] at e
    omega)
  have m := split U
  omega

def Middle (t : ι → ℝ) (X : Face v) (i : ι) : Prop :=
  i ∈ X.val ∧ (∃ j ∈ X.val, t j < t i) ∧ (∃ j ∈ X.val, t i < t j)

omit [FiniteDimensional ℝ E] in
private theorem span_count (t : ι → ℝ) (ht : Function.Injective t) (X : Face v) :
    X.val.toFinset.card ≤ (univ.filter (Middle t X)).card + 2 := by
  let U := X.val.toFinset
  let A := U.filter (fun i => ¬∃ j ∈ X.val, t j < t i)
  let B := U.filter (fun i => ¬∃ j ∈ X.val, t i < t j)
  have a : A.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ht (le_antisymm ?_ ?_)
    · exact le_of_not_gt (fun e => (mem_filter.mp hx).2 ⟨y,Set.mem_toFinset.mp (mem_filter.mp hy).1,e⟩)
    · exact le_of_not_gt (fun e => (mem_filter.mp hy).2 ⟨x,Set.mem_toFinset.mp (mem_filter.mp hx).1,e⟩)
  have b : B.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ht (le_antisymm ?_ ?_)
    · exact le_of_not_gt (fun e => (mem_filter.mp hy).2 ⟨x,Set.mem_toFinset.mp (mem_filter.mp hx).1,e⟩)
    · exact le_of_not_gt (fun e => (mem_filter.mp hx).2 ⟨y,Set.mem_toFinset.mp (mem_filter.mp hy).1,e⟩)
  have sub : U ⊆ univ.filter (Middle t X) ∪ (A ∪ B) := by
    intro i hi
    have hv : i ∈ X.val := Set.mem_toFinset.mp hi
    by_cases h : ∃ j ∈ X.val, t j < t i
    · by_cases k : ∃ j ∈ X.val, t i < t j
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,h,k⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,k⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
  exact le_trans (card_le_card sub) (le_trans (card_union_le _ _)
    (Nat.add_le_add_left (le_trans (card_union_le _ _) (Nat.add_le_add a b)) _))

/-- The only geometric extra input here is a sweep with at most two intermediate
facet occurrences per point. This is proved separately in geometry/Corners.lean. -/
theorem sparse_of_sweep {G : Finset (Face v)} {c : ℕ} (D : Drawing v G c)
    (hh : E →ₗ[ℝ] ℝ) (hv : ∀ j, hh (v j) = 1)
    (hd : finrank ℝ E ≤ 4)
    (sweep : ∃ t : ι → ℝ, Function.Injective t ∧ ∀ i,
     (univ.filter (fun X : Face v => rank v X = 3 ∧ Middle t X i)).card ≤ 2) :
    G.card ≤ c * Fintype.card ι := by
  obtain ⟨t,ht,hc⟩ := sweep
  have cc : c = 2 ∨ c = 3 := D.color.elim Or.inr (fun h => Or.inl h.1)
  have rt : rank v ⊤ ≤ 4 := (Submodule.finrank_le _).trans hd
  by_cases h4 : rank v ⊤ = 4
  · let Fs := univ.filter (fun X : Face v => rank v X = 3)
    have lb (Y : Face v) (hy : Y ∈ G) : 2 ≤ (Fs.filter (Y ≤ ·)).card := by
      have ry := rank_two D hh hv Y hy
      obtain ⟨A,B,hn,he⟩ := diamond v (le_top (a := Y)) (by omega)
      have mem (X : Face v) (h : X ∈ ({A,B} : Set (Face v))) : X ∈ Fs.filter (Y ≤ ·) := by
        rw [← he] at h
        have l := rank_strict v h.1
        have u := rank_strict v h.2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,h.1.le⟩
      exact one_lt_card.mpr ⟨A,mem _ (by simp),B,mem _ (by simp),hn⟩
    have cs (i : ι) : (Fs.filter (fun X => Middle t X i)).card ≤ 2 := by
      simpa only [Fs,filter_filter] using hc i
    have main : G.card * 2 ≤ (Fintype.card ι * 2) * c := by
      calc
        _ = ∑ _Y ∈ G, 2 := by simp
        _ ≤ ∑ Y ∈ G, (Fs.filter (Y ≤ ·)).card := sum_le_sum lb
        _ = ∑ X ∈ Fs, (G.filter (· ≤ X)).card := transpose G Fs (· ≤ ·)
        _ ≤ ∑ X ∈ Fs, (univ.filter (Middle t X)).card * c := by
          refine sum_le_sum fun X hx => ?_
          have a := in_plane X (mem_filter.mp hx).2 D hh hv
          have b := span_count t ht X
          rcases cc with rfl|rfl <;> omega
        _ = (∑ i, (Fs.filter (fun X => Middle t X i)).card) * c := by
          rw [← sum_mul,transpose Fs univ (Middle t)]
        _ ≤ _ := Nat.mul_le_mul_right _ (by
          simpa using sum_le_sum (s := univ) (fun i _ => cs i))
    rw [mul_right_comm, mul_comm (Fintype.card ι) c] at main
    omega
  by_cases h3 : rank v ⊤ = 3
  · have u := in_plane ⊤ h3 D hh hv
    simpa using le_trans (Nat.le_add_right _ (2*c)) u
  have all : G.card ≤ 1 := by
    apply card_le_one.mpr
    have eq (Y : Face v) (hy : Y ∈ G) : Y = ⊤ := by
      have h := rank_two D hh hv Y hy
      exact (le_top : Y ≤ ⊤).eq_of_not_lt (fun e => by have := rank_strict v e; omega)
    exact fun Y hy Z hz => (eq Y hy).trans (eq Z hz).symm
  by_cases h : G.Nonempty
  · obtain ⟨Y,hy⟩ := h
    have u := card_le_univ Y.val.toFinset
    rw [D.two Y hy] at u
    rcases cc with rfl|rfl <;> omega
  simp [not_nonempty_iff_eq_empty.mp h]
end Barany
