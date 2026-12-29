import Lower
import Peel

/-! A bound for arbitrary subgraphs on two consecutive ranks. -/
noncomputable section
open scoped Classical
open Kalai Finset Module
namespace Seven
section
variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {g : Grading L d} (r : g.Realization E)
  (A B : Finset L) (R : L → L → Prop)

include r in
theorem consecutive {k : ℕ} (hA : ∀ x ∈ A, g.rk x = k+1)
    (hB : ∀ a ∈ B, g.rk a = k) (ord : ∀ x a, R x a → a ≤ x) :
    (edgeSet A B R).card ≤ 16*(B.card+A.card) ∨
    (edgeSet A B R).card ^ 4 ≤ 4096*B.card^2*A.card^3 := by
  by_cases low : (edgeSet A B R).card ≤ 16*(B.card+A.card)
  · exact Or.inl low
  right
  have hi := Nat.lt_of_not_ge low
  have hne := card_pos.mp (Nat.zero_lt_of_lt hi)
  obtain ⟨⟨x,a⟩,he⟩ := hne
  have h := mem_product.mp (mem_filter.mp he).1
  obtain ⟨X,hx,Y,hy,s,du,dd⟩ := peel A B R _ _ _ rfl rfl rfl
    (card_pos.mpr ⟨_,h.2⟩) (card_pos.mpr ⟨_,h.1⟩)
  have rx : ∀ x ∈ X, g.rk x = k+1 := fun x l => hA x (hx l)
  have ry : ∀ a ∈ Y, g.rk a = k := fun a l => hB a (hy l)
  apply (lower r X Y R rx ry ord hi s du dd).trans
  have upb := (upper r X Y R rx ry ord).trans
    (Nat.mul_le_mul_right 4 (Nat.mul_le_mul (card_le_card hx) (card_le_card hx)))
  apply (Nat.mul_le_mul_left _ upb).trans
  exact le_of_eq (by ring)

include r in
theorem both {k : ℕ} (hA : ∀ x ∈ A, g.rk x = k+1)
    (hB : ∀ a ∈ B, g.rk a = k) (ord : ∀ x a, R x a → a ≤ x) (hk : k < d) :
    (edgeSet A B R).card ≤ 16*(B.card+A.card) ∨
    (edgeSet A B R).card ^ 4 ≤ 4096*min (B.card^2*A.card^3) (A.card^2*B.card^3) := by
  rcases consecutive r A B R hA hB ord with l|l
  · exact Or.inl l
  let C : Finset (OrderDual L) := B
  let D : Finset (OrderDual L) := A
  let U : OrderDual L → OrderDual L → Prop := fun a x => R x a
  have hC : ∀ a ∈ C, g.dual.rk a = d - (k+1) + 1 := by
    intro a ha
    change d - g.rk (OrderDual.ofDual a) = _
    have := hB _ ha
    change g.rk (OrderDual.ofDual a) = k at this
    omega
  have hD : ∀ x ∈ D, g.dual.rk x = d - (k+1) := by
    intro x hx
    change d - g.rk (OrderDual.ofDual x) = _
    exact congrArg (fun a => d - a) (hA _ hx)
  have eq : (edgeSet A B R).card = (edgeSet C D U).card := by
    apply le_antisymm
    · apply card_le_card_of_injOn (fun (p : L × L) => (OrderDual.toDual p.2, OrderDual.toDual p.1))
      · intro p h
        obtain ⟨hh,h⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hh).symm,h⟩
      · intro p _ q _ he
        exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · apply card_le_card_of_injOn (fun (p : Lᵒᵈ × Lᵒᵈ) => (OrderDual.ofDual p.2,OrderDual.ofDual p.1))
      · intro p h
        obtain ⟨hh,h⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hh).symm,h⟩
      · intro p _ q _ he
        exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  rcases consecutive r.dual C D U hC hD (fun a x h => ord x a h) with w|w
  · left
    rw [eq, Nat.add_comm B.card]
    exact w
  · right
    rcases le_total (B.card^2*A.card^3) (A.card^2*B.card^3) with a|a
    · rw [min_eq_left a,←mul_assoc]; exact l
    · rw [min_eq_right a,eq,←mul_assoc]; exact w
end

/-- Actual exposed faces of any finite homogeneous point set in an open halfspace.
An exposed cone face of rank k is a section face of affine dimension k−1. -/
theorem points {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : ι → E)
    [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]
    (k : ℕ) (hk : k < Exposed.rank v ⊤)
    (A B : Finset (Exposed.Face v))
    (hA : ∀ x ∈ A, Exposed.rank v x = k+1)
    (hB : ∀ a ∈ B, Exposed.rank v a = k) :
    let I := (edgeSet A B (fun x a => a ≤ x)).card
    I ≤ 16*(B.card + A.card) ∨
    I ^ 4 ≤ 4096 * min (B.card^2 * A.card^3) (A.card^2 * B.card^3) :=
  both (Exposed.realization v (r:=Exposed.rank v ⊤) rfl) A B _ (k:=k)
    hA hB (fun _ _ h => h) hk

end Seven
