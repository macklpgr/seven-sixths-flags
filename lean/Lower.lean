import Count
noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module

namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {g : Grading L d} (r : g.Realization E)
  (A B : Finset L) (R : L → L → Prop)

theorem extend_count {α β : Type} (s : Finset α) (f : α → Finset β) (i j : ℕ)
    (h : ∀ x ∈ s, i ≤ j * (f x).card) :
    s.card * i ≤ j * (s.sigma (α:=fun _ => β) f).card := by
  rw [card_sigma,mul_sum,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem lower {k i m n : ℕ} (hA : ∀ x ∈ A, g.rk x = k+1)
    (hB : ∀ a ∈ B, g.rk a = k) (ord : ∀ x a, R x a → a ≤ x)
    (hi : 16*(m+n) < i) (s : i ≤ 2 * (edgeSet A B R).card)
    (du : ∀ a ∈ B, i ≤ 4*m*(up A R a).card)
    (dd : ∀ x ∈ A, i ≤ 4*n*(down B R x).card) :
    i^4 ≤ 1024*m^2*n*(walks r A B R).card := by
  have ex : ∀ a c j : ℕ, 16*a < i → i ≤ 4*a*c → c ≤ j+2 → i ≤ 8*a*j := by
    intro a c j h1 h2 h3
    have := Nat.mul_le_mul_left (4*a) h3
    linarith
  have q : (edgeSet A B R).card * i ≤ 8*m*(two A B R).card := by
    unfold two
    apply extend_count
    rintro ⟨x,a⟩ he
    simp only [edgeSet,mem_filter,mem_product] at he
    obtain ⟨⟨hx,ha⟩,h⟩ := he
    apply ex m _ _ (by omega) (du a ha)
    rw [card_erase_of_mem (show x ∈ up A R a from mem_filter.mpr ⟨hx,h⟩)]
    omega
  have t : (two A B R).card * i ≤ 8*n*(threeSteps A B R).card := by
    unfold threeSteps
    apply extend_count
    rintro ⟨⟨x,a⟩,y⟩ he
    simp only [two,edgeSet,up,mem_sigma,mem_filter,mem_product,mem_erase] at he
    obtain ⟨⟨⟨_,ha⟩,_⟩,_,hy,h⟩ := he
    apply ex n _ _ (by omega) (dd y hy)
    rw [card_erase_of_mem (show a ∈ down B R y from mem_filter.mpr ⟨ha,h⟩)]
    omega
  have u : (threeSteps A B R).card * i ≤ 8*m*(walks r A B R).card := by
    unfold walks
    apply extend_count
    rintro ⟨⟨⟨x,a⟩,y⟩,b⟩ he
    simp only [threeSteps,two,edgeSet,up,down,mem_sigma,mem_filter,mem_product,mem_erase] at he
    obtain ⟨⟨⟨⟨hx,ha⟩,ax⟩,yx,hy,ay⟩,_,hb,bb⟩ := he
    exact ex m _ _ (by omega) (du b hb) (many_finish r A B R hA hB ord hx hy ha hb ax ay bb yx.symm)
  calc
    i^4 = i*i*i*i := by ring
    _ ≤ 2 * (edgeSet A B R).card*i*i*i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s))
    _ = 2 * ((edgeSet A B R).card*i)*i*i := by ring
    _ ≤ 2 * (8*m*(two A B R).card)*i*i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q))
    _ = 16*m*((two A B R).card*i)*i := by ring
    _ ≤ 16*m*(8*n*(threeSteps A B R).card)*i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t)
    _ = 128*m*n*((threeSteps A B R).card*i) := by ring
    _ ≤ 128*m*n*(8*m*(walks r A B R).card) := Nat.mul_le_mul_left _ u
    _ = _ := by ring

end Seven
