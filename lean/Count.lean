import Walk

noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module

namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {g : Grading L d} (r : g.Realization E)
  (A B : Finset L) (R : L → L → Prop)

abbrev P2 (α : Type) := Σ _ : α × α, α
abbrev P3 (α : Type) := Σ _ : P2 α, α
abbrev P4 (α : Type) := Σ _ : P3 α, α
def two : Finset (P2 L) :=
  (edgeSet A B R).sigma fun e => (up A R e.2).erase e.1
def threeSteps : Finset (P3 L) :=
  (two A B R).sigma fun e => (down B R e.2).erase e.1.2
def walks : Finset (P4 L) :=
  (threeSteps A B R).sigma fun e => finish r A R e.1.1.1 e.1.2 e.2

def ends (p : P4 L) := (p.1.1.1.1, p.2)
def inner (p : P4 L) := (p.1.1.1.2,p.1.2)

omit [FiniteDimensional ℝ E] in
theorem read {x a y b z : L} :
    (⟨⟨⟨(x,a),y⟩,b⟩,z⟩ : P4 L) ∈ walks r A B R ↔
      (((((x ∈ A ∧ a ∈ B) ∧ R x a) ∧ (y ≠ x ∧ y ∈ A ∧ R y a)) ∧
      (b ≠ a ∧ b ∈ B ∧ R y b)) ∧ ((z ∈ A ∧ R z b) ∧ ¬plane r z ≤ plane r x ⊔ plane r y)) := by
  simp only [walks,threeSteps,two,edgeSet,up,down,finish,mem_sigma,mem_erase,mem_filter,mem_product]

variable {k : ℕ} (hA : ∀ i ∈ A, g.rk i = k+1)
  (hB : ∀ i ∈ B, g.rk i = k) (ord : ∀ x a, R x a → a ≤ x)

include hA hB ord in
theorem upper : (walks r A B R).card ≤ A.card * A.card * 4 := by
  have ep : Set.MapsTo (ends (L:=L)) (walks r A B R : Set (P4 L)) ((A ×ˢ A : Finset (L × L)) : Set (L × L)) := by
    rintro ⟨⟨⟨⟨x,a⟩,y⟩,b⟩,z⟩ h
    obtain ⟨⟨⟨⟨⟨hx,_⟩,_⟩,_⟩,_⟩,⟨hz,_⟩,_⟩ := (read r A B R).mp h
    exact mem_product.mpr ⟨hx,hz⟩
  rw [card_eq_sum_card_fiberwise ep,← card_product,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨x,z⟩ hxz
  obtain ⟨hx,hz⟩ := mem_product.mp hxz
  let s := (walks r A B R).filter (fun p => ends p = (x,z))
  change s.card ≤ 4
  have facts : ∀ p ∈ s, finrank ℝ (plane r x ⊔ plane r z : Submodule ℝ E) = k+3 ∧
      inner p ∈ (options r B x z ×ˢ options r B z x) ∧ p.1.1.2 = (inner p).1 ⊔ (inner p).2 := by
    rintro ⟨⟨⟨⟨x',a⟩,y⟩,b⟩,z'⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    change (x',z') = (x,z) at he
    cases he
    obtain ⟨⟨⟨⟨⟨hx,ha⟩,ax⟩,yx,hy,ay⟩,ba,hb,bb⟩,⟨hz,bz⟩,e⟩ := (read r A B R).mp hp
    have a1 := ord _ _ ax
    have a2 := ord _ _ ay
    have b1 := ord _ _ bb
    have b2 := ord _ _ bz
    obtain ⟨dim,l⟩ := decode r (hA _ hx) (hA _ hy) (hA _ hz) (hB _ ha) (hB _ hb)
      a1 a2 b1 b2 yx.symm ba.symm e
    refine ⟨dim,mem_product.mpr ⟨mem_filter.mpr ⟨ha,a1,l.le.trans inf_le_left⟩,
      mem_filter.mpr ⟨hb,b2,?_⟩⟩,?_⟩
    · exact (inf_comm _ _).le.trans (l.le.trans inf_le_right)
    · have t := g.strict (show a < a ⊔ b from le_sup_left.lt_of_not_ge
        (fun h => peer ((hB _ hb).trans (hB _ ha).symm) ba (le_sup_right.trans h)))
      have l' := sup_le a2 b1
      have t' := g.strict.monotone l'
      have := hA _ hy
      have := hB _ ha
      exact (g.eq_rank l' (by omega)).symm
  rcases s.eq_empty_or_nonempty with he|⟨p,hp⟩
  · simp [he]
  have dim := (facts p hp).1
  have q := few r B x z hB (hA x hx) (hA z hz) dim.le
  rw [sup_comm] at dim
  have w := few r B z x hB (hA z hz) (hA x hx) dim.le
  apply le_trans _ (show (options r B x z ×ˢ options r B z x).card ≤ 4 by
    rw [card_product]; exact Nat.mul_le_mul q w)
  refine card_le_card_of_injOn inner (fun t ht => (facts t ht).2.1) ?_
  rintro ⟨⟨⟨⟨x₁,a₁⟩,y₁⟩,b₁⟩,z₁⟩ h₁ ⟨⟨⟨⟨x₂,a₂⟩,y₂⟩,b₂⟩,z₂⟩ h₂ he
  have v₁ := (facts _ h₁).2.2
  have v₂ := (facts _ h₂).2.2
  have eq := (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
  change (x₁,z₁) = (x₂,z₂) at eq
  change (a₁,b₁) = (a₂,b₂) at he
  cases eq
  cases he
  change y₁ = _ at v₁
  have ny : y₁ = y₂ := v₁.trans v₂.symm
  cases ny
  rfl

end Seven
