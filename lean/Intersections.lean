import Final

/-! The intersecting polygon pairs in Lemma 2. The peeled graph supplies
walks, but the charges use the original selections on its polygons. -/
noncomputable section
open scoped Classical
open Kalai SixFlags.Sweep Finset Submodule Module

namespace Seven

variable {L E : Type} [Lattice L] [BoundedOrder L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 7} (r : g.Realization E)
  (A B : Finset L) (R : L → L → Prop)

/-- Ordered pairs of polygons whose spans meet in a line. -/
def meeting :=
  (A ×ˢ A).filter fun p => finrank ℝ (plane r p.1 ⊔ plane r p.2 : Submodule ℝ E) = 5

/-- Keep the actual endpoint restriction when counting walks. -/
theorem upperMeeting (hA : ∀ x ∈ A, g.rk x = 3)
    (hB : ∀ a ∈ B, g.rk a = 2) (ord : ∀ x a, R x a → a ≤ x) :
    (walks r A B R).card ≤ 4 * (meeting r A).card := by
  have data : ∀ p ∈ walks r A B R, ends p ∈ meeting r A ∧
      inner p ∈ options r B (ends p).1 (ends p).2 ×ˢ options r B (ends p).2 (ends p).1 := by
    rintro ⟨⟨⟨⟨x,a⟩,y⟩,b⟩,z⟩ hp
    obtain ⟨⟨⟨⟨⟨hx,ha⟩,ax⟩,yx,hy,ay⟩,ba,hb,bb⟩,⟨hz,bz⟩,e⟩ := (read r A B R).mp hp
    obtain ⟨dim,l⟩ := decode r (k:=2) (hA _ hx) (hA _ hy) (hA _ hz) (hB _ ha) (hB _ hb)
      (ord _ _ ax) (ord _ _ ay) (ord _ _ bb) (ord _ _ bz) yx.symm ba.symm e
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,dim⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨ha,ord _ _ ax,l.le.trans inf_le_left⟩,
      mem_filter.mpr ⟨hb,ord _ _ bz,(inf_comm _ _).le.trans (l.le.trans inf_le_right)⟩⟩⟩
  have ep : Set.MapsTo (ends (L:=L)) (walks r A B R) (meeting r A) :=
    fun p hp => (data p hp).1
  rw [card_eq_sum_card_fiberwise ep, mul_comm 4, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  rintro ⟨x,z⟩ h
  obtain ⟨hs,dim⟩ := mem_filter.mp h
  obtain ⟨hx,hz⟩ := mem_product.mp hs
  apply le_trans _ (show (options r B x z ×ˢ options r B z x).card ≤ 4 by
    rw [card_product]
    have q := few r B x z hB (hA _ hx) (hA _ hz) dim.le
    change finrank ℝ (plane r x ⊔ plane r z : Submodule ℝ E) = 5 at dim
    rw [sup_comm] at dim
    exact Nat.mul_le_mul q (few r B z x hB (hA _ hz) (hA _ hx) dim.le))
  apply card_le_card_of_injOn inner
  · intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    have hit := (data _ hp).2
    rw [e] at hit
    exact hit
  rintro ⟨⟨⟨⟨x₁,a₁⟩,y₁⟩,b₁⟩,z₁⟩ h₁ ⟨⟨⟨⟨x₂,a₂⟩,y₂⟩,b₂⟩,z₂⟩ h₂ he
  have eq := (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
  change (x₁,z₁) = (x₂,z₂) at eq
  change (a₁,b₁) = (a₂,b₂) at he
  cases eq
  cases he
  obtain ⟨⟨⟨⟨⟨_,ha⟩,_⟩,_,hy,ay⟩,ba,hb,by₁⟩,_⟩ := (read r A B R).mp (mem_filter.mp h₁).1
  obtain ⟨⟨⟨_,_,hy',ay'⟩,_,_,by₂⟩,_⟩ := (read r A B R).mp (mem_filter.mp h₂).1
  have mid := unique_mid (k:=2) (hA _ hy) (hA _ hy') (hB _ ha) (hB _ hb)
    (ord _ _ ay) (ord _ _ ay') (ord _ _ by₁) (ord _ _ by₂) ba.symm
  cases mid
  rfl

/-- The side of the first polygon must avoid the span of the second. -/
def across (p : L × L) (a : L) : Prop :=
  R p.1 a ∧ plane r a ⊓ plane r p.2 = ⊥

/-- At most two original sides of the first polygon fail the avoidance test. -/
theorem manyAcross (hA : ∀ x ∈ A, g.rk x = 3)
    (hB : ∀ a ∈ B, g.rk a = 2) (ord : ∀ x a, R x a → a ≤ x)
    (p : L × L) (hp : p ∈ meeting r A) :
    (down B R p.1).card ≤ (B.filter (across r R p)).card + 2 := by
  obtain ⟨hs,dim⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have x := hA _ hx
  have y := hA _ hy
  let T := plane r p.1 ⊓ plane r p.2
  have line : finrank ℝ T = 1 := by
    have h := finrank_sup_add_finrank_inf_eq (plane r p.1) (plane r p.2)
    rw [dim,plane_rank,plane_rank,x,y] at h
    unfold T
    omega
  apply le_trans _ (Nat.add_le_add_left (few r B p.1 p.2 hB x y dim.le) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro a ha
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  by_cases t : plane r a ⊓ plane r p.2 = ⊥
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha,h,t⟩))
  have d := finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr t)
  rw [finrank_bot] at d
  have eq := eq_of_le_of_finrank_le (inf_le_inf (plane_le r (ord _ _ h)) (le_refl (plane r p.2)))
    (line.le.trans d)
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha,ord _ _ h,eq.ge.trans inf_le_left⟩))

/-- For a fixed side, group second polygons by the five-space they generate
with it. Use a trivial count on the small groups and charge the other groups
to the original edges. Here j/d is a lower bound on the original lengths. -/
theorem atSide (hA : ∀ x ∈ A, g.rk x = 3)
    (hB : ∀ a ∈ B, g.rk a = 2) (ord : ∀ x a, R x a → a ≤ x)
    (sec : ∀ (W : Submodule ℝ E) (S : Finset L), finrank ℝ W = 5 → S ⊆ A →
      (∀ x ∈ S, plane r x ≤ W) →
      ∑ x ∈ S, (down B R x).card ≤ 12 * (S.biUnion (down B R)).card)
    (j d : ℕ) (long : ∀ x ∈ A, j ≤ d * (down B R x).card)
    (a : L) (ha : a ∈ B) :
    ∃ heavy, ((meeting r A).filter fun p => across r R p a).card ≤ 2*A.card + heavy ∧
      j*heavy ≤ 36*d*B.card*(up A R a).card := by
  let Y := A.filter fun y => plane r a ⊓ plane r y = ⊥
  let spanOf (y : L) := plane r a ⊔ plane r y
  let spaces := Y.image spanOf
  let H (W : Submodule ℝ E) := Y.filter fun y => spanOf y = W
  let U (W : Submodule ℝ E) := (H W).biUnion (down B R)
  let X := up A R a
  let k (W : Submodule ℝ E) := (inside r X W).card
  let rich := fun W => 3 ≤ k W
  let cost := fun W => k W * (H W).card
  have sc : ∀ y ∈ Y, finrank ℝ (spanOf y) = 5 := by
    intro y hy
    obtain ⟨hy,t⟩ := mem_filter.mp hy
    have e := finrank_sup_add_finrank_inf_eq (plane r a) (plane r y)
    rw [t,finrank_bot,plane_rank,plane_rank,hA _ hy,hB _ ha] at e
    unfold spanOf
    omega
  have dim : ∀ W ∈ spaces, finrank ℝ W = 5 := by
    intro W hW
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hW
    exact sc _ hy
  have counted :
      ((meeting r A).filter fun p => across r R p a).card ≤ ∑ W ∈ spaces, cost W := by
    have into : Set.MapsTo (fun p : L × L => spanOf p.2)
        ((meeting r A).filter fun p => across r R p a) spaces := by
      intro p hp
      obtain ⟨hp,_,sk⟩ := mem_filter.mp hp
      exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,sk⟩)
    rw [card_eq_sum_card_fiberwise into]
    apply sum_le_sum
    intro W hw
    change _ ≤ (inside r X W).card * (H W).card
    rw [← card_product]
    apply card_le_card
    rintro ⟨x,y⟩ hp
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    obtain ⟨h,ax,sk⟩ := mem_filter.mp hp
    obtain ⟨hs,e⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hs
    have inH : y ∈ H W := mem_filter.mpr ⟨mem_filter.mpr ⟨hy,sk⟩,eq⟩
    have w : W ≤ plane r x ⊔ plane r y := by
      rw [← eq]
      exact sup_le_sup_right (plane_le r (ord _ _ ax)) _
    have m := eq_of_le_of_finrank_le w (e.le.trans (dim _ hw).ge)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,ax⟩,le_sup_left.trans m.ge⟩,inH⟩
  have small : ∑ W ∈ spaces with ¬rich W, cost W ≤ 2*A.card := by
    have h : ∑ W ∈ spaces with ¬rich W, (H W).card ≤ A.card := by
      unfold H
      rw [sum_card_fiberwise_eq_card_filter]
      exact (card_filter_le _ _).trans (card_filter_le _ _)
    apply le_trans _ (Nat.mul_le_mul_left 2 h)
    rw [mul_sum]
    apply sum_le_sum
    intro W hw
    have hn : ¬ 3 ≤ k W := (mem_filter.mp hw).2
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨∑ W ∈ spaces with rich W, cost W,?_,?_⟩
  · rw [← sum_filter_add_sum_filter_not spaces rich,add_comm] at counted
    exact counted.trans (Nat.add_le_add_right small _)
  have hw : ∀ W, ∀ y ∈ H W, plane r y ≤ W := by
    intro W y hy
    rw [← (mem_filter.mp hy).2]
    exact le_sup_right
  have subA : ∀ W, H W ⊆ A := fun _ _ hy => (mem_filter.mp (mem_filter.mp hy).1).1
  apply charge r X B a (spaces.filter rich) U (fun W => (H W).card) d j (hB _ ha) hB
  · intro W _ c hc
    obtain ⟨y,hy,hyc⟩ := mem_biUnion.mp hc
    have h : plane r c ≤ plane r y := plane_le r (ord _ _ (mem_filter.mp hyc).2)
    exact bot_unique ((inf_le_inf_left _ h).trans (mem_filter.mp (mem_filter.mp hy).1).2.le)
  · exact fun x hx => ord _ _ (mem_filter.mp hx).2
  · exact fun x hx => hA _ (mem_filter.mp hx).1
  · intro W hW
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hW).1
    exact le_sup_left
  · intro W _ c hc
    obtain ⟨y,hy,hyc⟩ := mem_biUnion.mp hc
    exact (plane_le r (ord _ _ (mem_filter.mp hyc).2)).trans (hw _ _ hy)
  · intro W _ c hc
    obtain ⟨_,_,hyc⟩ := mem_biUnion.mp hc
    exact (mem_filter.mp hyc).1
  · exact fun W hW => dim _ (mem_filter.mp hW).1
  · exact fun W hW => (mem_filter.mp hW).2
  · intro W hW
    have h := sum_le_sum (s:=H W) (fun y hy => long y (subA W hy))
    rw [sum_const,smul_eq_mul,← Finset.mul_sum,mul_comm _ j] at h
    apply h.trans
    have t := sec W (H W) (dim _ (mem_filter.mp hW).1) (subA _) (hw _)
    exact (Nat.mul_le_mul_left d t).trans_eq (by unfold U; ring)

omit [Lattice L] [BoundedOrder L] in
/-- Sum the original degrees of the large polygons at each side. -/
private theorem sumUp (X : Finset L) (hx : X ⊆ A) :
    ∑ a ∈ B, (up X R a).card ≤ (edgeSet A B R).card := by
  have h : (B.sigma (α:=fun _ => L) (up X R)).card ≤ (edgeSet A B R).card := by
    apply card_le_card_of_injOn (fun p => (p.2,p.1))
    · rintro ⟨a,x⟩ hp
      obtain ⟨ha,hu⟩ := mem_sigma.mp hp
      obtain ⟨h,xr⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx h,ha⟩,xr⟩
    · rintro ⟨a,x⟩ _ ⟨b,y⟩ _ e
      change (x,a) = (y,b) at e
      cases e
      rfl
  rw [card_sigma] at h
  exact h

/-- Count triples (first polygon, second polygon, selected side) first by
their polygon pair, then by their side. The section estimate is needed only
for the original selections on the large polygons. -/
theorem countMeeting (hA : ∀ x ∈ A, g.rk x = 3)
    (hB : ∀ a ∈ B, g.rk a = 2) (ord : ∀ x a, R x a → a ≤ x)
    (sec : ∀ (W : Submodule ℝ E) (S : Finset L), finrank ℝ W = 5 → S ⊆ A →
      (∀ x ∈ S, plane r x ≤ W) →
      ∑ x ∈ S, (down B R x).card ≤ 12 * (S.biUnion (down B R)).card)
    (X : Finset L) (hx : X ⊆ A) (j : ℕ) (ej : j = (edgeSet A B R).card)
    (big : 16 * (B.card + A.card) < j)
    (long : ∀ x ∈ X, j ≤ 4*(B.card+A.card) * (down B R x).card) :
    ∃ b heavy,
      j*(meeting r X).card ≤ 8*(B.card+A.card)*b ∧
      b ≤ 2*B.card*A.card + heavy ∧
      j*heavy ≤ 36*(4*(B.card+A.card))*B.card*j := by
  let M := B.card + A.card
  have rx : ∀ x ∈ X, g.rk x = 3 := fun x h => hA x (hx h)
  let sideCount (a : L) := ((meeting r X).filter fun p => across r R p a).card
  have estimates : ∀ a ∈ B, ∃ heavy, sideCount a ≤ 2*X.card + heavy ∧
      j*heavy ≤ 36*(4*M)*B.card*(up X R a).card := by
    intro a ha
    apply atSide r X B R rx hB ord _ j _ long a ha
    intro W S dw hs
    exact sec W S dw (hs.trans hx)
  choose! heavy light rich using estimates
  refine ⟨∑ a ∈ B, sideCount a, ∑ a ∈ B, heavy a,?_,?_,?_⟩
  · have switch : ∑ a ∈ B, sideCount a =
        ∑ p ∈ meeting r X, (B.filter (across r R p)).card := by
      simp only [sideCount,card_filter]
      exact sum_comm
    rw [switch,mul_comm j,← smul_eq_mul,← sum_const,mul_sum]
    apply sum_le_sum
    intro p hp
    have h := manyAcross r X B R rx hB ord p hp
    have l := long p.1 (mem_product.mp (mem_filter.mp hp).1).1
    have q := Nat.mul_le_mul_left (4*(B.card+A.card)) h
    linarith
  · have h := sum_le_sum light
    rw [sum_add_distrib,sum_const,smul_eq_mul] at h
    apply h.trans
    apply Nat.add_le_add_right
    rw [← mul_assoc,mul_comm B.card 2]
    exact Nat.mul_le_mul_left _ (card_le_card hx)
  · have h := sum_le_sum rich
    rw [← Finset.mul_sum,← Finset.mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ ((sumUp A B R X hx).trans_eq ej.symm))

/-- Lemma 2 from the section inequality on selected sides. The incidence
relation can be any subgraph satisfying that local inequality. -/
theorem lemmaTwo (hA : ∀ x ∈ A, g.rk x = 3)
    (hB : ∀ a ∈ B, g.rk a = 2) (ord : ∀ x a, R x a → a ≤ x)
    (sec : ∀ (W : Submodule ℝ E) (S : Finset L), finrank ℝ W = 5 → S ⊆ A →
      (∀ x ∈ S, plane r x ≤ W) →
      ∑ x ∈ S, (down B R x).card ≤ 12 * (S.biUnion (down B R)).card) :
    (edgeSet A B R).card ^ 5 ≤ 4784128 * (B.card + A.card)^6 := by
  let j := (edgeSet A B R).card
  let M := B.card + A.card
  by_cases hi : 16*M < j
  · obtain ⟨⟨x,a⟩,he⟩ := card_pos.mp (Nat.zero_lt_of_lt hi)
    have h := mem_product.mp (mem_filter.mp he).1
    obtain ⟨X,hx,Y,hy,s,du,dd⟩ := peel A B R j _ _ rfl rfl rfl
      (card_pos.mpr ⟨_,h.2⟩) (card_pos.mpr ⟨_,h.1⟩)
    have rx : ∀ x ∈ X, g.rk x = 3 := fun x h => hA x (hx h)
    have ry : ∀ a ∈ Y, g.rk a = 2 := fun a h => hB a (hy h)
    have long : ∀ x ∈ X, j ≤ 4*M*(down B R x).card := by
      intro x h
      apply (dd x h).trans
      apply Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left _ _))
      exact card_le_card (filter_subset_filter _ hy)
    obtain ⟨b,heavy,lo,cost,rich⟩ := countMeeting r A B R hA hB ord sec X hx j rfl hi long
    apply sectionPower B.card A.card j (meeting r X).card b (walks r X Y R).card heavy
    intro _
    refine ⟨lo,cost,rich,?_,upperMeeting r X Y R rx ry ord⟩
    apply (lower r X Y R (k:=2) rx ry ord hi s du dd).trans
    have m : B.card ≤ M := Nat.le_add_right _ _
    have n : A.card ≤ M := Nat.le_add_left _ _
    rw [mul_assoc 1024,show M^3 = M^2*M by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left m _) n))
  · exact sectionPower B.card A.card j 0 0 0 0 (fun h => (hi h).elim)

end Seven
