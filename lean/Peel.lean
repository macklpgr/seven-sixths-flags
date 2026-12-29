import Walk
noncomputable section
open scoped Classical
open Finset
namespace Seven

variable {L : Type} (A B : Finset L) (R : L → L → Prop)

theorem drop_left {x : L} (hx : x ∈ A) :
    (edgeSet (A.erase x) B R).card + (down B R x).card = (edgeSet A B R).card := by
  let S := edgeSet A B R
  have h : edgeSet (A.erase x) B R = S.filter (fun p => p.1 ≠ x) := by
    ext ⟨u,a⟩
    simp only [S,edgeSet,mem_filter,mem_product,mem_erase]
    tauto
  have q : (S.filter (fun p => p.1 = x)) = ({x} ×ˢ down B R x) := by
    ext ⟨u,a⟩
    simp only [S,edgeSet,down,mem_filter,mem_product,mem_singleton]
    by_cases hu : u = x
    · subst u; simp [hx]
    · simp [hu]
  rw [h,add_comm]
  have t := card_filter_add_card_filter_not (s:=S) (fun p => p.1 = x)
  rw [q,card_product,card_singleton,one_mul] at t
  exact t

theorem drop_right {a : L} (ha : a ∈ B) :
    (edgeSet A (B.erase a) R).card + (up A R a).card = (edgeSet A B R).card := by
  let S := edgeSet A B R
  have h : edgeSet A (B.erase a) R = S.filter (fun p => p.2 ≠ a) := by
    ext ⟨u,b⟩
    simp only [S,edgeSet,mem_filter,mem_product,mem_erase]
    tauto
  have q : (S.filter (fun p => p.2 = a)) = (up A R a ×ˢ {a}) := by
    ext ⟨u,b⟩
    simp only [S,edgeSet,up,mem_filter,mem_product,mem_singleton]
    by_cases hb : b = a
    · subst b; simp [ha]
    · simp [hb]
  rw [h,add_comm]
  have t := card_filter_add_card_filter_not (s:=S) (fun p => p.2 = a)
  rw [q,card_product,card_singleton,mul_one] at t
  exact t

theorem peel (i m n : ℕ)
    (hi : i = (edgeSet A B R).card) (hm : m = B.card) (hn : n = A.card) (pm : 0 < m) (pn : 0 < n) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      i ≤ 2 * (edgeSet X Y R).card ∧
      (∀ a ∈ Y, i ≤ 4*m*(up X R a).card) ∧
      (∀ x ∈ X, i ≤ 4*n*(down Y R x).card) := by
  let w (p : Finset L × Finset L) :=
    4*m*n*(edgeSet p.1 p.2 R).card + i*m*(n-p.1.card) + i*n*(m-p.2.card)
  let S := A.powerset ×ˢ B.powerset
  have ab : (A,B) ∈ S := mem_product.mpr ⟨mem_powerset.mpr Subset.rfl,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨⟨X,Y⟩,hs,best⟩ := exists_max_image S w ⟨_,ab⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have subX := mem_powerset.mp hx
  have subY := mem_powerset.mp hy
  have xle : X.card ≤ n := hn.symm ▸ card_le_card subX
  have yle : Y.card ≤ m := hm.symm ▸ card_le_card subY
  refine ⟨X,subX,Y,subY,?_,?_,?_⟩
  · have h := best _ ab
    simp only [w,←hi,←hn,←hm,Nat.sub_self,mul_zero,add_zero] at h
    have h1 := Nat.mul_le_mul_left (i*m) (Nat.sub_le n X.card)
    have h2 := Nat.mul_le_mul_left (i*n) (Nat.sub_le m Y.card)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*m*n from Nat.mul_pos (Nat.mul_pos (by decide) pm) pn)
    linarith
  · intro a ha
    have h := best (X,Y.erase a) (mem_product.mpr ⟨hx,mem_powerset.mpr ((erase_subset _ _).trans subY)⟩)
    have hp := card_pos.mpr ⟨_,ha⟩
    have hq : m - (Y.erase a).card = m - Y.card + 1 := by rw [card_erase_of_mem ha]; omega
    simp only [w,hq,←drop_right X Y R ha] at h
    apply Nat.le_of_mul_le_mul_left _ pn
    linarith
  · intro x hxx
    have h := best (X.erase x,Y) (mem_product.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans subX),hy⟩)
    have hp := card_pos.mpr ⟨_,hxx⟩
    have hq : n - (X.erase x).card = n - X.card + 1 := by rw [card_erase_of_mem hxx]; omega
    simp only [w,hq,←drop_left X Y R hxx] at h
    apply Nat.le_of_mul_le_mul_left _ pm
    linarith

end Seven
