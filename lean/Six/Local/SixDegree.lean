import Six.Local.SixCount
/-! Ordinary vertices form a complete graph on four vertices. -/
noncomputable section
open scoped Classical
open Finset Kalai OrderDual
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {a b c e h t r z x y v : L} {i j : ℕ}

lemma ends_plain (hr : r ∈ plain g e h) (ht : t ∈ slice g e 3 r) : t ∈ ord g e h := by
  obtain ⟨hr,nh⟩ := mem_filter.mp hr
  obtain ⟨rt,et,tr⟩ := mem.mp ht
  exact mem_filter.mpr ⟨mem.mpr ⟨rt,et,tr.trans (mem.mp hr).2.2⟩,
    fun pt => nh (touch_iff.mpr ⟨t,ht,pt⟩)⟩

lemma degree_le (ch : Exact g e h) (re : g.rk e = 2) (rh : g.rk h = 6)
    (ht : t ∈ ord g e h) : ((plain g e h).filter (t ≤ ·)).card ≤ 3 := by
  let s := (plain g e h).filter (t ≤ ·)
  obtain ⟨rt,_,_⟩ := mem.mp (mem_filter.mp ht).1
  have f (r) (hr : r ∈ s) : ∃ u ∈ (ord g e h).erase t, t ⊔ u = r := by
    obtain ⟨hr,tr⟩ := mem_filter.mp hr
    obtain ⟨rr,er,_⟩ := mem.mp (mem_filter.mp hr).1
    obtain ⟨u,hu,ne⟩ := other (i:=3) er (by rw [re]) rr t
    exact ⟨u,mem_erase.mpr ⟨ne,ends_plain hr hu⟩,
      joinEq (g:=g) tr (mem.mp hu).2.2 (by omega) ((mem.mp hu).1.trans rt.symm) ne.symm⟩
  choose u hu eq using f
  have sub : s.card ≤ ((ord g e h).erase t).card := by
    apply card_le_card_of_injOn (fun x => if hx : x ∈ s then u x hx else t)
    · intro x hx
      change x ∈ s at hx
      simp only [dite_eq_left hx]; exact hu x hx
    · intro x hx y hy e
      change x ∈ s at hx
      change y ∈ s at hy
      simp only [dite_eq_left hx,dite_eq_left hy] at e
      exact (eq x hx).symm.trans ((congrArg (t ⊔ ·) e).trans (eq y hy))
  rw [card_erase_of_mem ht,(exactCounts ch re rh).1] at sub
  exact sub

lemma degree (ch : Exact g e h) (re : g.rk e = 2) (rh : g.rk h = 6)
    (ht : t ∈ ord g e h) : ((plain g e h).filter (t ≤ ·)).card = 3 := by
  have d (r) (hr : r ∈ plain g e h) : ((ord g e h).filter (· ≤ r)).card = 2 := by
    obtain ⟨rr,er,_⟩ := mem.mp (mem_filter.mp hr).1
    have eq : (ord g e h).filter (· ≤ r) = slice g e 3 r := by
      ext x
      rw [mem_filter]
      exact ⟨fun h => mem.mpr ⟨(mem.mp (mem_filter.mp h.1).1).1,
        (mem.mp (mem_filter.mp h.1).1).2.1,h.2⟩,fun h => ⟨ends_plain hr h,(mem.mp h).2.2⟩⟩
    rw [eq]
    exact two er (by rw [re]) rr
  have eq := flip (ord g e h) (plain g e h) (· ≤ ·)
  rw [sum_const_nat d,(exactCounts ch re rh).2.1,← add_sum_erase _ _ ht] at eq
  have s := sum_le_sum (s:=(ord g e h).erase t)
    (fun x hx => degree_le ch re rh (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem ht,(exactCounts ch re rh).1] at s
  exact le_antisymm (degree_le ch re rh ht) (by omega)

/-- A facet of J is exact if the interval for the opposite flag is exact. -/
def Facet (g : Grading L 7) (v z : L) : Prop := Exact g.dual (toDual z) (toDual v)

omit [Fintype L] in
lemma dr (h : g.rk x = i) (e : i + j = 7) : g.dual.rk (toDual x) = j := by
  change 7 - g.rk x = j
  omega

/-- Sides of r adjacent to an ordinary polygon of z on both sides. -/
def old (g : Grading L 7) (v r z : L) :=
  (slice g v 3 r).filter fun t => ¬cut g t z

lemma ordinary_dual :
    ord g.dual (toDual z) (toDual v) =
      ((slice g v 4 z).filter (fun r => ¬Q g r) : Finset L) := by
  unfold ord
  ext x
  rw [mem_filter, dual (i:=4) (by decide)]
  change (ofDual x ∈ slice g v 4 z ∧ ¬ P g.dual (toDual (ofDual x))) ↔
    ofDual x ∈ (slice g v 4 z).filter (fun r => ¬Q g r)
  rw [mem_filter,Pdual]

lemma cutDual :
    touch g.dual (toDual z) 3 (toDual t) (P g.dual) ↔ cut g t z := by
  rw [touch_iff,cut_iff,dual (i:=4) (by decide)]
  exact ⟨fun ⟨x,hx,px⟩ => ⟨ofDual x,hx,(Pdual g _).mp px⟩,
    fun ⟨x,hx,px⟩ => ⟨toDual x,hx,(Pdual g _).mpr px⟩⟩

lemma old_size (cz : Facet g v z) (rv : g.rk v = 1) (rz : g.rk z = 5)
    (hr : r ∈ slice g v 4 z) (nr : ¬Q g r) : (old g v r z).card = 3 := by
  have m : toDual r ∈ ord g.dual (toDual z) (toDual v) := by
    refine mem_filter.mpr ⟨?_,mt (Pdual g r).mp nr⟩
    rw [dual (i:=4) (by decide)]
    exact hr
  have d := degree cz (dr rz (by decide : 5+2=7)) (dr rv (by decide : 1+6=7)) m
  have eq : (plain g.dual (toDual z) (toDual v)).filter (toDual r ≤ ·) =
      (old g v r z : Finset L) := by
    unfold plain old
    rw [filter_comm,upFilter (show toDual z ≤ toDual r from (mem.mp hr).2.2)]
    ext t
    rw [mem_filter,dual (i:=3) (by decide)]
    change (ofDual t ∈ slice g v 3 r ∧ ¬touch g.dual (toDual z) 3 (toDual (ofDual t)) (P g.dual)) ↔
      ofDual t ∈ ((slice g v 3 r).filter fun u => ¬cut g u z)
    rw [mem_filter,cutDual]
  rw [eq] at d
  exact d
end SixFlags.Local
