import Five.Mids

/-! Two descriptions of the set of edge / three-face incidences. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace Barany
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] (g : Grading L 6)

def polygons := univ.filter (fun x => g.rk x = 3)
def lower (x : L) := univ.filter (fun a => g.rk a = 2 ∧ a < x)
def upper (x : L) := univ.filter (fun b => g.rk b = 4 ∧ x < b)
def band := (univ : Finset (L × L)).filter (fun z =>
  g.rk z.1 = 2 ∧ g.rk z.2 = 4 ∧ z.1 ≤ z.2)
def p (x : L) := (lower g x).card
def q (x : L) := (upper g x).card

@[simp] theorem poly_iff {x : L} : x ∈ polygons g ↔ g.rk x = 3 := by simp [polygons]
@[simp] theorem band_iff {a b : L} : (a,b) ∈ band g ↔
    g.rk a = 2 ∧ g.rk b = 4 ∧ a ≤ b := by simp [band]

theorem dual_p (x : L) : p g.dual (OrderDual.toDual x) = q g x := by
  unfold p q lower upper
  apply card_bij (fun a _ => OrderDual.ofDual a)
  · intro a ha
    obtain ⟨_,hr,h⟩ := mem_filter.mp ha
    change 6 - g.rk (OrderDual.ofDual a) = 2 at hr
    exact mem_filter.mpr ⟨mem_univ _,by omega,h⟩
  · exact fun _ _ _ _ h => h
  intro a ha
  obtain ⟨_,hr,h⟩ := mem_filter.mp ha
  refine ⟨OrderDual.toDual a,mem_filter.mpr ⟨mem_univ _,?_,h⟩,rfl⟩
  change 6 - g.rk a = 2
  omega

theorem lower_three (x : L) (hx : x ∈ polygons g) : 3 ≤ p g x := by
  have rx := (poly_iff g).mp hx
  have rb := g.bot
  have bx := (bot_le : (⊥ : L) ≤ x).lt_of_ne (fun e => by rw [e] at rb; omega)
  obtain ⟨w,wb,wx,rw'⟩ := g.step bx
  obtain ⟨a,b,ab,eq⟩ := g.diamond wx (by omega)
  have ha : w < a ∧ a < x := show a ∈ Set.Ioo w x by rw [eq]; simp
  have hb : w < b ∧ b < x := show b ∈ Set.Ioo w x by rw [eq]; simp
  have ra : g.rk a = 2 := by have := g.strict ha.1; have := g.strict ha.2; omega
  have rb' : g.rk b = 2 := by have := g.strict hb.1; have := g.strict hb.2; omega
  obtain ⟨d,hd,ne⟩ : ∃ d ∈ mids ⊥ a, d ≠ w := by
    obtain ⟨u,v,h,e⟩ := card_eq_two.mp (mid_count (g:=g) (bot_le (a:=a)) (by omega))
    by_cases h' : u = w
    · exact ⟨v,by rw [e]; simp,h' ▸ h.symm⟩
    exact ⟨u,by rw [e]; simp,h'⟩
  have rd := mid_rank (g:=g) hd (by omega)
  have da := (mid_iff.mp hd).2
  have dx := da.trans ha.2
  obtain ⟨c,hc,ca⟩ : ∃ c ∈ mids d x, c ≠ a := by
    obtain ⟨u,v,h,e⟩ := card_eq_two.mp (mid_count (g:=g) dx.le (by omega))
    by_cases h' : u = a
    · exact ⟨v,by rw [e]; simp,h' ▸ h.symm⟩
    exact ⟨u,by rw [e]; simp,h'⟩
  have rc := mid_rank (g:=g) hc (by omega)
  have bc : b ≠ c := by
    intro e
    have dw := mid_join (g:=g) hd (mid_iff.mpr ⟨wb,ha.1⟩) ne (by omega)
    have l : d ⊔ w ≤ b := sup_le ((mid_iff.mp hc).1.le.trans e.ge) hb.1.le
    rw [dw] at l
    exact ab (g.eq_rank l (by omega))
  exact two_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ra,ha.2⟩,
    b,mem_filter.mpr ⟨mem_univ _,rb',hb.2⟩,c,mem_filter.mpr
    ⟨mem_univ _,by omega,(mid_iff.mp hc).2⟩,ab,ca.symm,bc⟩

theorem upper_three (x : L) (hx : x ∈ polygons g) : 3 ≤ q g x := by
  rw [← dual_p]
  apply lower_three
  rw [poly_iff]
  change 6 - g.rk x = 3
  rw [(poly_iff g).mp hx]

theorem through (x : L) :
    ((band g).filter (fun z => x ∈ mids z.1 z.2)).card = p g x * q g x := by
  unfold p q
  rw [← card_product]
  apply congrArg Finset.card
  ext ⟨a,b⟩
  simp only [mem_filter,band_iff,mid_iff,mem_product,lower,upper,mem_univ,true_and]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2.1,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1,(h.1.2.trans h.2.2).le⟩,h.1.2,h.2.2⟩⟩

theorem pq_sum : ∑ x ∈ polygons g, p g x * q g x = 2 * (band g).card := by
  calc
    _ = ∑ x ∈ polygons g, ((band g).filter (fun z => x ∈ mids z.1 z.2)).card :=
      sum_congr rfl fun x _ => (through g x).symm
    _ = ∑ z ∈ band g, ((polygons g).filter (fun x => x ∈ mids z.1 z.2)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = (band g).card * 2 := by
      apply sum_const_nat
      rintro ⟨a,b⟩ hz
      obtain ⟨ha,hb,hab⟩ := (band_iff g).mp hz
      have h : g.rk b = g.rk a + 2 := by omega
      have e : (polygons g).filter (fun x => x ∈ mids a b) = mids a b := by
        ext x
        exact mem_filter.trans (and_iff_right_of_imp (fun hm =>
          (poly_iff g).mpr (by have := mid_rank hm h; omega)))
      rw [e,mid_count hab h]
    _ = _ := Nat.mul_comm _ _

def mono (R : L → Prop) (z : L × L) : Prop := ∀ x ∈ mids z.1 z.2, R x
def cut (R : L → Prop) (z : L × L) : Prop :=
  ∃ x ∈ mids z.1 z.2, ∃ y ∈ mids z.1 z.2, R x ∧ ¬ R y

def picked (U : L × L → Prop) := (band g).filter U
def cost (R : L → Prop) := ∑ x ∈ (polygons g).filter R, p g x

theorem flip (U : L × L → Prop) :
    (picked g U).card = (picked g.dual (fun z =>
    U (OrderDual.ofDual z.2,OrderDual.ofDual z.1))).card := by
  apply card_bij (fun z _ => (OrderDual.toDual z.2, OrderDual.toDual z.1))
  · rintro ⟨a,b⟩ h
    obtain ⟨hz,hu⟩ := mem_filter.mp h
    obtain ⟨ha,hb,hab⟩ := (band_iff g).mp hz
    refine mem_filter.mpr ⟨(band_iff _).mpr ⟨?_,?_,hab⟩,hu⟩
    · change 6 - g.rk b = 2; omega
    · change 6 - g.rk a = 4; omega
  · exact fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  rintro ⟨b,a⟩ h
  obtain ⟨hz,hu⟩ := mem_filter.mp h
  obtain ⟨hb,ha,hab⟩ := (band_iff _).mp hz
  change 6 - g.rk (OrderDual.ofDual a) = 4 at ha
  change 6 - g.rk (OrderDual.ofDual b) = 2 at hb
  exact ⟨(OrderDual.ofDual a,OrderDual.ofDual b),mem_filter.mpr
    ⟨(band_iff _).mpr ⟨by omega,by omega,hab⟩,hu⟩,rfl⟩
end Barany
