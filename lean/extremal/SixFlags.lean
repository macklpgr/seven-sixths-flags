import geometry.Corners
import Five.Intrinsic
import Mathlib.Tactic.IntervalCases

/-! Reduction of the rank-seven flag count to the central incidence count.
The figure construction adapts geometry/Figure.lean, with one more dimension
removed in the quotient. Diamond lemmas follow Five/Mids.lean. -/
noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Exposed
open Barany (mids mid_iff Drawing sparse_of_sweep corners)
namespace SixFlags

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def pairs (g : Grading L 7) := (univ : Finset (L × L)).filter (fun z =>
  g.rk z.1 = 3 ∧ g.rk z.2 = 4 ∧ z.1 ≤ z.2)

def f23 (g : Grading L 7) := (pairs g).card

@[simp] theorem pair_iff {a b : L} : (a,b) ∈ pairs g ↔
    g.rk a = 3 ∧ g.rk b = 4 ∧ a ≤ b := by simp [pairs]

theorem mid_count {a b : L} (hab : a ≤ b) (hr : g.rk b = g.rk a + 2) :
    (mids a b).card = 2 := by
  obtain ⟨x,y,ne,e⟩ := g.diamond hab hr
  refine card_eq_two.mpr ⟨x,y,ne,?_⟩
  ext z
  rw [mid_iff,← Set.mem_Ioo,e]
  simp

theorem mid_rank {a b x : L} (h : x ∈ mids a b)
    (hr : g.rk b = g.rk a + 2) : g.rk x = g.rk a + 1 := by
  have l := g.strict (mid_iff.mp h).1
  have u := g.strict (mid_iff.mp h).2
  omega

theorem mid_join {a b x y : L} (hx : x ∈ mids a b) (hy : y ∈ mids a b)
    (ne : x ≠ y) (hr : g.rk b = g.rk a + 2) : x ⊔ y = b := by
  have rx := mid_rank hx hr
  have ry := mid_rank hy hr
  have h : x < x ⊔ y := le_sup_left.lt_of_not_ge
    (fun e => ne (g.eq_rank (le_sup_right.trans e) (ry.trans rx.symm)).symm)
  exact g.cover h (sup_le (mid_iff.mp hx).2.le (mid_iff.mp hy).2.le) (by omega)
omit [Fintype L] in
theorem quotient_figure (r : g.Realization E) (a : L) (ha : g.rk a = 3)
    (t : Finset L) (ht : ∀ x ∈ t, a < x ∧ g.rk x = 4) :
    ∃ U : Submodule ℝ E, finrank ℝ (E ⧸ U) ≤ 4 ∧
      ∃ v : ↥t → E ⧸ U, (∃ h : (E ⧸ U) →ₗ[ℝ] ℝ, ∀ i, h (v i) = 1) ∧
        ∀ b, a ≤ b → IsFace v {i | i.val ≤ b} := by
  have ba : (⊥ : L) < a := bot_lt_iff_ne_bot.mpr
    (fun e => by rw [e,g.bot] at ha; contradiction)
  obtain ⟨w,bw,wa,rw'⟩ := g.step ba
  have wa' : w < a := wa.lt_of_ne (fun e => by rw [e,g.bot] at rw'; omega)
  obtain ⟨u,wu,ua,ru⟩ := g.step wa'
  have au : ¬a ≤ u := fun le => by
    have := g.strict.monotone le
    rw [g.bot] at rw'
    omega
  let U := Submodule.span ℝ ({r.vec w, r.vec u, r.vec a} : Set E)
  have uw : r.vec w ∈ U := Submodule.subset_span (by simp)
  have uu : r.vec u ∈ U := Submodule.subset_span (by simp)
  have uA : r.vec a ∈ U := Submodule.subset_span (by simp)
  have ud : finrank ℝ (E ⧸ U) ≤ 4 := by
    let V := U ⊓ LinearMap.ker (r.form u)
    let W := V ⊓ LinearMap.ker (r.form w)
    have vu : V < U := (inf_le_left : V ≤ U).lt_of_not_ge
      (fun le => au ((r.zero a u).mp (LinearMap.mem_ker.mp (le uA).2)))
    have vm : r.vec u ∈ V := ⟨uu,LinearMap.mem_ker.mpr ((r.zero u u).mpr le_rfl)⟩
    have wv : W < V := (inf_le_left : W ≤ V).lt_of_not_ge
      (fun le => wu.not_ge ((r.zero u w).mp (LinearMap.mem_ker.mp (le vm).2)))
    have bw' : (⊥ : Submodule ℝ E) < W := by
      refine bot_lt_iff_ne_bot.mpr (fun e => ?_)
      have vw : r.vec w ∈ W :=
        ⟨⟨uw,LinearMap.mem_ker.mpr ((r.zero w u).mpr wu.le)⟩,
          LinearMap.mem_ker.mpr ((r.zero w w).mpr le_rfl)⟩
      rw [e,Submodule.mem_bot] at vw
      exact bw.not_ge ((r.zero w ⊥).mp (by rw [vw,map_zero]))
    have := Submodule.finrank_lt_finrank_of_lt vu
    have := Submodule.finrank_lt_finrank_of_lt wv
    have := Submodule.finrank_lt_finrank_of_lt bw'
    have q := U.finrank_quotient_add_finrank
    rw [r.dim] at q
    omega
  have kernel (b : L) (ab : a ≤ b) : U ≤ LinearMap.ker (r.form b) := by
    apply Submodule.span_le.mpr
    rintro _ (rfl | rfl | h)
    · exact LinearMap.mem_ker.mpr ((r.zero w b).mpr (wa.trans ab))
    · exact LinearMap.mem_ker.mpr ((r.zero u b).mpr (ua.trans ab))
    rw [Set.mem_singleton_iff] at h
    rw [h]
    exact LinearMap.mem_ker.mpr ((r.zero a b).mpr ab)
  let v : ↥t → E ⧸ U := fun i => (r.form a (r.vec i.val))⁻¹ • U.mkQ (r.vec i.val)
  have eval (b : L) (ab : a ≤ b) (i : ↥t) :
      (U.liftQ (r.form b) (kernel b ab)) (v i) =
        (r.form a (r.vec i.val))⁻¹ * r.form b (r.vec i.val) := by
    unfold v
    rw [map_smul,smul_eq_mul]
    rfl
  have nz (i : ↥t) : r.form a (r.vec i.val) ≠ 0 :=
    mt (r.zero i.val a).mp (ht i.val i.property).1.not_ge
  refine ⟨U,ud,v,⟨U.liftQ (r.form a) (kernel a le_rfl),fun i => ?_⟩,fun b ab => ?_⟩
  · rw [eval a le_rfl,inv_mul_cancel₀ (nz i)]
  refine ⟨U.liftQ (r.form b) (kernel b ab),fun i => ?_,fun i => ?_⟩
  · rw [eval b ab]
    exact mul_nonneg (inv_nonneg.mpr (r.nn _ _)) (r.nn _ _)
  rw [eval b ab,mul_eq_zero,inv_eq_zero]
  rw [or_iff_right (nz i)]
  exact (r.zero i.val b).symm

/-- For any subset of the figure's vertices, selected edges are linearly
bounded, with coefficient two when a two-coloring separates their ends. -/
theorem figure_bound (r : g.Realization E) (a : L) (ha : g.rk a = 3)
    (t u : Finset L) (ht : ∀ x ∈ t, a < x ∧ g.rk x = 4)
    (hu : ∀ b ∈ u, a ≤ b ∧ g.rk b = 5 ∧ mids a b ⊆ t)
    (c : ℕ) (hc : c = 3 ∨ (c = 2 ∧ ∃ R : L → Prop,
      ∀ b ∈ u, ((mids a b).filter R).card = 1)) :
    u.card ≤ c * t.card := by
  obtain ⟨U,hd,v,⟨h,hv⟩,face⟩ := quotient_figure r a ha t ht
  have one (i : ↥t) : IsFace v {i} := by
    have e : ({j : ↥t | j.val ≤ i.val} : Set ↥t) = {i} := by
      ext j
      exact ⟨fun le => Subtype.ext (g.eq_rank le
        ((ht j.val j.property).2.trans (ht i.val i.property).2.symm)),
        fun he => (Set.mem_singleton_iff.mp he) ▸ le_rfl⟩
    rw [← e]
    exact face i.val (ht i.val i.property).1.le
  have vi : Function.Injective v := by
    intro i j e
    obtain ⟨f,_,ef⟩ := one j
    exact (ef i).mpr (by rw [e]; exact (ef j).mp (Set.mem_singleton _))
  let edge (b : ↥u) : Face v :=
    ⟨{i | i.val ≤ b.val}, face b.val (hu b.val b.property).1⟩
  have rankb (b : ↥u) : g.rk b.val = g.rk a + 2 := by
    rw [(hu b.val b.property).2.1,ha]
  have endpoints (b : ↥u) :
      (edge b).val.toFinset.image Subtype.val = mids a b.val := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i,hmem,rfl⟩
      have le : i.val ≤ b.val := Set.mem_toFinset.mp hmem
      have rx := (ht i.val i.property).2
      have rb := (hu b.val b.property).2.1
      exact mid_iff.mpr ⟨(ht i.val i.property).1,
        le.lt_of_ne (fun e => by rw [e] at rx; omega)⟩
    · intro hx
      exact ⟨⟨x,(hu b.val b.property).2.2 hx⟩,
        Set.mem_toFinset.mpr (mid_iff.mp hx).2.le,rfl⟩
  have two (b : ↥u) : (mids a b.val).card = 2 :=
    mid_count (hu b.val b.property).1 (rankb b)
  have inj : Function.Injective edge := by
    intro b d e
    have eq : mids a b.val = mids a d.val := by
      rw [← endpoints b,← endpoints d]
      apply congrArg (Finset.image (Subtype.val : ↥t → L))
      ext i
      rw [Set.mem_toFinset,Set.mem_toFinset]
      exact Iff.of_eq (congrArg (fun Y : Face v => i ∈ Y.val) e)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (mids a b.val).card by
      rw [two]; decide)
    apply Subtype.ext
    rw [← mid_join hx hy ne (rankb b)]
    rw [eq] at hx hy
    exact mid_join hx hy ne (rankb d)
  let G := univ.image edge
  have D : Drawing v G c := by
    refine ⟨one,?_,?_⟩
    · intro Y hy
      obtain ⟨b,_,rfl⟩ := mem_image.mp hy
      have hh := two b
      rw [← endpoints b,card_image_of_injective _ Subtype.val_injective] at hh
      exact hh
    rcases hc with h3 | ⟨h2,R,hR⟩
    · exact Or.inl h3
    refine Or.inr ⟨h2,fun i => R i.val,fun Y hy => ?_⟩
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have hh := hR b.val b.property
    rw [← endpoints b,filter_image,card_image_of_injective _ Subtype.val_injective] at hh
    exact hh
  obtain ⟨s,si,sw⟩ := corners v hd h hv vi one
  have final : G.card ≤ c * Fintype.card ↥t := by
    refine sparse_of_sweep D h hv hd ⟨s,si,fun i => ?_⟩
    apply le_trans _ (sw i)
    apply card_le_card
    exact fun X hX => mem_filter.mpr (mem_filter.mp hX)
  simpa only [G,card_image_of_injective _ inj,card_univ,Fintype.card_coe] using final

def level (g : Grading L 7) (k : ℕ) := univ.filter (fun x => g.rk x = k)
def above (g : Grading L 7) (k : ℕ) (a : L) := univ.filter (fun x => g.rk x = k ∧ a ≤ x)
def below (g : Grading L 7) (k : ℕ) (b : L) := univ.filter (fun x => g.rk x = k ∧ x ≤ b)
def p (g : Grading L 7) (a : L) := (below g 2 a).card
def q (g : Grading L 7) (b : L) := (above g 5 b).card

@[simp] theorem up_iff {a b : L} {k : ℕ} : b ∈ above g k a ↔ g.rk b = k ∧ a ≤ b := by
  simp [above]

@[simp] theorem down_iff {a b : L} {k : ℕ} : a ∈ below g k b ↔ g.rk a = k ∧ a ≤ b := by
  simp [below]

theorem figure_sum (h : g.Realization E) (a : L) (ha : g.rk a = 3) :
    ∑ b ∈ above g 4 a, q g b ≤ 6 * (above g 4 a).card := by
  have ht (b) (hb : b ∈ above g 4 a) : a < b ∧ g.rk b = 4 := by
    obtain ⟨r,l⟩ := up_iff.mp hb
    exact ⟨l.lt_of_ne (fun e => by rw [e] at ha; omega),r⟩
  have hu (c) (hc : c ∈ above g 5 a) :
      a ≤ c ∧ g.rk c = 5 ∧ mids a c ⊆ above g 4 a := by
    obtain ⟨r,l⟩ := up_iff.mp hc
    refine ⟨l,r,fun b hb => up_iff.mpr ⟨?_,(mid_iff.mp hb).1.le⟩⟩
    have := mid_rank (g:=g) hb (by omega)
    omega
  have plan := figure_bound h a ha _ _ ht hu 3 (.inl rfl)
  have eq (b) (hb : b ∈ above g 4 a) :
      above g 5 b = (above g 5 a).filter (fun c => b ∈ mids a c) := by
    obtain ⟨ab,rb⟩ := ht b hb
    ext c
    simp only [mem_filter,up_iff,mid_iff]
    exact ⟨fun t => ⟨⟨t.1,ab.le.trans t.2⟩,ab,
      t.2.lt_of_ne (fun e => by rw [e] at rb; have := t.1; omega)⟩,
      fun t => ⟨t.1.1,t.2.2.le⟩⟩
  calc
    _ = ∑ b ∈ above g 4 a, ((above g 5 a).filter (fun c => b ∈ mids a c)).card :=
      sum_congr rfl (fun b hb => congrArg Finset.card (eq b hb))
    _ = ∑ c ∈ above g 5 a, ((above g 4 a).filter (fun b => b ∈ mids a c)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = (above g 5 a).card * 2 := by
      apply sum_const_nat
      intro c hc
      obtain ⟨l,r,u⟩ := hu c hc
      have e : (above g 4 a).filter (fun b => b ∈ mids a c) = mids a c := by
        ext b
        exact mem_filter.trans (and_iff_right_of_imp (fun hm => u hm))
      rw [e,mid_count (g:=g) l (by omega)]
    _ ≤ _ := by omega

theorem weighted (h : g.Realization E) (w : L → ℕ) :
    ∑ z ∈ pairs g, w z.1 * q g z.2 ≤ 6 * ∑ z ∈ pairs g, w z.1 := by
  have d : pairs g = ((level g 3) ×ˢ univ).filter (fun z => z.2 ∈ above g 4 z.1) := by
    ext ⟨a,b⟩
    simp [level]
  rw [d,sum_filter,sum_filter,sum_product,sum_product,mul_sum]
  apply sum_le_sum
  intro a ha
  have ra : g.rk a = 3 := (mem_filter.mp ha).2
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,sum_const,smul_eq_mul]
  have t := Nat.mul_le_mul_left (w a) (figure_sum h a ra)
  exact t.trans_eq (by ring)

def reversePair (z : L × L) : Lᵒᵈ × Lᵒᵈ := (OrderDual.toDual z.2, OrderDual.toDual z.1)

theorem swap_mem {z : L × L} : reversePair z ∈ pairs g.dual ↔ z ∈ pairs g := by
  rcases z with ⟨a,b⟩
  rw [pair_iff]
  change (7 - g.rk b = 3 ∧ 7 - g.rk a = 4 ∧ a ≤ b) ↔ _
  rw [pair_iff]
  exact ⟨fun t => ⟨by have := t.2.1; omega,by have := t.1; omega,t.2.2⟩,
    fun t => ⟨by have := t.2.1; omega,by have := t.1; omega,t.2.2⟩⟩

theorem swap_sum (g : Grading L 7) (w : Lᵒᵈ × Lᵒᵈ → ℕ) :
    ∑ z ∈ pairs g, w (reversePair z) = ∑ z ∈ pairs g.dual, w z := by
  apply sum_bij (fun z _ => reversePair z)
  · exact fun _ h => swap_mem.mpr h
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    rw [reversePair,reversePair,Prod.mk.injEq] at he
    exact Prod.ext he.2 he.1
  · rintro ⟨a,b⟩ h
    exact ⟨(OrderDual.ofDual b,OrderDual.ofDual a),swap_mem.mp h,rfl⟩
  · exact fun _ _ => rfl

theorem swap_q (g : Grading L 7) (a : L) :
    q g.dual (OrderDual.toDual a) = p g a := by
  apply card_bij (fun x _ => OrderDual.ofDual x)
  · intro x hx
    obtain ⟨r,l⟩ := up_iff.mp hx
    change 7 - g.rk (OrderDual.ofDual x) = 5 at r
    exact down_iff.mpr ⟨by omega,l⟩
  · exact fun _ _ _ _ e => e
  intro x hx
  obtain ⟨r,l⟩ := down_iff.mp hx
  refine ⟨OrderDual.toDual x,up_iff.mpr ⟨?_,l⟩,rfl⟩
  change 7 - g.rk x = 5
  omega

theorem sum_p (h : g.Realization E) :
    ∑ z ∈ pairs g, p g z.1 ≤ 6 * f23 g := by
  have z := weighted h.dual (fun _ => 1)
  simp only [one_mul,sum_const,smul_eq_mul,mul_one] at z
  have a := swap_sum g (fun y => q g.dual y.2)
  simp only [reversePair,swap_q] at a
  have b := swap_sum g (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at b
  unfold f23
  rw [a,b]
  exact z

def lo (g : Grading L 7) (a : L) :=
  ((below g 2 a) ×ˢ univ).filter (fun z => z.2 ∈ mids ⊥ z.1)

def hi (g : Grading L 7) (b : L) :=
  ((above g 5 b) ×ˢ univ).filter (fun z => z.2 ∈ mids z.1 ⊤)

theorem lo_card (g : Grading L 7) (a : L) : (lo g a).card = p g a * 2 := by
  unfold lo p
  rw [card_filter,sum_product]
  apply sum_const_nat
  intro x hx
  have rx := (down_iff.mp hx).1
  have zb := g.bot
  change ∑ y : L, (if y ∈ mids ⊥ x then 1 else 0) = 2
  rw [← card_filter,filter_mem_eq_inter,univ_inter,mid_count (g:=g) bot_le (by omega)]

theorem hi_card (g : Grading L 7) (b : L) : (hi g b).card = q g b * 2 := by
  unfold hi q
  rw [card_filter,sum_product]
  apply sum_const_nat
  intro x hx
  have rx := (up_iff.mp hx).1
  have zt := g.top
  change ∑ y : L, (if y ∈ mids x ⊤ then 1 else 0) = 2
  rw [← card_filter,filter_mem_eq_inter,univ_inter,mid_count (g:=g) le_top (by omega)]

def entry (C : g.Flag) := (C.get 3,C.get 4)
def ends (C : g.Flag) := ((C.get 2,C.get 1),(C.get 5,C.get 6))

theorem entry_in (C : g.Flag) : entry C ∈ pairs g :=
  pair_iff.mpr ⟨C.rank (by decide),C.rank (by decide),C.mono (by decide)⟩

theorem ends_in (C : g.Flag) : ends C ∈ (lo g (C.get 3)) ×ˢ (hi g (C.get 4)) := by
  simp only [ends,lo,hi,mem_product,mem_filter,mem_univ,down_iff,up_iff,mid_iff,and_true]
  exact ⟨⟨⟨C.rank (by decide),C.mono (by decide)⟩,
    by simpa using C.strict (i:=0) (j:=1) (by decide) (by decide),C.strict (by decide) (by decide)⟩,
    ⟨C.rank (by decide),C.mono (by decide)⟩,C.strict (by decide) (by decide),
    by simpa using C.strict (i:=6) (j:=7) (by decide) (by decide)⟩

theorem count_ends (g : Grading L 7) (z : L × L) :
    (univ.filter (fun C : g.Flag => entry C = z)).card ≤ 4 * (p g z.1 * q g z.2) := by
  have e : ((lo g z.1) ×ˢ (hi g z.2)).card = 4 * (p g z.1 * q g z.2) := by
    rw [card_product,lo_card,hi_card]; ring
  rw [← e]
  apply card_le_card_of_injOn (fun C : g.Flag => ends C)
  · intro C hc
    rw [← (mem_filter.mp hc).2]
    exact ends_in C
  · intro C hc D hd eq
    have pr := (mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm
    simp only [entry,ends,Prod.mk.injEq] at pr eq
    apply Grading.Flag.ext
    intro i hi
    interval_cases i <;> simp only [Grading.Flag.bot,Grading.Flag.top,
      pr.1,pr.2,eq.1.1,eq.1.2,eq.2.1,eq.2.2]

/-- Every rank-seven real realization has at most 144 flags per central incidence. -/
theorem flag_bound (h : g.Realization E) : g.flags ≤ 144 * f23 g := by
  have he := sum_card_fiberwise_eq_card_filter univ (pairs g) (fun C : g.Flag => entry C)
  rw [filter_true_of_mem (fun C _ => entry_in C),card_univ] at he
  have v := sum_le_sum (s:=pairs g) (fun z _ => count_ends g z)
  rw [he,← mul_sum] at v
  have a := weighted h (p g)
  have b := sum_p h
  unfold Grading.flags
  omega

section Geometric
open Set Kalai.Hull

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A nonempty convex extreme subset of affine dimension k. -/
def GeoFace (P : Set V) (k : ℕ) :=
  {S : Set V // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S ∧
    finrank ℝ (affineSpan ℝ S).direction = k}

/-- Polygon–three-face incidences, as actual nested subsets of a hull. -/
def Incidences (P : Set V) :=
  {z : GeoFace P 2 × GeoFace P 3 // z.1.val ⊆ z.2.val}

private theorem geometric_aux {ι : Type} [Fintype ι] (v : ι → V)
    (hn : (convexHull ℝ (range v)).Nonempty)
    (dim : finrank ℝ (affineSpan ℝ (convexHull ℝ (range v))).direction = 6) :
    Nat.card (ProperFlags (convexHull ℝ (range v)) 6) ≤
      144 * Nat.card (Incidences (convexHull ℝ (range v))) := by
  let P := convexHull ℝ (range v)
  let L := Exposed.Face (Exposed.lift v)
  let S := (facesEquiv v).symm
  let h := fun x : L => if (S x).val.Nonempty then
    finrank ℝ (affineSpan ℝ (S x).val).direction + 1 else 0
  have hm : StrictMono h := by
    intro x y hxy
    have lt : (S x).val ⊂ (S y).val := S.strictMono hxy
    obtain ⟨z,hz,_⟩ := nonempty_of_ssubset lt
    have hy : (S y).val.Nonempty := ⟨z,hz⟩
    simp only [h,hy,↓reduceIte]
    split
    next hx => exact Nat.succ_lt_succ (face_dim_lt (S x).property
      (convex_convexHull _ _) (S y).property.subset hx lt)
    next => omega
  have ht : h ⊤ ≤ 7 := by
    have w := Submodule.finrank_mono (AffineSubspace.direction_le
      (affineSpan_mono ℝ (S ⊤).property.subset))
    simp only [h]
    split <;> omega
  refine le_trans (proper_le_flags v hn 6) ?_
  rw [Hull.flagCount_eq]
  by_cases hex : Nonempty {C : Fin 8 → L // StrictMono C}
  · obtain ⟨C⟩ := hex
    let k := Exposed.rank (Exposed.lift v)
    let g := Exposed.grading (Exposed.lift v) (r:=k ⊤) rfl
    have hi : 7 ≤ g.rk ⊤ := by
      have hk : StrictMono (fun i => g.rk (C.val i)) := g.strict.comp C.property
      have l (i : Fin 8) : i.val ≤ g.rk (C.val i) := by
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have z := hk (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
          simp only [Fin.val_succ,Fin.val_castSucc] at *
          omega
      exact (l (Fin.last 7)).trans (g.strict.monotone le_top)
    have b := g.bot
    have gap := Barany.rank_gap g h hm ⊥ ⊤ bot_le
    have hr : Exposed.rank (Exposed.lift v) ⊤ = 7 := by
      change g.rk ⊤ = 7
      omega
    let G := Exposed.grading (Exposed.lift v) hr
    have eq (x : L) : h x = g.rk x := by
      have := Barany.rank_gap g h hm ⊥ x bot_le
      have := Barany.rank_gap g h hm x ⊤ le_top
      omega
    let toFace (k : ℕ) (x : L) (rk : G.rk x = k+1) : GeoFace P k := by
      have e : h x = k+1 := (eq x).trans rk
      have w : (S x).val.Nonempty ∧
          finrank ℝ (affineSpan ℝ (S x).val).direction = k := by
        simp only [h] at e
        split at e
        next hx => exact ⟨hx,by omega⟩
        next => omega
      exact ⟨(S x).val,w.1,(S x).property.convex (convex_convexHull _ _),
        (S x).property.isExtreme,w.2⟩
    let toPair : ↥(pairs G) → Incidences P := fun z =>
      ⟨(toFace 2 z.val.1 (pair_iff.mp z.property).1,
        toFace 3 z.val.2 (pair_iff.mp z.property).2.1),
        S.monotone (pair_iff.mp z.property).2.2⟩
    have ip : Function.Injective toPair := by
      intro x y e
      exact Subtype.ext (Prod.ext
        (S.injective (Subtype.ext (congrArg (fun z : Incidences P => z.val.1.val) e)))
        (S.injective (Subtype.ext (congrArg (fun z : Incidences P => z.val.2.val) e))))
    let enc (k : ℕ) : GeoFace P k → L := fun x => facesEquiv v
      ⟨x.val,isExposed_of_extreme v x.property.2.2.1 x.property.2.1⟩
    have inj (k : ℕ) : Function.Injective (enc k) := fun _ _ e =>
      Subtype.ext (congrArg (fun z : Faces P => z.val) ((facesEquiv v).injective e))
    let _ : Finite (GeoFace P 2) := Finite.of_injective (enc 2) (inj 2)
    let _ : Finite (GeoFace P 3) := Finite.of_injective (enc 3) (inj 3)
    let _ : Finite (Incidences P) := by unfold Incidences; infer_instance
    have w := Nat.card_le_card_of_injective toPair ip
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at w
    rw [Exposed.flagCount_eq _ hr]
    exact le_trans (flag_bound (Exposed.realization _ hr)) (Nat.mul_le_mul_left 144 w)
  · let _ : IsEmpty {C : Fin 8 → L // StrictMono C} := not_nonempty_iff.mp hex
    change Fintype.card {C : Fin 8 → L // StrictMono C} ≤ _
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- Every finite real convex hull of affine dimension six has at most 144
complete proper flags per polygon–three-face incidence, on average. -/
theorem six_intrinsic {P : Set V} (poly : ∃ W : Finset V, P = convexHull ℝ (W : Set V))
    (dim : finrank ℝ (affineSpan ℝ P).direction = 6) :
    Nat.card (ProperFlags P 6) ≤ 144 * Nat.card (Incidences P) := by
  obtain ⟨W,rfl⟩ := poly
  let v := fun i : ↥W => i.val
  have hw : range v = (W : Set V) :=
    Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← hw] at dim ⊢
  refine geometric_aux v ?_ dim
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at dim
  have em : affineSpan ℝ (∅ : Set V) = ⊥ := bot_unique (affineSpan_le.mpr (empty_subset _))
  rw [em,AffineSubspace.direction_bot,finrank_bot] at dim
  omega
end Geometric
end SixFlags
