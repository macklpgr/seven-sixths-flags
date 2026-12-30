import geometry.Corners
import Five.Sparse
import Five.Mids
import Kalai.RealSupport

/-!
A rank-two element of a rank-six realization has a figure in a quotient
of dimension at most four. Restrict the points of that figure and keep
only the exposed pairs with both endpoints present.
-/

noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Exposed
namespace Barany

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [Fintype L] in
private theorem quotient_figure (r : g.Realization E) (a : L) (ha : g.rk a = 2)
    (t : Finset L) (ht : ∀ x ∈ t, a < x ∧ g.rk x = 3) :
    ∃ U : Submodule ℝ E, finrank ℝ (E ⧸ U) ≤ 4 ∧
      ∃ v : ↥t → E ⧸ U, (∃ h : (E ⧸ U) →ₗ[ℝ] ℝ, ∀ i, h (v i) = 1) ∧
        ∀ b, a ≤ b → IsFace v {i | i.val ≤ b} := by
  have ba : (⊥ : L) < a := bot_lt_iff_ne_bot.mpr
    (fun e => by rw [e,g.bot] at ha; contradiction)
  obtain ⟨w,bw,wa,rw'⟩ := g.step ba
  have aw : ¬a ≤ w := fun le => by
    have := g.strict.monotone le
    rw [g.bot] at rw'
    omega
  let U := Submodule.span ℝ ({r.vec w, r.vec a} : Set E)
  have uw : r.vec w ∈ U := Submodule.subset_span (by simp)
  have ua : r.vec a ∈ U := Submodule.subset_span (by simp)
  have ud : finrank ℝ (E ⧸ U) ≤ 4 := by
    let V := U ⊓ LinearMap.ker (r.form w)
    have vu : V < U := (inf_le_left : V ≤ U).lt_of_not_ge
      (fun le => aw ((r.zero a w).mp (LinearMap.mem_ker.mp (le ua).2)))
    have bv : (⊥ : Submodule ℝ E) < V := by
      refine bot_lt_iff_ne_bot.mpr (fun e => ?_)
      have vw : r.vec w ∈ V := ⟨uw, LinearMap.mem_ker.mpr ((r.zero w w).mpr le_rfl)⟩
      rw [e,Submodule.mem_bot] at vw
      exact bw.not_ge ((r.zero w ⊥).mp (by rw [vw,map_zero]))
    have := Submodule.finrank_lt_finrank_of_lt vu
    have := Submodule.finrank_lt_finrank_of_lt bv
    have q := U.finrank_quotient_add_finrank
    rw [r.dim] at q
    omega
  have kernel (b : L) (ab : a ≤ b) : U ≤ LinearMap.ker (r.form b) := by
    apply Submodule.span_le.mpr
    rintro _ (rfl | h)
    · exact LinearMap.mem_ker.mpr ((r.zero w b).mpr (wa.trans ab))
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
theorem figure_bound (r : g.Realization E) (a : L) (ha : g.rk a = 2)
    (t u : Finset L) (ht : ∀ x ∈ t, a < x ∧ g.rk x = 3)
    (hu : ∀ b ∈ u, a ≤ b ∧ g.rk b = 4 ∧ mids a b ⊆ t)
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

end Barany
