import Five.Band
import geometry.Figure

/-! Summing the same cut over both graph decompositions. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace Barany
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem charge (r : g.Realization E) (U : L × L → Prop) (R : L → Prop)
    (sub : ∀ z ∈ picked g U, mono R z)
    (c : ℕ) (hc : c = 3 ∨ (c = 2 ∧ ∃ B : L → Prop, ∀ z ∈ picked g U,
      ((mids z.1 z.2).filter B).card = 1)) :
    (picked g U).card ≤ c * cost g R := by
  let S := picked g U
  let A := univ.filter (fun a => g.rk a = 2)
  let M := (polygons g).filter R
  let T := fun a => M.filter (fun x => a < x)
  have hsum : cost g R = ∑ a ∈ A, (T a).card := by
    change (∑ x ∈ M, (lower g x).card) = _
    have eq (x : L) : lower g x = A.filter (· < x) := by
      ext
      simp [lower,A]
    simp only [eq,T,card_filter]
    rw [sum_comm]
  have lb (a : L) (ha : a ∈ A) :
      (S.filter (fun z => z.1 = a)).card ≤ c * (T a).card := by
    let W := univ.filter (fun b => (a,b) ∈ S)
    have hr := (mem_filter.mp ha).2
    have h1 (x : L) (hx : x ∈ T a) : a < x ∧ g.rk x = 3 :=
      ⟨(mem_filter.mp hx).2,(poly_iff g).mp (mem_filter.mp (mem_filter.mp hx).1).1⟩
    have h2 (b : L) (hb : b ∈ W) : a ≤ b ∧ g.rk b = 4 ∧ mids a b ⊆ T a := by
      have hs := (mem_filter.mp hb).2
      obtain ⟨_,rb,ab⟩ := (band_iff g).mp (mem_filter.mp hs).1
      refine ⟨ab,rb,fun x hx => mem_filter.mpr ⟨mem_filter.mpr
        ⟨(poly_iff g).mpr ?_,sub (a,b) hs x hx⟩,(mid_iff.mp hx).1⟩⟩
      exact (mid_rank (g:=g) hx (by omega)).trans (by omega)
    have h3 : c = 3 ∨ (c = 2 ∧ ∃ B : L → Prop, ∀ b ∈ W, ((mids a b).filter B).card = 1) := by
      rcases hc with h|⟨h,B,hB⟩
      · exact Or.inl h
      exact Or.inr ⟨h,B,fun b hb => hB (a,b) (mem_filter.mp hb).2⟩
    refine le_trans ?_ (figure_bound r a hr (T a) W h1 h2 c h3)
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨d,b⟩ h
      obtain ⟨hd,he⟩ := mem_filter.mp h
      change d = a at he
      subst d
      exact mem_filter.mpr ⟨mem_univ _,hd⟩
    exact fun _ h _ k e => Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) e
  have es : S.filter (fun z => z.1 ∈ A) = S := by
    apply filter_true_of_mem
    rintro ⟨a,b⟩ h
    exact mem_filter.mpr ⟨mem_univ _,((band_iff g).mp (mem_filter.mp h).1).1⟩
  have w := sum_le_sum lb
  rw [sum_card_fiberwise_eq_card_filter S A Prod.fst,es,← mul_sum,← hsum] at w
  exact w

theorem whole_charge (r : g.Realization E) :
    (band g).card ≤ 3 * ∑ x ∈ polygons g, p g x := by
  simpa [picked,cost] using charge r (fun _ => True) (fun _ => True)
    (fun _ _ _ _ => trivial) 3 (Or.inl rfl)

theorem mono_charge (r : g.Realization E) (R : L → Prop) :
    (picked g (mono R)).card ≤ 3 * cost g R :=
  charge r (mono R) R (fun _ h => (mem_filter.mp h).2) 3 (Or.inl rfl)

theorem cut_charge (r : g.Realization E) (R : L → Prop) :
    (picked g (cut R)).card ≤ 2 * ∑ x ∈ polygons g, p g x := by
  have hc (z : L × L) (hz : z ∈ picked g (cut R)) :
      ((mids z.1 z.2).filter R).card = 1 := by
    obtain ⟨hh,x,hx,y,hy,rx,ry⟩ := mem_filter.mp hz
    obtain ⟨ra,rb,ab⟩ := (band_iff g).mp hh
    have h := mid_count (g:=g) ab (by omega)
    have ss : (mids z.1 z.2).filter R ⊂ mids z.1 z.2 :=
      (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨y,hy,fun e => ry (mem_filter.mp e).2⟩
    have a := card_lt_card ss
    have b := card_pos.mpr (show ((mids z.1 z.2).filter R).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,rx⟩⟩)
    omega
  simpa only [cost,filter_true] using charge r (cut R) (fun _ => True)
    (fun _ _ _ _ => trivial) 2 (Or.inr ⟨rfl,R,hc⟩)

theorem cost_dual (g : Grading L 6) (R : L → Prop) :
    cost g.dual (fun x => R (OrderDual.ofDual x)) =
    ∑ x ∈ (polygons g).filter R, q g x := by
  symm
  refine sum_bij (fun x _ => OrderDual.toDual x) ?_ (fun _ _ _ _ h => h) ?_
    (fun x _ => (dual_p g x).symm)
  · intro x hx
    refine mem_filter.mpr ⟨(poly_iff _).mpr ?_,(mem_filter.mp hx).2⟩
    change 6 - g.rk x = 3
    rw [(poly_iff g).mp (mem_filter.mp hx).1]
  intro x hx
  refine ⟨OrderDual.ofDual x,mem_filter.mpr ⟨(poly_iff _).mpr ?_,(mem_filter.mp hx).2⟩,rfl⟩
  have a := (poly_iff _).mp (mem_filter.mp hx).1
  change 6 - g.rk (OrderDual.ofDual x) = 3 at a
  omega

theorem sum_dual (g : Grading L 6) :
    ∑ x ∈ polygons g.dual, p g.dual x = ∑ x ∈ polygons g, q g x := by
  simpa [cost] using cost_dual g (fun _ => True)

theorem whole_other (r : g.Realization E) :
    (band g).card ≤ 3 * ∑ x ∈ polygons g, q g x := by
  have e := flip g (fun _ => True)
  simp only [picked,filter_true] at e
  rw [e,← sum_dual]
  exact whole_charge r.dual

theorem mono_other (r : g.Realization E) (R : L → Prop) :
    (picked g (mono R)).card ≤ 3 * ∑ x ∈ (polygons g).filter R, q g x := by
  rw [flip,← cost_dual]
  refine le_trans (card_le_card ?_) (mono_charge r.dual (fun x => R (OrderDual.ofDual x)))
  rintro ⟨b,a⟩ h
  obtain ⟨hb,hm⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hb,fun x hx => hm (OrderDual.ofDual x) ?_⟩
  exact mid_iff.mpr ⟨(mid_iff.mp hx).2,(mid_iff.mp hx).1⟩

theorem cut_other (r : g.Realization E) (R : L → Prop) :
    (picked g (cut R)).card ≤ 2 * ∑ x ∈ polygons g, q g x := by
  rw [flip,← sum_dual]
  refine le_trans (card_le_card ?_) (cut_charge r.dual (fun x => R (OrderDual.ofDual x)))
  rintro ⟨b,a⟩ h
  obtain ⟨hb,x,hx,y,hy,h1,h2⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hb,OrderDual.toDual x,mid_iff.mpr ⟨(mid_iff.mp hx).2,(mid_iff.mp hx).1⟩,
    OrderDual.toDual y,mid_iff.mpr ⟨(mid_iff.mp hy).2,(mid_iff.mp hy).1⟩,h1,h2⟩
end Barany
