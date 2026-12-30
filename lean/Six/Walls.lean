import Six.Chambers
import Six.Moments

/-! Wall incidence by signs. Each chamber on a wall has a single ray
off it. In the strict order a middle chamber would have to use that ray
with both signs. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Chambers
open Trace
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6} [Fintype L]
  {E : Type} [AddCommGroup E] [Module ℝ E]
  (r : g.Realization E) {h : L → ℝ} {q : Chamber g → Dual ℝ E} {z : E}

theorem active (gen : Generic r z) (s : Chamber g) (y : L) :
    y ∈ raysAt (x r z) s ↔ live s y := by simp [raysAt,x_ne r gen]

theorem extra (gen : Generic r z) {D : Finset L} (dim : D.card = 4)
    {s : Chamber g} (sub : D ⊆ raysAt (x r z) s) {i : L} (out : i ∉ D)
    (hi : x r z i s ≠ 0) : raysAt (x r z) s = insert i D := by
  symm
  have m : i ∈ raysAt (x r z) s := mem_filter.mpr ⟨mem_univ _,hi⟩
  apply eq_of_subset_of_card_le (insert_subset m sub)
  rw [raysAt_card,size r gen,card_insert_of_notMem out,dim]

theorem two_sides (S : Strict r h q) (gen : Generic r z)
    (inj : Function.Injective fun s => q s z)
    {D : Finset L} (dim : D.card = 4) (meet : ∃ s, D ⊆ raysAt (x r z) s) :
    ∃ (s t : Chamber g) (i j : L), s ≠ t ∧
      (∀ u, D ⊆ raysAt (x r z) u ↔ u = s ∨ u = t) ∧ i ∉ D ∧ j ∉ D ∧
      raysAt (x r z) s = insert i D ∧ raysAt (x r z) t = insert j D ∧
      x r z i s < 0 ∧ 0 < x r z j t := by
  let B := univ.filter fun u => D ⊆ raysAt (x r z) u
  have mem (u) : u ∈ B ↔ D ⊆ raysAt (x r z) u := by simp [B]
  obtain ⟨u,hu⟩ := meet
  obtain ⟨s,hs,first⟩ := B.exists_min_image (fun a => q a z) ⟨u,(mem _).mpr hu⟩
  obtain ⟨t,ht,last⟩ := B.exists_max_image (fun a => q a z) ⟨u,(mem _).mpr hu⟩
  have ds := (mem _).mp hs
  have dt := (mem _).mp ht
  have lt : q s z < q t z := by
    obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (raysAt (x r z) s).card by rw [raysAt_card,size r gen,dim]; decide)
    have l := (active r gen _ _).mp hi
    obtain ⟨v,no,rest⟩ := neighbor s i l
    have hv : v ∈ B := (mem v).mpr (fun j hj => (active r gen _ _).mpr
      (rest j (fun e => out (e ▸ hj)) ((active r gen _ _).mp (ds hj))))
    exact (lt_of_le_of_ne (first v hv)
      (fun e => no (show live v i from (show s = v from inj e) ▸ l))).trans_le (last v hv)
  have gone (i : L) (u : Chamber g) (hu : D ⊆ raysAt (x r z) u) (e : x r z i u = 0) :
      i ∉ D := fun m => (mem_filter.mp (hu m)).2 e
  obtain ⟨⟨j,jp,js⟩,⟨i,in',it⟩⟩ := S.sep r gen s t lt
  have oi := gone i t dt it
  have oj := gone j s ds js
  refine ⟨s,t,i,j,fun e => lt.ne (congrArg (fun a => q a z) e),?_,oi,oj,
    extra r gen dim ds oi in'.ne,extra r gen dim dt oj jp.ne',in',jp⟩
  intro v
  constructor
  · intro dv
    have hv := (mem _).mpr dv
    rcases (first v hv).eq_or_lt with eq|a
    · exact Or.inl (inj eq).symm
    rcases (last v hv).eq_or_lt with eq|b
    · exact Or.inr (inj eq)
    obtain ⟨d,dp,ds'⟩ := (S.sep r gen _ _ a).1
    obtain ⟨c,cn,ct⟩ := (S.sep r gen _ _ b).2
    have edge := extra r gen dim dv (gone d _ ds ds') dp.ne'
    have hit : c ∈ raysAt (x r z) v := mem_filter.mpr ⟨mem_univ _,cn.ne⟩
    rw [edge,mem_insert] at hit
    have cd := hit.resolve_right (gone c _ dt ct)
    exact False.elim (cn.not_ge (cd.symm ▸ dp.le))
  rintro (rfl|rfl)
  · exact ds
  exact dt

end SixFlags.Chambers
