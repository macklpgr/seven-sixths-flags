import Six.FanData
import Six.Carriers
import Six.Derivative

/-! Transport along the chambers containing a given face. Matrices
are restricted by first subtracting a global linear form on that face. -/
noncomputable section
open scoped Classical Matrix
open Finset Module Kalai
namespace SixFlags.Chambers
open Trace

variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6} [Fintype L]
  {E : Type} [AddCommGroup E] [Module ℝ E] {r : g.Realization E}
  {A : Shell L (Chamber g)} {D : Finset L} (V : Valid r A)

def neighbors (g : Grading L 6) (D : Finset L) := univ.filter
  fun i => i ∉ D ∧ occurs g (insert i D)

theorem nbr {i : L} : i ∈ neighbors g D ↔ i ∉ D ∧ occurs g (insert i D) := by
  simp [neighbors]

theorem step_in {s : Chamber g} (sub : ∀ j ∈ D, live s j) {i : L}
    (hi : live s i) (n : i ∉ D) : i ∈ neighbors g D := by
  refine nbr.mpr ⟨n,s,fun a ha => ?_⟩
  rcases mem_insert.mp ha with rfl|h
  · exact hi
  exact sub a h

theorem has_neighbor (occ : occurs g D) (dim : D.card < 5) : (neighbors g D).Nonempty := by
  obtain ⟨s,hs⟩ := occ
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card (dim.trans_eq (Carrier.five s).symm)
  exact ⟨i,step_in hs ((Carrier.mem_all s i).mp hi) out⟩

namespace Valid
include V

theorem incident (s : Chamber g) : D ⊆ raysAt A.x s ↔ ∀ j ∈ D, live s j := by
  simp [subset_iff,raysAt,V.col]

/-- Equality across a common wall implies equality across the star.
An earlier chamber is found across a ray missed by the first one. -/
theorem along (occ : occurs g D) (work : Chamber g → ℝ)
    (agree : ∀ s t W, D ⊆ W → W.card = 4 → W ⊆ raysAt A.x s → W ⊆ raysAt A.x t →
      work s = work t) :
    ∃ c, ∀ s, D ⊆ raysAt A.x s → work s = c := by
  let S := univ.filter fun s => D ⊆ raysAt A.x s
  obtain ⟨s,l⟩ := occ
  obtain ⟨a,ha,min⟩ := S.exists_min_image A.o ⟨s,mem_filter.mpr ⟨mem_univ _,(V.incident s).mpr l⟩⟩
  refine ⟨work a,?_⟩
  by_contra! fail
  obtain ⟨s,ds,ne⟩ := fail
  obtain ⟨b,hb,first⟩ := (S.filter fun u => work u ≠ work a).exists_min_image A.o
    ⟨s,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ds⟩,ne⟩⟩
  obtain ⟨bs,no⟩ := mem_filter.mp hb
  have db := (mem_filter.mp bs).2
  have lt := (min _ bs).lt_of_ne (fun h => no (congrArg work (A.inj h).symm))
  obtain ⟨i,ip,ia⟩ := (A.sep a b lt).1
  obtain ⟨t,earlier,rest⟩ := A.earlier b i ip
  have di : i ∉ D := fun m => (mem_filter.mp ((mem_filter.mp ha).2 m)).2 ia
  let W := (raysAt A.x b).erase i
  have dw : D ⊆ W := fun j hj => mem_erase.mpr ⟨fun e => di (e ▸ hj),db hj⟩
  have wt : W ⊆ raysAt A.x t := fun j hj => mem_filter.mpr ⟨mem_univ _,
    rest _ (mem_erase.mp hj).1 (mem_filter.mp (mem_erase.mp hj).2).2⟩
  have four : W.card = 4 := by
    have m : i ∈ raysAt A.x b := mem_filter.mpr ⟨mem_univ _,ip.ne'⟩
    unfold W; rw [card_erase_of_mem m,raysAt_card,A.size]
  have eq := agree b t W dw four (erase_subset _ _) wt
  exact earlier.not_ge (first t (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dw.trans wt⟩,
    eq ▸ no⟩))

theorem vanish_mass {i : L} (hi : i ∉ D) (non : i ∉ neighbors g D)
    (h : L → ℝ) (n : ℕ) (s : Chamber g) : A.mass D h n s * A.x i s = 0 := by
  by_cases zero : A.x i s = 0
  · exact mul_eq_zero_of_right _ zero
  have miss : ¬ D ⊆ raysAt A.x s := fun sub =>
    non (step_in ((V.incident _).mp sub) ((V.col _ _).mp zero) hi)
  obtain ⟨j,hj,hj'⟩ := not_subset.mp miss
  have z : A.x j s = 0 := Classical.byContradiction fun e => hj' (mem_filter.mpr ⟨mem_univ _,e⟩)
  have p : (∏ i ∈ D, A.x i s) = 0 := prod_eq_zero hj z
  simp [Shell.mass,p]

theorem vanished {i : L} (hi : i ∉ D) (non : i ∉ neighbors g D)
    (h : L → ℝ) (n : ℕ) : A.mat (insert i D) h n = 0 := by
  ext j k
  simp [Shell.mat,A.mass_insert hi,V.vanish_mass hi non]

theorem trim (h : L → ℝ) (n : ℕ) {x y : L → ℝ} (eq : ∀ i, i ∈ D ∨ i ∈ neighbors g D → x i = y i) :
    A.mat D h n *ᵥ x = A.mat D h n *ᵥ y := by
  funext i
  refine sum_congr rfl fun j _ => ?_
  by_cases active : j ∈ D ∨ j ∈ neighbors g D
  · rw [eq _ active]
  obtain ⟨jd,jn⟩ := not_or.mp active
  have z : A.mat D h n i j = 0 := by
    change (∑ s, A.mass D h n s * A.x i s * A.x j s) = 0
    exact sum_eq_zero fun s _ => by rw [mul_right_comm, V.vanish_mass jd jn,zero_mul]
  simp only [z,zero_mul]

theorem cover (h : L → ℝ) {n : ℕ} (size : D.card + n = 3) (occ : occurs g D) (x : L → ℝ) :
    ∃ y : L → ℝ, (∀ i, i ∉ neighbors g D → y i = 0) ∧ A.mat D h n *ᵥ x = A.mat D h n *ᵥ y := by
  obtain ⟨s,hs⟩ := occ
  have liveD (i : ↥D) := (V.col s i.val).mpr (hs i.val i.property)
  choose f hf fi fz using fun i : ↥D => A.coord s i.val (liveD i)
  let u := ∑ i : ↥D, x i.val • f i
  have hu : u ∈ A.forms := A.forms.sum_mem fun i _ => A.forms.smul_mem _ (hf i)
  have eq (i : ↥D) : u i.val = x i.val := by
    unfold u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_eq_single i]
    · simp [fi]
    · exact fun j _ ne => by
        simp [fz j _ (liveD i) (fun h => ne (Subtype.ext h.symm))]
    · simp
  let y : L → ℝ := fun i => if i ∈ neighbors g D then (x-u) i else 0
  refine ⟨y,fun i hi => by simp [y,hi],?_⟩
  have e : A.mat D h n *ᵥ (x-u) = A.mat D h n *ᵥ y := by
    apply V.trim
    intro i hi
    by_cases b : i ∈ neighbors g D
    · simp [y,b]
    have v : u i = x i := eq ⟨i,hi.resolve_right b⟩
    simp [y,b,v]
  rwa [Matrix.mulVec_sub,A.kill D h n size hu,sub_zero] at e

theorem connected (occ : occurs g D) (size : D.card < 4)
    (f : ↥(neighbors g D) → ℝ)
    (pair : ∀ i j : ↥(neighbors g D), i.val ≠ j.val →
      occurs g (insert j.val (insert i.val D)) → f i = f j) :
    ∃ c, ∀ i, f i = c := by
  have common (s : Chamber g) : ∃ c, D ⊆ raysAt A.x s →
      ∀ i : ↥(neighbors g D), live s i.val → f i = c := by
    by_cases b : ∃ i : ↥(neighbors g D), live s i.val
    · obtain ⟨i,hi⟩ := b
      refine ⟨f i,fun ds j hj => ?_⟩
      by_cases ne : j.val = i.val
      · exact congrArg f (Subtype.ext ne)
      refine pair j i ne ⟨s,fun k hk => ?_⟩
      simp only [mem_insert] at hk
      rcases hk with rfl|rfl|hk
      · exact hi
      · exact hj
      exact (V.incident s).mp ds _ hk
    exact ⟨0,fun _ i hi => (b ⟨i,hi⟩).elim⟩
  choose w hw using common
  have same : ∃ c, ∀ s, D ⊆ raysAt A.x s → w s = c := by
    apply V.along occ
    intro s t W dw four ws wt
    obtain ⟨i,iw,id⟩ := exists_mem_notMem_of_card_lt_card (size.trans_eq four.symm)
    have ls := (V.incident s).mp ws _ iw
    let j : ↥(neighbors g D) := ⟨i,step_in ((V.incident s).mp (dw.trans ws)) ls id⟩
    exact (hw s (dw.trans ws) j ls).symm.trans
      (hw t (dw.trans wt) j ((V.incident t).mp wt _ iw))
  obtain ⟨c,hc⟩ := same
  refine ⟨c,fun i => ?_⟩
  obtain ⟨s,hs⟩ := (nbr.mp i.property).2
  have ds : D ⊆ raysAt A.x s := (V.incident _).mpr fun j hj => hs _ (mem_insert_of_mem hj)
  exact (hw s ds i (hs _ (mem_insert_self _ _))).trans (hc s ds)

end Valid
end SixFlags.Chambers
