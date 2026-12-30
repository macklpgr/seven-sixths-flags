import extremal.SixFlags

/-! A selected set of vertices in a rank-four figure. Perturbing a supporting
form produces a descending edge at every vertex other than a chosen root.
Each selected exposed edge is counted in at most two old facets. -/
noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Exposed
open Barany (mids mid_iff Drawing sparse_of_sweep corners)
namespace SixFlags
section Configuration
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] (v : ι → E)
  (h : E →ₗ[ℝ] ℝ) (hv : ∀ i, h (v i) = 1) (hs : ∀ i, IsFace v {i})

omit [Fintype ι] [FiniteDimensional ℝ E] in
include hv hs in
private theorem singleton_rank (i : ι) : rank v ⟨{i},hs i⟩ = 1 := by
  have hi : v i ≠ 0 := fun e => by have z := hv i; rw [e,map_zero] at z; exact zero_ne_one z
  change finrank ℝ ↥(Submodule.span ℝ (v '' ({i} : Set ι))) = 1
  rw [Set.image_singleton,finrank_span_singleton hi]

include hv hs in
private theorem two_points (Z : Face v) (hz : rank v Z = 2) : Z.val.toFinset.card = 2 := by
  let : Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i)) :=
    ⟨⟨h,fun i => by rw [hv]; exact zero_lt_one⟩⟩
  have l : rank v Z ≤ Z.val.toFinset.card := by
    have d := finrank_span_le_card (R := ℝ) (v '' Z.val)
    rw [Set.toFinset_image] at d
    exact d.trans card_image_le
  refine le_antisymm ?_ (hz ▸ l)
  obtain ⟨X,Y,_,he⟩ := diamond v (show ⊥ ≤ Z from bot_le) (by rw [Exposed.rank_bot,hz])
  refine le_trans (card_le_card_of_injOn (t:={X,Y}) (fun i => (⟨{i},hs i⟩ : Face v)) ?_ ?_)
    card_le_two
  · intro i hi
    let I : Face v := ⟨{i},hs i⟩
    have ri : rank v I = 1 := singleton_rank v h hv hs i
    have iz : I ≤ Z := Set.singleton_subset_iff.mpr (Set.mem_toFinset.mp hi)
    have m : I ∈ Set.Ioo (⊥ : Face v) Z :=
      ⟨bot_lt_iff_ne_bot.mpr (fun e => by rw [e,Exposed.rank_bot] at ri; contradiction),
        iz.lt_of_ne (fun e => by rw [e,hz] at ri; contradiction)⟩
    rw [he] at m
    simpa [I] using m
  · intro i _ j _ e
    have a : ({i} : Set ι) = {j} := congrArg (fun X : Face v => X.val) e
    simpa using a

include hv hs in
private theorem pair_down (Y : Face v) (w : E →ₗ[ℝ] ℝ)
    (i : ι) (hi : i ∈ Y.val) (hl : ∃ j ∈ Y.val, w (v j) < w (v i)) :
    ∃ Z : Face v, Z ≤ Y ∧ Z.val.toFinset.card = 2 ∧ i ∈ Z.val ∧
      ∀ j ∈ Z.val, j ≠ i → w (v j) < w (v i) := by
  let : Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i)) :=
    ⟨⟨h,fun j => by rw [hv]; exact zero_lt_one⟩⟩
  obtain ⟨f,hf,ef⟩ := hs i
  have pos (j) (ne : j ≠ i) : 0 < f (v j) :=
    lt_of_le_of_ne (hf j) (Ne.symm (mt (ef j).mpr ne))
  let D := Y.val.toFinset.filter (fun j => w (v j) < w (v i))
  have nd : D.Nonempty := by
    obtain ⟨j,hj,l⟩ := hl
    exact ⟨j,mem_filter.mpr ⟨Set.mem_toFinset.mpr hj,l⟩⟩
  obtain ⟨k,hk,low⟩ := D.exists_min_image (fun j => f (v j)/(w (v i)-w (v j))) nd
  obtain ⟨ky,kl⟩ := mem_filter.mp hk
  have kd := sub_pos.mpr kl
  have ne : k ≠ i := fun e => by rw [e] at kl; exact lt_irrefl _ kl
  let c := f (v k)/(w (v i)-w (v k))
  have cp : 0 < c := div_pos (pos k ne) kd
  let q := f - c • ((w (v i)) • h - w)
  have qe (j) : q (v j) = f (v j) - c*(w (v i)-w (v j)) := by
    simp [q,LinearMap.smul_apply,smul_eq_mul,hv]
  have nn (j) (hj : j ∈ Y.val) : 0 ≤ q (v j) := by
    rw [qe,sub_nonneg]
    by_cases l : w (v j) < w (v i)
    · exact (le_div_iff₀ (sub_pos.mpr l)).mp (low j
        (mem_filter.mpr ⟨Set.mem_toFinset.mpr hj,l⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos cp.le (sub_nonpos.mpr (le_of_not_gt l))).trans (hf j)
  obtain ⟨R,hr⟩ := relative v q nn
  let I : Face v := ⟨{i},hs i⟩
  have ir : I ≤ R := Set.singleton_subset_iff.mpr ((hr i).mpr ⟨hi,by
    rw [qe,sub_self,mul_zero,sub_zero]; exact (ef i).mp (Set.mem_singleton _)⟩)
  have kr : k ∈ R.val := (hr k).mpr ⟨Set.mem_toFinset.mp ky,by
    rw [qe,show c = _ from rfl,div_mul_cancel₀ _ kd.ne',sub_self]⟩
  have il : I < R := ir.lt_of_not_ge (fun e => ne (e kr))
  let g := grading v (r:=rank v ⊤) rfl
  obtain ⟨Z,iz,zr,rz⟩ := g.step il
  have ze : rank v Z = 2 := by
    change rank v Z = rank v I + 1 at rz
    rw [rz,show rank v I = 1 from singleton_rank v h hv hs i]
  refine ⟨Z,fun j hj => ((hr j).mp (zr hj)).1,two_points v h hv hs Z ze,
    iz.le (Set.mem_singleton i),fun j hj nj => ?_⟩
  have e := ((hr j).mp (zr hj)).2
  rw [qe,sub_eq_zero] at e
  exact sub_pos.mp (pos_of_mul_pos_right (e ▸ pos j nj : 0 < c*(w (v i)-w (v j))) cp.le)

def treeEdges := univ.filter (fun Z : Face v => Z.val.toFinset.card = 2)

include hv hs in
/-- Every exposed subconfiguration of m points contains at least m−1 pairs
which are exposed in the entire configuration. -/
theorem subtree (Y : Face v) :
    Y.val.toFinset.card - 1 ≤ ((treeEdges v).filter (fun Z => Z ≤ Y)).card := by
  rcases Y.val.toFinset.eq_empty_or_nonempty with he | ⟨k,hk⟩
  · rw [he,card_empty]; exact Nat.zero_le _
  obtain ⟨w,hw,ew⟩ := hs k
  let U := Y.val.toFinset.erase k
  have hl (i : ι) (hi : i ∈ U) : ∃ j ∈ Y.val, w (v j) < w (v i) := by
    obtain ⟨ne,_⟩ := mem_erase.mp hi
    exact ⟨k,Set.mem_toFinset.mp hk,by
      rw [(ew k).mp (Set.mem_singleton k)]
      exact lt_of_le_of_ne (hw i) (Ne.symm (mt (ew i).mpr ne))⟩
  choose Z le size mem less using fun i : ι => fun hi : i ∈ U =>
    pair_down v h hv hs Y w i (Set.mem_toFinset.mp (mem_erase.mp hi).2) (hl i hi)
  rw [← card_erase_of_mem hk]
  apply card_le_card_of_injOn (s:=U) (fun i => if hi : i ∈ U then Z i hi else Y)
  · intro i hi
    simp only [dite_eq_left (show i ∈ U from hi)]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,size i hi⟩,le i hi⟩
  · intro i hi j hj e
    simp only [dite_eq_left (show i ∈ U from hi),dite_eq_left (show j ∈ U from hj)] at e
    by_contra ne
    exact (less i hi j (e.symm ▸ mem j hj) (Ne.symm ne)).not_ge
      (less j hj i (e ▸ mem i hi) ne).le

include hv hs in
theorem tree_sparse (hd : finrank ℝ E ≤ 4) : (treeEdges v).card ≤ 3 * Fintype.card ι := by
  have vi : Function.Injective v := by
    intro i j e
    obtain ⟨f,_,ef⟩ := hs j
    exact (ef i).mpr (by rw [e]; exact (ef j).mp (Set.mem_singleton _))
  have dr : Drawing v (treeEdges v) 3 :=
    ⟨hs,fun _ hx => (mem_filter.mp hx).2,.inl rfl⟩
  obtain ⟨s,si,sw⟩ := corners v hd h hv vi hs
  refine sparse_of_sweep dr h hv hd ⟨s,si,fun i => ?_⟩
  apply le_trans _ (sw i)
  apply card_le_card
  exact fun X hX => mem_filter.mpr (mem_filter.mp hX)

end Configuration

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem common_two (a x y : L) (hx : g.rk x = 4) (hy : g.rk y = 4) (ne : x ≠ y) :
    ((above g 6 a).filter (fun b => x ≤ b ∧ y ≤ b)).card ≤ 2 := by
  have lt : x < x ⊔ y := le_sup_left.lt_of_not_ge
    (fun e => ne (g.eq_rank (le_sup_right.trans e) (hy.trans hx.symm)).symm)
  have rl := g.strict lt
  by_cases u : g.rk (x ⊔ y) = 5
  · have d : (mids (x ⊔ y) ⊤).card = 2 := mid_count (g:=g) le_top (by rw [g.top,u])
    rw [← d]
    apply card_le_card
    intro b hb
    obtain ⟨hb0,hbx,hby⟩ := mem_filter.mp hb
    have rb := (up_iff.mp hb0).1
    exact mid_iff.mpr ⟨(sup_le hbx hby).lt_of_ne (fun e => by rw [e] at u; omega),
      lt_top_iff_ne_top.mpr (fun e => by rw [e,g.top] at rb; contradiction)⟩
  refine le_trans (card_le_card (t:={x ⊔ y}) ?_) (by simp)
  intro b hb
  obtain ⟨hb0,hbx,hby⟩ := mem_filter.mp hb
  have rb := (up_iff.mp hb0).1
  have le := sup_le hbx hby
  have := g.strict.monotone le
  exact mem_singleton.mpr (g.eq_rank le (by omega)).symm

/-- A planar multiplicity estimate for every selection of rank-four
cofaces of a fixed rank-three element in a rank-seven realization. -/
theorem tree_bound (r : g.Realization E) (a : L) (ha : g.rk a = 3)
    (t : Finset L) (ht : t ⊆ above g 4 a) :
    ∑ b ∈ above g 6 a, ((t.filter (fun x => x ≤ b)).card - 1) ≤ 6*t.card := by
  have ts (x) (hx : x ∈ t) : a < x ∧ g.rk x = 4 := by
    obtain ⟨rx,l⟩ := up_iff.mp (ht hx)
    exact ⟨l.lt_of_ne (fun e => by rw [e] at ha; omega),rx⟩
  obtain ⟨U,hd,v,⟨h,hv⟩,face⟩ := quotient_figure r a ha t ts
  have one (i : ↥t) : IsFace v {i} := by
    have e : ({j : ↥t | j.val ≤ i.val} : Set ↥t) = {i} := by
      ext j
      exact ⟨fun le => Subtype.ext (g.eq_rank le
        ((ts j.val j.property).2.trans (ts i.val i.property).2.symm)),
        fun he => (Set.mem_singleton_iff.mp he) ▸ le_rfl⟩
    rw [← e]
    exact face i.val (ts i.val i.property).1.le
  let Y (b : L) : Face v := if e : a ≤ b then ⟨_,face b e⟩ else ⊤
  have ym (b) (hb : b ∈ above g 6 a) (i : ↥t) :
      i ∈ (Y b).val ↔ i.val ≤ b := by
    have e : Y b = ⟨_,face b (up_iff.mp hb).2⟩ := dite_eq_left (up_iff.mp hb).2
    rw [e]
    rfl
  have size (b) (hb : b ∈ above g 6 a) :
      (Y b).val.toFinset.card = (t.filter (fun x => x ≤ b)).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨i.property,(ym b hb i).mp (Set.mem_toFinset.mp hi)⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    intro x hx
    obtain ⟨xt,xb⟩ := mem_filter.mp hx
    exact ⟨⟨x,xt⟩,Set.mem_toFinset.mpr ((ym b hb _).mpr xb),rfl⟩
  have cost (Z) (hz : Z ∈ treeEdges v) :
      ((above g 6 a).filter (fun b => Z ≤ Y b)).card ≤ 2 := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < Z.val.toFinset.card by
      rw [(mem_filter.mp hz).2]; decide)
    apply le_trans _ (common_two (g:=g) a i.val j.val (ts _ i.property).2
      (ts _ j.property).2 (fun e => ne (Subtype.ext e)))
    apply card_le_card
    intro b hb
    obtain ⟨hb,le⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,(ym b hb i).mp (le (Set.mem_toFinset.mp hi)),
      (ym b hb j).mp (le (Set.mem_toFinset.mp hj))⟩
  have plan := tree_sparse v h hv one hd
  rw [Fintype.card_coe] at plan
  calc
    _ ≤ ∑ b ∈ above g 6 a, ((treeEdges v).filter (fun Z => Z ≤ Y b)).card := by
      apply sum_le_sum
      intro b hb
      rw [← size b hb]
      exact subtree v h hv one (Y b)
    _ = ∑ Z ∈ treeEdges v, ((above g 6 a).filter (fun b => Z ≤ Y b)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _Z ∈ treeEdges v, 2 := sum_le_sum cost
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; omega

end SixFlags
