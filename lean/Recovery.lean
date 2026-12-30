import DualMarks

/-! Recovery from a pair of edges. If a good polygon cannot recover the
chosen line, its shortness lets us find a vertex flanked by two bad
neighbors. We count such corners uniformly, including triangles. -/
noncomputable section
open scoped Classical
open Finset Module Kalai SixFlags.Sweep Submodule

namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {g : Grading L 8} (r : g.Realization E)

def linesAt (b : L) : Finset (Submodule ℝ E) :=
  if (under g 2 b).card ≤ 600 then
    ((under g 2 b).powersetCard 2).image (fun p => p.inf (plane r))
  else ∅

def kept (z : Submodule ℝ E) (T : L) :=
  (under g 3 T).filter fun b => z ≤ plane r b ∧ z ∈ linesAt r b

omit [FiniteDimensional ℝ E] in
theorem lineCount (b : L) : (linesAt r b).card ≤ 179700 := by
  unfold linesAt
  split
  next h =>
    apply card_image_le.trans
    rw [card_powersetCard]
    apply (Nat.choose_le_choose 2 h).trans
    rw [Nat.choose_two_right]
  next => simp

omit [FiniteDimensional ℝ E] in
theorem lineWitness (b : L) (z : Submodule ℝ E) (h : z ∈ linesAt r b) :
    ∃ a c, z = plane r a ⊓ plane r c := by
  unfold linesAt at h
  split at h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨a,c,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    exact ⟨a,c,by rw [inf_insert,inf_singleton]⟩
  · simp at h

private theorem recoverPair {b a c : L} (rb : g.rk b = 3)
    (short : (under g 2 b).card ≤ 600) (ha : a ∈ under g 2 b) (hc : c ∈ under g 2 b)
    (ne : a ≠ c) {z : Submodule ℝ E} (rz : finrank ℝ z = 1)
    (za : z ≤ plane r a) (zc : z ≤ plane r c) : z ∈ linesAt r b := by
  obtain ⟨ra,ab⟩ := mem_under.mp ha
  obtain ⟨rc,cb⟩ := mem_under.mp hc
  have dim := finrank_sup_add_finrank_inf_eq (plane r a) (plane r c)
  rw [span_two r (k:=2) rb ra rc ab cb ne,plane_rank,plane_rank,plane_rank,rb,ra,rc] at dim
  have meet := eq_of_le_of_finrank_le (le_inf za zc) (by omega)
  rw [linesAt,ite_eq_left short]
  refine mem_image.mpr ⟨{a,c},mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨a,c,ne,rfl⟩⟩,?_⟩
  · exact insert_subset ha (singleton_subset_iff.mpr hc)
  · rw [inf_insert,inf_singleton,meet]

private theorem avoidingVertex {b : L} (rb : g.rk b = 3)
    (short : (under g 2 b).card ≤ 600) {z : Submodule ℝ E} (rz : finrank ℝ z = 1)
    (miss : z ∉ linesAt r b) :
    ∃ v ∈ under g 1 b, ∀ a ∈ under g 2 b, v ≤ a → ¬ z ≤ plane r a := by
  have zero := g.bot
  by_cases h : ∃ c ∈ under g 2 b, z ≤ plane r c
  · obtain ⟨c,hc,zc⟩ := h
    have rc := (mem_under.mp hc).1
    have n : ¬ b ≤ c := fun t => by have := g.strict.monotone t; omega
    obtain ⟨v,_,vb,rv,nv⟩ := g.escape bot_le bot_le n
    refine ⟨v,mem_under.mpr ⟨by omega,vb⟩,?_⟩
    intro a ha va za
    exact miss (recoverPair r rb short ha hc (fun e => nv (e ▸ va)) rz za zc)
  · obtain ⟨v,_,vb,rv⟩ := g.step (show ⊥ < b from bot_le.lt_of_ne (by rintro e; rw [e] at zero; omega))
    exact ⟨v,mem_under.mpr ⟨by omega,vb⟩,fun a ha _ za => h ⟨a,ha,za⟩⟩

/-- Facets flanking one another at a vertex of a three-face. -/
private def flank (g : Grading L 8) (v b c : L) : Prop :=
  ∃ a ∈ under g 2 b, v ≤ a ∧ a ≤ c

/-- At any specified vertex, a polygon faces at most two other polygons. -/
private theorem atMostTwoFlanks {T v c : L} (ht : g.rk T = 4) (rv : g.rk v = 1)
    (vc : v ≤ c) (hc : c ∈ under g 3 T) (F : Finset L)
    (sub : F ⊆ under g 3 T) (out : c ∉ F) :
    (F.filter (fun b => flank g v b c)).card ≤ 2 := by
  obtain ⟨rc,ct⟩ := mem_under.mp hc
  let D := F.filter fun b => flank g v b c
  have edge : ∀ b ∈ D, ∃ a ∈ under g 2 b, v ≤ a ∧ a ≤ c :=
    fun _ h => (mem_filter.mp h).2
  choose! a ha hv hc' using edge
  have n (b : L) (hb : b ∈ D) : b ≠ c := fun e => out (e ▸ (mem_filter.mp hb).1)
  have bt (b : L) (hb : b ∈ D) : a b < b ∧ b < T ∧ b ≠ c := by
    obtain ⟨rb,bt⟩ := mem_under.mp (sub (mem_filter.mp hb).1)
    obtain ⟨ra,ab⟩ := mem_under.mp (ha _ hb)
    exact ⟨ab.lt_of_ne (by intro e; rw [e] at ra; omega),
      bt.lt_of_ne (by intro e; rw [e] at rb; omega),n b hb⟩
  have two : ((under g 2 c).filter (v ≤ ·)).card = 2 := by
    rw [middle (g:=g) (a:=v) (k:=2) (by rw [rv]) rc,diamondCount (g:=g) vc (by omega)]
  apply le_trans _ two.le
  apply card_le_card_of_injOn a
  · intro b hb
    exact mem_filter.mpr ⟨mem_under.mpr ⟨(mem_under.mp (ha _ hb)).1,hc' _ hb⟩,hv _ hb⟩
  · intro b hb d hd e
    have ra := (mem_under.mp (ha b hb)).1
    have ac := (hc' b hb).lt_of_ne (by intro h; rw [h] at ra; omega)
    have ct' := ct.lt_of_ne (by intro h; rw [h] at rc; omega)
    exact (g.other ac ct' (by omega)).unique (bt b hb) (by rw [e]; exact bt d hd)

/-- A common edge of two good facets has to contain the chosen line. -/
private theorem inEdge {T a b c : L} (ht : g.rk T = 4)
    (hb : b ∈ under g 3 T) (hc : c ∈ under g 3 T) (bc : b ≠ c)
    (ha : a ∈ under g 2 b) (ac : a ≤ c)
    {z : Submodule ℝ E} (zb : z ≤ plane r b) (zc : z ≤ plane r c) : z ≤ plane r a := by
  obtain ⟨rb,bt⟩ := mem_under.mp hb
  obtain ⟨rc,ct⟩ := mem_under.mp hc
  obtain ⟨ra,ab⟩ := mem_under.mp ha
  have dim := finrank_sup_add_finrank_inf_eq (plane r b) (plane r c)
  rw [span_two r (k:=3) ht rb rc bt ct bc,plane_rank,plane_rank,plane_rank,ht,rb,rc] at dim
  have eq := eq_of_le_of_finrank_le (le_inf (plane_le r ab) (plane_le r ac))
    (by rw [plane_rank,ra]; omega)
  exact (le_inf zb zc).trans eq.ge

private theorem twoBad {T b v : L} (ht : g.rk T = 4) (hb : b ∈ under g 3 T)
    (hv : v ∈ under g 1 b) {z : Submodule ℝ E} (zb : z ≤ plane r b)
    (avoid : ∀ a ∈ under g 2 b, v ≤ a → ¬ z ≤ plane r a)
    (M : Finset L) (bad : ∀ c ∈ under g 3 T, ¬ z ≤ plane r c → c ∈ M) :
    2 ≤ ((M.filter (v ≤ ·)).filter (flank g v b)).card := by
  obtain ⟨rb,bt⟩ := mem_under.mp hb
  obtain ⟨rv,vb⟩ := mem_under.mp hv
  let D := (under g 2 b).filter (v ≤ ·)
  have two : D.card = 2 := by
    unfold D
    rw [middle (g:=g) (a:=v) (k:=2) (by rw [rv]) rb,diamondCount (g:=g) vb (by omega)]
  have adj : ∀ a ∈ D, ∃ c ∈ under g 3 T, a ≤ c ∧ b ≠ c := by
    intro a ha
    obtain ⟨ra,ab⟩ := mem_under.mp (mem_filter.mp ha).1
    obtain ⟨c,⟨ac,ct,ne⟩,_⟩ := g.other
      (ab.lt_of_ne (by rintro rfl; omega)) (bt.lt_of_ne (by rintro rfl; omega)) (by omega)
    have := g.strict ac
    have := g.strict ct
    exact ⟨c,mem_under.mpr ⟨by omega,ct.le⟩,ac.le,ne.symm⟩
  choose! c hc ac ne using adj
  apply two.ge.trans
  apply card_le_card_of_injOn c
  · intro a ha
    obtain ⟨ab,va⟩ := mem_filter.mp ha
    have mark := bad _ (hc _ ha) (fun zc =>
      avoid _ ab va (inEdge r ht hb (hc _ ha) (ne _ ha) ab (ac _ ha) zb zc))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mark,va.trans (ac _ ha)⟩,a,ab,va,ac _ ha⟩
  · intro a ha e he eq
    by_contra n
    obtain ⟨ra,ab⟩ := mem_under.mp (mem_filter.mp ha).1
    obtain ⟨re,eb⟩ := mem_under.mp (mem_filter.mp he).1
    exact ne _ ha (unique_mid (k:=2) rb (mem_under.mp (hc _ ha)).1 ra re
      ab (ac _ ha) eb (by rw [eq]; exact ac _ he) n)

/-- The marked neighbors through v give a bound even for triangles.
No charge is possible if there is only one mark. -/
private theorem atVertex {T v : L} (ht : g.rk T = 4) (rv : g.rk v = 1)
    (M F : Finset L) (ms : M ⊆ under g 3 T) (fs : F ⊆ under g 3 T)
    (disj : ∀ c ∈ M, c ∉ F)
    (both : ∀ b ∈ F, 2 ≤ ((M.filter (v ≤ ·)).filter (flank g v b)).card) :
    F.card ≤ 2*((M.filter (v ≤ ·)).card - 1) := by
  have count := Barany.rows F (M.filter (v ≤ ·)) (flank g v) (b:=2) both
    (fun c hc => atMostTwoFlanks ht rv (mem_filter.mp hc).2
      (ms (mem_filter.mp hc).1) F fs (disj _ (mem_filter.mp hc).1))
  rcases F.eq_empty_or_nonempty with e|⟨b,hb⟩
  · simp [e]
  have two := (both b hb).trans (card_filter_le _ _)
  omega

private theorem shortLoss {T : L} (ht : g.rk T = 4)
    (z : Submodule ℝ E) (rz : finrank ℝ z = 1) (S : Finset L) (sub : S ⊆ under g 3 T)
    (good : ∀ b ∈ S, z ≤ plane r b ∧ (under g 2 b).card ≤ 600 ∧ z ∉ linesAt r b) :
    S.card ≤ 12*(badFacets r z T).card := by
  let M := badFacets r z T
  have ms : M ⊆ under g 3 T := filter_subset _ _
  let F (v : L) := S.filter fun b => 2 ≤ ((M.filter (v ≤ ·)).filter (flank g v b)).card
  have hit : S ⊆ (under g 1 T).biUnion F := by
    intro b hb
    obtain ⟨zb,short,miss⟩ := good _ hb
    obtain ⟨rb,bt⟩ := mem_under.mp (sub hb)
    obtain ⟨v,hv,avoid⟩ := avoidingVertex r rb short rz miss
    obtain ⟨rv,vb⟩ := mem_under.mp hv
    exact mem_biUnion.mpr ⟨v,mem_under.mpr ⟨rv,vb.trans bt⟩,mem_filter.mpr
      ⟨hb,twoBad r ht (sub hb) hv zb avoid M (fun _ hc h => mem_filter.mpr ⟨hc,h⟩)⟩⟩
  have bound : ∀ v ∈ under g 1 T, (F v).card ≤ 2*((M.filter (v ≤ ·)).card - 1) := by
    intro v hv
    apply atVertex ht (mem_under.mp hv).1 M _ ms ((filter_subset _ _).trans sub) _
      (fun _ h => (mem_filter.mp h).2)
    exact fun c hc h => (mem_filter.mp hc).2 (good _ (mem_filter.mp h).1).1
  apply ((card_le_card hit).trans card_biUnion_le).trans
  apply (sum_le_sum bound).trans
  rw [← Finset.mul_sum]
  exact (Nat.mul_le_mul_left 2 (vertexMarks r ht M ms)).trans_eq (by unfold M; ring)

/-- Bound all discarded incidences at T. Besides the bad facets, short
facets without recovery use the marked-vertex count. The remaining long
facets are charged to their lengths. -/
theorem recovery {T : L} (ht : g.rk T = 4) (z : Submodule ℝ E) (rz : finrank ℝ z = 1) :
    100*((under g 3 T).card - (kept r z T).card) ≤
      1500*(badFacets r z T).card + (under g 3 T).card := by
  let S := (under g 3 T).filter fun b =>
    z ≤ plane r b ∧ (under g 2 b).card ≤ 600 ∧ z ∉ linesAt r b
  let D := (under g 3 T).filter fun b => 600 < (under g 2 b).card
  have sl := shortLoss r ht z rz S (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have dl : D.card * 600 ≤ 6*(under g 3 T).card := by
    have h : ∀ b ∈ D, 600 ≤ (under g 2 b).card := fun _ hb => (mem_filter.mp hb).2.le
    have q := sum_le_sum h
    rw [sum_const,smul_eq_mul] at q
    apply q.trans
    apply le_trans _ (lengths r ht)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have cover : under g 3 T ⊆ kept r z T ∪ badFacets r z T ∪ S ∪ D := by
    intro b hb
    by_cases long : 600 < (under g 2 b).card
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hb,long⟩))
    apply mem_union.mpr
    left
    by_cases h : z ≤ plane r b
    · by_cases l : z ∈ linesAt r b
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hb,h,l⟩))))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hb,h,le_of_not_gt long,l⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hb,h⟩))))
  have total := card_le_card cover
  have := card_union_le (kept r z T) (badFacets r z T)
  have := card_union_le (kept r z T ∪ badFacets r z T) S
  have := card_union_le (kept r z T ∪ badFacets r z T ∪ S) D
  omega

end Seven
