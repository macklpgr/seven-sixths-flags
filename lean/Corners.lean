import Planar

/-! Count corners of selected polygons through their vertices. Every
selected edge contributes two ends, and each vertex of a polygon costs
at most one end before we can use the selective planar estimate. -/
noncomputable section
open scoped Classical
open Finset Module Kalai SixFlags.Sweep
open Barany (transpose)
namespace Seven

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  {d : ℕ} {g : Grading L d}

/-- Double counting the ends of edges of a single polygon. -/
theorem polygonEnds (x : L) (T : Finset L) (sub : T ⊆ under g 2 x) :
    ∑ v ∈ under g 1 x, (T.filter (v ≤ ·)).card = T.card * 2 := by
  rw [transpose (under g 1 x) T (· ≤ ·)]
  apply sum_const_nat
  intro e he
  obtain ⟨re,ex⟩ := mem_under.mp (sub he)
  have eq : (under g 1 x).filter (· ≤ e) = under g 1 e := by
    ext v
    simp only [mem_filter,mem_under]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ex⟩,h.2⟩⟩
  rw [eq,endsCount re]

theorem polygonSize {x : L} (rx : g.rk x = 3) :
    (under g 1 x).card = (under g 2 x).card := by
  have e := polygonEnds (g:=g) x (under g 2 x) Subset.rfl
  have count : ∀ v ∈ under g 1 x, ((under g 2 x).filter (v ≤ ·)).card = 2 := by
    intro v hv
    obtain ⟨rv,vx⟩ := mem_under.mp hv
    rw [middle (g:=g) (a:=v) (k:=2) (by rw [rv]) rx,diamondCount (g:=g) vx (by omega)]
  rw [sum_const_nat count] at e
  omega

/-- Count vertices where both sides of a polygon belong to U. -/
def corner (U : Finset L) (v x : L) :=
  ((U.filter (v ≤ ·)).filter (· ≤ x)).card - 1

theorem cornerLower (U T : Finset L) (x : L) (rx : g.rk x = 3)
    (sub : T ⊆ under g 2 x) (tu : T ⊆ U)
    (dense : 3*(under g 2 x).card ≤ 4*T.card) :
    T.card ≤ 2 * ∑ v ∈ under g 1 x, corner U v x := by
  have each : ∀ v ∈ under g 1 x, (T.filter (v ≤ ·)).card ≤ corner U v x + 1 := by
    intro v _
    have h : T.filter (v ≤ ·) ⊆ (U.filter (v ≤ ·)).filter (· ≤ x) := by
      intro e he
      obtain ⟨he,ve⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨tu he,ve⟩,(mem_under.mp (sub he)).2⟩
    have := card_le_card h
    unfold corner
    omega
  have h := sum_le_sum each
  rw [polygonEnds x T sub,sum_add_distrib,sum_const,smul_eq_mul,mul_one,polygonSize rx] at h
  omega

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (r : g.Realization E)

omit [Fintype L] in
/-- In the quotient of the five-space by a vertex, polygons with two
marked sides give distinct exposed pairs. -/
theorem cornerUpper (W : Submodule ℝ E) (hw : finrank ℝ W = 5)
    (U S : Finset L) (hu : ∀ e ∈ U, g.rk e = 2 ∧ plane r e ≤ W)
    (hs : ∀ x ∈ S, g.rk x = 3 ∧ plane r x ≤ W)
    (v : L) (rv : g.rk v = 1) :
    ∑ x ∈ S with v ≤ x, corner U v x ≤ 3 * (U.filter (v ≤ ·)).card := by
  let t := U.filter (v ≤ ·)
  let F := S.filter (v ≤ ·)
  rcases F.eq_empty_or_nonempty with h|⟨z,hz⟩
  · change ∑ x ∈ F, corner U v x ≤ _
    simp [h]
  have vw := (plane_le r (mem_filter.mp hz).2).trans (hs _ (mem_filter.mp hz).1).2
  have ts : ∀ e ∈ t, v < e ∧ g.rk e = g.rk v + 1 ∧ plane r e ≤ W := by
    intro e he
    obtain ⟨he,ve⟩ := mem_filter.mp he
    obtain ⟨re,ew⟩ := hu _ he
    exact ⟨ve.lt_of_ne (by rintro rfl; omega),by omega,ew⟩
  apply selective r v W t F 1 vw (by omega) ts (fun x hx => (mem_filter.mp hx).2)
  intro a ha b hb ne
  have ra := (hu _ (mem_filter.mp ha).1).1
  have rb := (hu _ (mem_filter.mp hb).1).1
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,ax,bx⟩ := mem_filter.mp hx
  obtain ⟨hy,ay,by'⟩ := mem_filter.mp hy
  exact unique_mid (k:=2) (hs _ (mem_filter.mp hx).1).1 (hs _ (mem_filter.mp hy).1).1
    ra rb ax ay bx by' ne

/-- The section bound of Lemma 2, allowing a different selection on
each polygon. Only the selected sides in this section enter the union. -/
theorem sectionEstimate {g : Grading L 7} (r : g.Realization E)
    (A B : Finset L) (R : L → L → Prop)
    (hA : ∀ x ∈ A, g.rk x = 3) (hB : ∀ b ∈ B, g.rk b = 2) (ord : ∀ x b, R x b → b ≤ x)
    (dense : ∀ x ∈ A, 3*(under g 2 x).card ≤ 4*(down B R x).card)
    (W : Submodule ℝ E) (S : Finset L) (hw : finrank ℝ W = 5) (sa : S ⊆ A)
    (sw : ∀ x ∈ S, plane r x ≤ W) :
    ∑ x ∈ S, (down B R x).card ≤ 12 * (S.biUnion (down B R)).card := by
  let U := S.biUnion (down B R)
  have side : ∀ x, down B R x ⊆ under g 2 x := by
    intro x e he
    obtain ⟨hb,re⟩ := mem_filter.mp he
    exact mem_under.mpr ⟨hB e hb,ord x e re⟩
  have hu : ∀ e ∈ U, g.rk e = 2 ∧ plane r e ≤ W := by
    intro e he
    obtain ⟨x,hx,ex⟩ := mem_biUnion.mp he
    obtain ⟨re,le⟩ := mem_under.mp (side x ex)
    exact ⟨re,(plane_le r le).trans (sw _ hx)⟩
  have hs : ∀ x ∈ S, g.rk x = 3 ∧ plane r x ≤ W := fun x hx => ⟨hA x (sa hx),sw x hx⟩
  have lower : ∀ x ∈ S, (down B R x).card ≤ 2 * ∑ v ∈ under g 1 x, corner U v x := by
    intro x hx
    exact cornerLower U _ x (hs _ hx).1 (side x)
      (fun e he => mem_biUnion.mpr ⟨x,hx,he⟩) (dense x (sa hx))
  have upper := sum_le_sum (s:=layer g 1) (fun v hv =>
    cornerUpper r W hw U S hu hs v (mem_layer.mp hv))
  have ends : ∑ v ∈ layer g 1, (U.filter (v ≤ ·)).card = U.card * 2 := by
    rw [transpose (layer g 1) U (· ≤ ·)]
    exact sum_const_nat fun e he => endsCount (hu _ he).1
  rw [← Finset.mul_sum,ends] at upper
  have switch : ∑ x ∈ S, ∑ v ∈ under g 1 x, corner U v x =
      ∑ v ∈ layer g 1, ∑ x ∈ S with v ≤ x, corner U v x := by
    simp only [under,sum_filter]
    rw [sum_comm]
  apply (sum_le_sum lower).trans
  rw [← Finset.mul_sum,switch]
  exact (Nat.mul_le_mul_left 2 upper).trans_eq (by unfold U; ring)

end Seven
