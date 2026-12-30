import Main
import extremal.SixTree

/-! Selective planar estimates. We apply the exposed-pair tree of
flags-and-faces to a configuration in a subspace of a quotient.
In particular the subspace need not be a supporting flat. -/
noncomputable section
open scoped Classical
open Finset Module Kalai Kalai.Exposed SixFlags.Sweep
open Barany (mids mid_iff transpose)
namespace Seven
variable {L E : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {g : Grading L d} (r : g.Realization E)

def layer (g : Grading L d) (k : ℕ) := univ.filter fun x => g.rk x = k
def under (g : Grading L d) (k : ℕ) (y : L) := (layer g k).filter (· ≤ y)

@[simp] theorem mem_layer {x : L} {k : ℕ} :
    x ∈ layer g k ↔ g.rk x = k := by simp [layer]

@[simp] theorem mem_under {x y : L} {k : ℕ} :
    x ∈ under g k y ↔ g.rk x = k ∧ x ≤ y := by simp [under]

theorem middle {a b : L} {k : ℕ} (ra : g.rk a + 1 = k) (rb : g.rk b = k + 1) :
    (under g k b).filter (a ≤ ·) = mids a b := by
  ext x
  rw [mem_filter,mem_under,mid_iff]
  constructor
  · rintro ⟨⟨e,h⟩,l⟩
    exact ⟨l.lt_of_ne (by rintro rfl; omega), h.lt_of_ne (by rintro rfl; omega)⟩
  · rintro ⟨l,h⟩
    have := g.strict l
    have := g.strict h
    exact ⟨⟨by omega,h.le⟩,l.le⟩

theorem diamondCount {a b : L} (ab : a ≤ b) (e : g.rk b = g.rk a + 2) :
    (mids a b).card = 2 := by
  obtain ⟨x,y,ne,q⟩ := g.diamond ab e
  refine card_eq_two.mpr ⟨x,y,ne,?_⟩
  ext z
  rw [mid_iff,← Set.mem_Ioo,q]
  simp

theorem endsCount {e : L} (he : g.rk e = 2) : (under g 1 e).card = 2 := by
  have a := middle (a:=(⊥ : L)) (k:=1) (by rw [g.bot]) he
  rw [filter_true_of_mem (fun _ _ => bot_le)] at a
  rw [a]
  exact diamondCount (g:=g) bot_le (by rw [g.bot,he])

omit [Fintype L] in
/-- Selected vertices above a are represented at height one inside W/a.
Each pair can pay at most k times in the family F. -/
theorem selective (a : L) (W : Submodule ℝ E) (t F : Finset L) (k : ℕ)
    (aw : plane r a ≤ W) (wd : finrank ℝ W ≤ g.rk a + 4)
    (ts : ∀ x ∈ t, a < x ∧ g.rk x = g.rk a + 1 ∧ plane r x ≤ W)
    (af : ∀ b ∈ F, a ≤ b)
    (pairs : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (F.filter (fun b => x ≤ b ∧ y ≤ b)).card ≤ k) :
    ∑ b ∈ F, ((t.filter (fun x => x ≤ b)).card - 1) ≤ (3*k)*t.card := by
  let U := plane r a
  let D := W.map U.mkQ
  have hd : finrank ℝ D ≤ 4 := by
    have e := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict W)
    have m : (LinearMap.ker (U.mkQ.domRestrict W)).map W.subtype = plane r a := by
      ext x
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨y,h,rfl⟩
        exact (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.mem_ker.mp h)
      · intro hx
        exact ⟨⟨x,aw hx⟩,LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero U).mpr hx),rfl⟩
    rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq W,m,plane_rank] at e
    unfold D
    omega
  let v (i : ↥t) : D := (r.form a (r.vec i.val))⁻¹ •
    (⟨U.mkQ (r.vec i.val),Submodule.mem_map.mpr
      ⟨_,(ts _ i.property).2.2 (on_plane r le_rfl),rfl⟩⟩ : D)
  let w (b : L) (ab : a ≤ b) := (U.liftQ (r.form b) (plane_zero r ab)).domRestrict D
  have ev (b : L) (ab : a ≤ b) (i : ↥t) :
      w b ab (v i) = (r.form a (r.vec i.val))⁻¹ * r.form b (r.vec i.val) := by
    unfold v
    rw [map_smul,smul_eq_mul]
    rfl
  have nz (i : ↥t) : r.form a (r.vec i.val) ≠ 0 :=
    (pos r (ts _ i.property).1.not_ge).ne'
  have hv (i : ↥t) : w a le_rfl (v i) = 1 := by rw [ev a le_rfl,inv_mul_cancel₀ (nz i)]
  have face (b : L) (ab : a ≤ b) : IsFace v {i | i.val ≤ b} := by
    refine ⟨w b ab, fun i => ?_, fun i => ?_⟩
    · rw [ev b ab]
      exact mul_nonneg (inv_nonneg.mpr (r.nn _ _)) (r.nn _ _)
    rw [ev b ab,mul_eq_zero,inv_eq_zero,or_iff_right (nz i)]
    exact (r.zero i.val b).symm
  have one (i : ↥t) : IsFace v {i} := by
    have e : ({j : ↥t | j.val ≤ i.val} : Set ↥t) = {i} := by
      ext j
      exact ⟨fun le => Subtype.ext (g.eq_rank le
        ((ts j.val j.property).2.1.trans (ts i.val i.property).2.1.symm)),
        fun he => (Set.mem_singleton_iff.mp he) ▸ le_rfl⟩
    rw [← e]
    exact face i.val (ts i.val i.property).1.le
  let Y (b : L) : Face v := if e : a ≤ b then ⟨_,face b e⟩ else ⊤
  have ym (b) (hb : b ∈ F) (i : ↥t) :
      i ∈ (Y b).val ↔ i.val ≤ b := by
    have e : Y b = ⟨_,face b (af b hb)⟩ := dite_eq_left (af b hb)
    rw [e]
    rfl
  have size (b) (hb : b ∈ F) :
      (Y b).val.toFinset.card = (t.filter (fun x => x ≤ b)).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨i.property,(ym b hb i).mp (Set.mem_toFinset.mp hi)⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    intro x hx
    obtain ⟨xt,xb⟩ := mem_filter.mp hx
    exact ⟨⟨x,xt⟩,Set.mem_toFinset.mpr ((ym b hb _).mpr xb),rfl⟩
  have cost (Z) (hz : Z ∈ SixFlags.treeEdges v) :
      ((F).filter (fun b => Z ≤ Y b)).card ≤ k := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < Z.val.toFinset.card by
      rw [(mem_filter.mp hz).2]; decide)
    apply le_trans _ (pairs i.val i.property j.val j.property (fun e => ne (Subtype.ext e)))
    apply card_le_card
    intro b hb
    obtain ⟨hb,le⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,(ym b hb i).mp (le (Set.mem_toFinset.mp hi)),
      (ym b hb j).mp (le (Set.mem_toFinset.mp hj))⟩
  have plan := SixFlags.tree_sparse v (w a le_rfl) hv one hd
  rw [Fintype.card_coe] at plan
  calc
    _ ≤ ∑ b ∈ F, ((SixFlags.treeEdges v).filter (fun Z => Z ≤ Y b)).card := by
      apply sum_le_sum
      intro b hb
      rw [← size b hb]
      exact SixFlags.subtree v (w a le_rfl) hv one (Y b)
    _ = ∑ Z ∈ SixFlags.treeEdges v, ((F).filter (fun b => Z ≤ Y b)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _Z ∈ SixFlags.treeEdges v, k := sum_le_sum cost
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact (Nat.mul_le_mul_right k plan).trans_eq (by ring)


end Seven
