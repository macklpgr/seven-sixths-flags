import Six.Chambers

/-! # Strict support for the chamber ordering

Start from the old facet supports. Lower the heights at the centers of
facets, three-faces, and polygons in that order. At each step the only
new comparisons needed are made inside one face, where the active
coordinate is the positive multiple of an exposing form. -/

noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Chambers
open Cubic

variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] (r : g.Realization E)

theorem prev_le (s : Chamber g) (k : Fin 6) (hk : 2 ≤ k) : prev s k ≤ ray s k := by
  fin_cases k
  · contradiction
  · contradiction
  · exact s.2.1.property
  · exact s.2.2.1.property.2
  · exact s.2.2.2.property.2
  exact le_top

/-- Above its carrier all coordinates vanish. Test the topmost offending
coordinate by the form exposing the preceding face. -/
theorem coordinate_zero (s : Chamber g) (k : Fin 6) {i : L} (h : i ≤ prev s k) :
    coordinate r s k (point r i) = 0 := by
  by_contra n
  let D := univ.filter fun j => coordinate r s j (point r i) ≠ 0
  obtain ⟨m,hm,mx⟩ := D.exists_max_image id ⟨k,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  have km : k ≤ m := mx k (mem_filter.mpr ⟨mem_univ _,n⟩)
  have im : i ≤ prev s m := by
    by_cases e : k = m
    · exact e ▸ h
    by_cases hk : 2 ≤ k
    · exact h.trans ((prev_le s k hk).trans (previous s m k (km.lt_of_ne e)))
    have m0 : (0 : Fin 6) < m := lt_of_le_of_lt (Fin.zero_le _) (km.lt_of_ne e)
    have sm : prev s k ≤ ray s 0 := by
      fin_cases k <;> first | exact bot_le | exact le_rfl | contradiction
    exact h.trans (sm.trans (previous s m 0 m0))
  have eq := expand r s (point r i) (r.form (prev s m))
  rw [point_on r im,sum_eq_single m] at eq
  · exact mul_ne_zero (mem_filter.mp hm).2 (point_pos r (missed s m)).ne' eq
  · intro j _ jm
    by_cases z : coordinate r s j (point r i) = 0
    · exact mul_eq_zero_of_left z _
    have le : j ≤ m := mx j (mem_filter.mpr ⟨mem_univ _,z⟩)
    exact mul_eq_zero_of_right _ (point_on r (previous s m j (le.lt_of_ne jm)))
  simp

theorem coordinate_positive (s : Chamber g) (k : Fin 6) {i : L} (h : i ≤ ray s k)
    (n : ¬ i ≤ prev s k) : 0 < coordinate r s k (point r i) := by
  have eq := expand r s (point r i) (r.form (prev s k))
  rw [sum_eq_single k] at eq
  · exact pos_of_mul_pos_left (eq.symm ▸ point_pos r n) (point_pos r (missed s k)).le
  · intro j _ jk
    rcases lt_or_gt_of_ne jk with lt|lt
    · exact mul_eq_zero_of_right _ (point_on r (previous s k j lt))
    exact mul_eq_zero_of_left (coordinate_zero r s j (h.trans (previous s j k lt))) _
  simp

namespace Lower

def retained (g : Grading L 6) (i : L) :=
  g.rk i = 1 ∨ g.rk i = 3 ∨ g.rk i = 4 ∨ g.rk i = 5

/-- A uniform small perturbation preserves all previously strict inequalities. -/
theorem small {I : Type} [Fintype I] (A B : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, 0 < A i → 0 < A i + t * B i := by
  let S := univ.filter (fun i => 0 < A i ∧ B i < 0)
  suffices ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i ∈ S, t < A i / (-B i) by
    obtain ⟨t,ht,h1,h⟩ := this
    refine ⟨t,ht,h1,fun i ai => ?_⟩
    rcases lt_or_ge (B i) 0 with bi|bi
    · have e := (lt_div_iff₀ (neg_pos.mpr bi)).mp (h i (mem_filter.mpr ⟨mem_univ _,ai,bi⟩))
      linarith
    exact add_pos_of_pos_of_nonneg ai (mul_nonneg ht.le bi)
  rcases S.eq_empty_or_nonempty with emp|hn
  · exact ⟨1/2,by norm_num,by norm_num,by simp [emp]⟩
  obtain ⟨i,hi,mn⟩ := S.exists_min_image (fun j => A j / (-B j)) hn
  obtain ⟨a,b⟩ := (mem_filter.mp hi).2
  obtain ⟨t,ht,u⟩ := exists_between (lt_min zero_lt_one (div_pos a (neg_pos.mpr b)))
  exact ⟨t,ht,(lt_min_iff.mp u).1,fun j hj => (lt_min_iff.mp u).2.trans_le (mn j hj)⟩

def delta (k : Fin 6) (s : Chamber g) (i : L) :=
  coordinate r s k (point r i) - if g.rk i = k.val + 1 then 1 else 0

theorem at_face (s : Chamber g) (k : Fin 6) (hk : 2 ≤ k) (i : L) (rayI : retained g i)
    (absent : ¬ live s i) (inc : i ≤ ray s k) :
    (i ≤ prev s k ∧ delta r k s i = 0) ∨ (¬ i ≤ prev s k ∧ 0 < delta r k s i) := by
  have no : g.rk i ≠ k.val + 1 := by
    intro h
    have eq : ray s k = i := (g.eq_rank inc (by rw [(ranks s k).1,
      ite_eq_right (by omega : k ≠ 1),h])).symm
    have ne : k ≠ 5 := by
      rintro rfl
      unfold retained at rayI
      simp at h
      omega
    exact absent ⟨k,ne,eq⟩
  rw [delta,ite_eq_right no,sub_zero]
  by_cases m : i ≤ prev s k
  · exact .inl ⟨m,coordinate_zero r s k m⟩
  exact .inr ⟨m,coordinate_positive r s k inc m⟩

/-- All unused rays outside the current face are already strict. -/
def Clears (k : Fin 6) (A : Chamber g → L → ℝ) : Prop :=
  ∀ s i, retained g i → ¬ live s i →
    (i ≤ ray s k ∧ A s i = 0) ∨ (¬ i ≤ ray s k ∧ 0 < A s i)

variable [Fintype L]

theorem step {A : Chamber g → L → ℝ} {k j : Fin 6} (hk : 2 ≤ k)
    (face : ∀ s : Chamber g, prev s k = ray s j)
    (h : Clears k A) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Clears j (fun s i => A s i + t * delta r k s i) := by
  obtain ⟨t,ht,h1,keep⟩ := small (fun p : Chamber g × L => A p.1 p.2)
    (fun p => delta r k p.1 p.2)
  refine ⟨t,ht,h1,fun s i rayI absent => ?_⟩
  dsimp only
  rw [← face]
  rcases h s i rayI absent with ⟨inc,z⟩|⟨out,lt⟩
  · rw [z,zero_add]
    rcases at_face r s k hk i rayI absent inc with ⟨le,d⟩|⟨n,d⟩
    · exact .inl ⟨le,mul_eq_zero_of_right _ d⟩
    exact .inr ⟨n,mul_pos ht d⟩
  exact .inr ⟨fun l => out (l.trans (prev_le s k hk)),keep (s,i) lt⟩

def gap (a b c : ℝ) (s : Chamber g) (i : L) :=
  coordinate r s 5 (point r i) + a * delta r 4 s i + b * delta r 3 s i + c * delta r 2 s i

theorem choose :
    ∃ a b c : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < c ∧ c < 1 ∧
      Clears 2 (fun s i => gap r a b 0 s i) ∧
      ∀ s i, retained g i → ¬ live s i → 0 < gap r a b c s i := by
  have init : Clears 4 (fun s i => coordinate r s 5 (point r i)) := by
    intro s i _ _
    by_cases inc : i ≤ ray s 4
    · exact .inl ⟨inc,coordinate_zero r s 5 inc⟩
    exact .inr ⟨inc,coordinate_positive r s 5 le_top inc⟩
  obtain ⟨a,ha,ha',af⟩ := step r (j:=3) (by decide) (fun _ => rfl) init
  obtain ⟨b,hb,hb',bf⟩ := step r (j:=2) (by decide) (fun _ => rfl) af
  obtain ⟨c,hc,hc',keep⟩ := small
    (fun p : Chamber g × L => coordinate r p.1 5 (point r p.2) +
       a * delta r 4 p.1 p.2 + b * delta r 3 p.1 p.2)
    (fun p => delta r 2 p.1 p.2)
  refine ⟨a,b,c,ha,ha',hb,hb',hc,hc',?_,fun s i rayI absent => ?_⟩
  · simpa only [gap,zero_mul,add_zero] using bf
  rcases bf s i rayI absent with ⟨inc,z⟩|⟨_,lt⟩
  · have ne : ¬ i ≤ prev s 2 := by
      intro l
      have m := g.strict.monotone l
      rw [(ranks s 2).2] at m
      unfold retained at rayI
      exact absent ((live_iff s i).mpr (.inl ⟨by simp at m; omega,l⟩))
    have d := ((at_face r s 2 (by decide) i rayI absent inc).resolve_left
      (fun e => ne e.1)).2
    dsimp only at z
    rw [gap,z,zero_add]
    exact mul_pos hc d
  exact keep (s,i) lt

def height (g : Grading L 6) (a b c : ℝ) (i : L) :=
  1 - a * (if g.rk i = 5 then 1 else 0) - b * (if g.rk i = 4 then 1 else 0) -
    c * (if g.rk i = 3 then 1 else 0)

def linear (a b c : ℝ) (s : Chamber g) : Dual ℝ E :=
  r.form ⊥ - coordinate r s 5 - a • coordinate r s 4 - b • coordinate r s 3 -
    c • coordinate r s 2

omit [Fintype L] in
theorem positive {a b c : ℝ} (h : a < 1) (k : b < 1) (l : c < 1) (i : L) :
    0 < height g a b c i := by
  unfold height
  split_ifs <;> first | omega | linarith

omit [Fintype L] in
theorem normalized {i : L} (n : ¬ i ≤ ⊥) : r.form ⊥ (point r i) = 1 := by
  rw [point,map_smul,smul_eq_mul,inv_mul_cancel₀ (Sweep.pos r n).ne']

omit [Fintype L] in
theorem at_top (a b c : ℝ) (s : Chamber g) : linear r a b c s (point r ⊤) = 0 := by
  have live_top : ¬ (⊤ : L) ≤ ⊥ := fun h => by
    have e := congrArg g.rk (bot_unique h)
    rw [g.top,g.bot] at e
    contradiction
  change linear r a b c s (point r (ray s 5)) = 0
  have ht : r.form ⊥ (point r (ray s 5)) = 1 := normalized r live_top
  simp [linear,ht,coordinate_at]

omit [Fintype L] in
theorem diff (a b c : ℝ) (s : Chamber g) (i : L) (m : retained g i) :
    height g a b c i - linear r a b c s (point r i) = gap r a b c s i := by
  have ne : ¬ i ≤ ⊥ := fun l => by
    have e := congrArg g.rk (bot_unique l)
    rw [g.bot] at e
    unfold retained at m
    omega
  simp only [height,linear,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    normalized r ne,gap,delta,show (4 : Fin 6).val + 1 = 5 from rfl,
    show (3 : Fin 6).val + 1 = 4 from rfl,show (2 : Fin 6).val + 1 = 3 from rfl]
  ring

omit [Fintype L] in
theorem active (a b c : ℝ) (s : Chamber g) (i : L) (liveI : live s i) :
    gap r a b c s i = 0 := by
  obtain ⟨j,hj,rfl⟩ := liveI
  fin_cases j <;> first | contradiction | simp [gap,delta,coordinate_at,(ranks s _).1]

end Lower

variable [Fintype L]

/-- With the polygon centers still at height one, each support touches
all the vertices in that polygon and the two chosen higher centers. -/
def Coarse (h : L → ℝ) (f : Chamber g → Dual ℝ E) : Prop :=
  ∀ s : Chamber g, f s (point r ⊤) = 0 ∧ ∀ i : L,
    (g.rk i = 1 ∨ g.rk i = 3 ∨ g.rk i = 4 ∨ g.rk i = 5) →
    f s (point r i) ≤ h i ∧ (f s (point r i) = h i ↔ live s i ∨ i ≤ s.1.val)

theorem supports :
    ∃ a b c : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < c ∧ c < 1 ∧
      Coarse r (Lower.height g a b 0) (Lower.linear r a b 0) ∧
      Strict r (Lower.height g a b c) (Lower.linear r a b c) := by
  obtain ⟨a,b,c,ha,ha',hb,hb',hc,hc',coarse,fine⟩ := Lower.choose r
  refine ⟨a,b,c,ha,ha',hb,hb',hc,hc',?_,?_⟩
  · intro s
    refine ⟨Lower.at_top _ _ _ _ _,fun i m => ?_⟩
    have d := Lower.diff r a b 0 s i m
    by_cases act : live s i
    · have e := (sub_eq_zero.mp (d.trans (Lower.active r a b 0 s i act))).symm
      exact ⟨e.le,iff_of_true e (.inl act)⟩
    rcases coarse s i m act with ⟨inc,z⟩|⟨out,pos⟩
    · have e := (sub_eq_zero.mp (d.trans z)).symm
      exact ⟨e.le,iff_of_true e (.inr inc)⟩
    dsimp only at pos
    have lt := sub_pos.mp (d.symm ▸ pos)
    exact ⟨lt.le,iff_of_false lt.ne (fun e => e.elim act out)⟩
  intro s
  refine ⟨Lower.at_top _ _ _ _ _,fun i m => ?_⟩
  have d := Lower.diff r a b c s i m
  by_cases act : live s i
  · have e := (sub_eq_zero.mp (d.trans (Lower.active r a b c s i act))).symm
    exact ⟨e.le,iff_of_true e act⟩
  have lt := sub_pos.mp (d.symm ▸ fine s i m act)
  exact ⟨lt.le,iff_of_false lt.ne act⟩

theorem strict_exists : ∃ h f, Strict r h f := by
  obtain ⟨a,b,c,_,_,_,_,_,_,_,strict⟩ := supports r
  exact ⟨_,_,strict⟩

theorem coarse_exists :
    ∃ h f, Coarse r h f ∧ (∀ i, 0 < h i) ∧ ∀ i, g.rk i = 1 ∨ g.rk i = 3 → h i = 1 := by
  obtain ⟨a,b,c,_,ha,_,hb,_,_,coarse,_⟩ := supports r
  refine ⟨_,_,coarse,Lower.positive ha hb zero_lt_one,fun i hi => ?_⟩
  rcases hi with hi|hi <;> simp [Lower.height,hi]

end SixFlags.Chambers
