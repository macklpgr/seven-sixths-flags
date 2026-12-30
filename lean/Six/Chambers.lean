import Six.Polygon
import Mathlib.Tactic.FinCases

/-!
# Chambers of a five-polytope

Maximal cones retain both ends of the bottom edge and use interior
points of the incident polygon, three-face and facet. A sixth vector
through the interior of the whole hull allows all calculations in the
original homogeneous space.
-/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Chambers
open Cubic Sweep
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E]

abbrev Chamber (g : Grading L 6) :=
  Σ p : Fan.P g, Σ _e : {e : Fan.O g // e.val ≤ p.val},
    Σ R : {R : L // g.rk R = 4 ∧ p.val ≤ R}, {F : L // g.rk F = 5 ∧ R.val ≤ F}

def ray (s : Chamber g) : Fin 6 → L
  | 0 => (Fan.left g s.2.1.val).val
  | 1 => (Fan.right g s.2.1.val).val
  | 2 => s.1.val
  | 3 => s.2.2.1.val
  | 4 => s.2.2.2.val
  | 5 => ⊤

/-- Each face contains the previous vectors but not the next. -/
def prev (s : Chamber g) : Fin 6 → L
  | 0 => ⊥
  | 1 => ray s 0
  | 2 => s.2.1.val.val
  | 3 => s.1.val
  | 4 => s.2.2.1.val
  | 5 => s.2.2.2.val

theorem ranks (s : Chamber g) (i : Fin 6) :
    g.rk (ray s i) = (if i = 1 then 1 else i.val + 1) ∧ g.rk (prev s i) = i.val := by
  fin_cases i
  · exact ⟨(Fan.left g _).property,g.bot⟩
  · exact ⟨(Fan.right g _).property,(Fan.left g _).property⟩
  · exact ⟨s.1.property,s.2.1.val.property⟩
  · exact ⟨s.2.2.1.property.1,s.1.property⟩
  · exact ⟨s.2.2.2.property.1,s.2.2.1.property.1⟩
  · exact ⟨g.top,s.2.2.2.property.1⟩

theorem missed (s : Chamber g) (i : Fin 6) : ¬ ray s i ≤ prev s i := by
  intro l
  have ranks' := ranks s i
  have m := g.strict.monotone l
  have e : i = 1 := by split at ranks' <;> omega
  subst i
  exact Fan.ends_ne g _ (Subtype.ext (g.eq_rank l ((Fan.right g _).property.trans (Fan.left g _).property.symm)).symm)

theorem previous (s : Chamber g) (i j : Fin 6) (lt : j < i) : ray s j ≤ prev s i := by
  have l : ray s 0 ≤ s.2.1.val.val := (Fan.ends g _ _).mpr (.inl rfl)
  have r : ray s 1 ≤ s.2.1.val.val := (Fan.ends g _ _).mpr (.inr rfl)
  have ep : s.2.1.val.val ≤ ray s 2 := s.2.1.property
  have pr : ray s 2 ≤ ray s 3 := s.2.2.1.property.2
  have rf : ray s 3 ≤ ray s 4 := s.2.2.2.property.2
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((by decide : ¬ _ < _) lt)
    | exact le_rfl
    | exact l
    | exact r
    | exact l.trans ep
    | exact r.trans ep
    | exact (l.trans ep).trans pr
    | exact (r.trans ep).trans pr
    | exact pr
    | exact ((l.trans ep).trans pr).trans rf
    | exact ((r.trans ep).trans pr).trans rf
    | exact pr.trans rf
    | exact rf

variable (r : g.Realization E)

theorem point_pos {a b : L} (h : ¬ a ≤ b) : 0 < r.form b (point r a) := by
  have hb : ¬ a ≤ ⊥ := fun l => h (l.trans bot_le)
  rw [point, map_smul, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (pos r hb)) (pos r h)

theorem point_on {a b : L} (h : a ≤ b) : r.form b (point r a) = 0 := by
  rw [point, map_smul, (r.zero _ _).mpr h, smul_zero]

theorem independent (s : Chamber g) : LinearIndependent ℝ (fun i => point r (ray s i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  by_contra hi
  let S := univ.filter fun j => c j ≠ 0
  obtain ⟨j,hj,last⟩ := S.exists_max_image id ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have e := congrArg (r.form (prev s j)) h
  rw [map_sum,map_zero] at e
  simp only [map_smul,smul_eq_mul] at e
  rw [sum_eq_single j _ (fun n => False.elim (n (mem_univ _)))] at e
  · exact mul_ne_zero (mem_filter.mp hj).2 (point_pos r (missed s j)).ne' e
  intro k _ ne
  by_cases z : c k = 0
  · rw [z,zero_mul]
  have le : k ≤ j := last k (mem_filter.mpr ⟨mem_univ _,z⟩)
  rw [point_on r (previous s j k (le.lt_of_ne ne)),mul_zero]

def basis (s : Chamber g) : Basis (Fin 6) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (independent r s) (by rw [Fintype.card_fin,r.dim])

theorem basis_at (s : Chamber g) (i : Fin 6) : basis r s i = point r (ray s i) := by
  rw [basis,coe_basisOfLinearIndependentOfCardEqFinrank]

theorem ray_injective (s : Chamber g) : Function.Injective (ray s) := by
  intro i j e
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (missed s j (e ▸ previous s j i lt))
  · exact eq
  exact False.elim (missed s i (e.symm ▸ previous s i j lt))

def coordinate (s : Chamber g) (i : Fin 6) := (basis r s).coord i

theorem coordinate_at (s : Chamber g) (i j : Fin 6) :
    coordinate r s i (point r (ray s j)) = if j = i then 1 else 0 := by
  rw [← basis_at, coordinate, Basis.coord_apply, Basis.repr_self_apply]

theorem expand (s : Chamber g) (z : E) (f : Dual ℝ E) :
    ∑ i, coordinate r s i z * f (point r (ray s i)) = f z := by
  have eq := congrArg f ((basis r s).sum_repr z)
  rw [map_sum] at eq
  simpa only [coordinate,Basis.coord_apply,map_smul,smul_eq_mul,basis_at] using eq

/-- Avoid an arbitrary finite set of proper linear hyperplanes. -/
theorem avoid (D : Finset (Dual ℝ E)) :
    ∃ z : E, ∀ f ∈ D, f ≠ 0 → f z ≠ 0 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert f D _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases f0 : f = 0
    · exact ⟨x,by simpa [f0] using hx⟩
    obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
      by_contra! no
      exact f0 (LinearMap.ext no)
    obtain ⟨t,ht⟩ := ((insert f D).image fun p => -(p x) / p y).exists_notMem
    refine ⟨x + t • y,fun p hp hn e => ?_⟩
    rw [map_add,map_smul,smul_eq_mul] at e
    by_cases py : p y = 0
    · rw [py,mul_zero,add_zero] at e
      rcases mem_insert.mp hp with rfl|mem
      · exact hy py
      exact hx p mem hn e
    exact ht (mem_image.mpr ⟨p,hp,(div_eq_iff py).mpr (by linarith)⟩)

def Generic (z : E) := ∀ (s : Chamber g) (i : Fin 6), coordinate r s i z ≠ 0

variable [Fintype L]

theorem generic_avoiding (D : Finset (Dual ℝ E)) :
    ∃ z, Generic r z ∧ ∀ f ∈ D, f ≠ 0 → f z ≠ 0 := by
  let coords := univ.image fun p : Chamber g × Fin 6 => coordinate r p.1 p.2
  obtain ⟨z,hz⟩ := avoid (coords ∪ D)
  refine ⟨z,fun s i => hz _ (mem_union_left _ (mem_image.mpr ⟨(s,i),mem_univ _,rfl⟩)) ?_,
    fun f hf => hz f (mem_union_right _ hf)⟩
  intro eq
  have one := coordinate_at r s i i
  rw [eq,LinearMap.zero_apply,ite_eq_left rfl] at one
  exact zero_ne_one one

def live (s : Chamber g) (y : L) := ∃ i : Fin 6, i ≠ 5 ∧ ray s i = y

/-- A coordinate column on each actual chamber, discarding only the
interior direction used to homogenize the ambient space. -/
def x (z : E) (y : L) (s : Chamber g) :=
  ∑ i ∈ univ.filter (fun i => ray s i = y), if i = 5 then 0 else coordinate r s i z

omit [Fintype L] in
theorem x_at (z : E) (s : Chamber g) (i : Fin 6) :
    x r z (ray s i) s = if i = 5 then 0 else coordinate r s i z := by
  simp only [x,(ray_injective s).eq_iff, sum_filter]
  simp

omit [Fintype L] in
theorem x_ne {z : E} (gen : Generic r z) (s : Chamber g) (y : L) :
    x r z y s ≠ 0 ↔ live s y := by
  constructor
  · intro ne
    obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact ⟨i, fun e => h (ite_eq_left e), (mem_filter.mp hi).2⟩
  rintro ⟨i,hi,rfl⟩
  rw [x_at, ite_eq_right hi]
  exact gen s i

theorem size {z : E} (gen : Generic r z) (s : Chamber g) :
    (univ.filter fun i => 0 < x r z i s).card + (univ.filter fun i => x r z i s < 0).card = 5 := by
  let U := univ.filter fun i => x r z i s ≠ 0
  have cnt : U.card = 5 := by
    have im : U = (univ.erase (5 : Fin 6)).image (ray s) := by
      ext y
      simp only [U, mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true, x_ne r gen, live]
    rw [im, card_image_of_injective _ (ray_injective s), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have plus : univ.filter (fun i => 0 < x r z i s) = U.filter (fun i => 0 < x r z i s) := by
    ext i
    simp only [U,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.ne',h⟩,And.right⟩
  have minus : univ.filter (fun i => x r z i s < 0) = U.filter (fun i => ¬ 0 < x r z i s) := by
    ext i
    simp only [U,mem_filter,mem_univ,true_and,not_lt]
    exact ⟨fun h => ⟨h.ne,h.le⟩,fun h => h.2.lt_of_ne h.1⟩
  rw [plus,minus,card_filter_add_card_filter_not,cnt]

/-- Global linear forms on the quotient by the interior ray. -/
def forms : Submodule ℝ (L → ℝ) where
  carrier := {f | ∃ l : Dual ℝ E, l (point r ⊤) = 0 ∧ ∀ i, f i = l (point r i)}
  add_mem' := by
    rintro a b ⟨l,lh,la⟩ ⟨m,mh,mb⟩
    exact ⟨l + m, by simp [lh,mh], by simp [la,mb]⟩
  smul_mem' := by
    rintro c a ⟨l,lh,la⟩
    exact ⟨c • l, by simp [lh], by simp [la]⟩
  zero_mem' := ⟨0,rfl,fun _ => rfl⟩

theorem evaluation (z : E) (s : Chamber g) (l : Dual ℝ E) (top : l (point r ⊤) = 0) :
    ∑ y, l (point r y) * x r z y s = l z := by
  rw [← expand r s z l, ← sum_fiberwise (univ : Finset (Fin 6)) (ray s)]
  refine sum_congr rfl fun y _ => ?_
  rw [x, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]
  by_cases h : i = 5
  · subst i
    have eq : y = ⊤ := (mem_filter.mp hi).2.symm
    rw [eq,top,zero_mul,mul_zero]
  rw [ite_eq_right h, mul_comm]

theorem const (z : E) {f : L → ℝ} (hf : f ∈ forms r) :
    ∃ c, ∀ s, ∑ y, f y * x r z y s = c := by
  obtain ⟨l,top,hl⟩ := hf
  refine ⟨l z,fun s => ?_⟩
  simp_rw [hl]
  exact evaluation r z s l top

omit [Fintype L] in
theorem coord {z : E} (gen : Generic r z) (s : Chamber g) (i : L) (hi : x r z i s ≠ 0) :
    ∃ f ∈ forms r, f i = 1 ∧ ∀ j, x r z j s ≠ 0 → j ≠ i → f j = 0 := by
  obtain ⟨k,hk,rfl⟩ := (x_ne r gen s i).mp hi
  let l := coordinate r s k
  refine ⟨fun y => l (point r y),⟨l,?_,fun _ => rfl⟩,?_,?_⟩
  · change coordinate r s k (point r (ray s 5)) = 0
    rw [coordinate_at,ite_eq_right (Ne.symm hk)]
  · exact (coordinate_at r s k k).trans (ite_eq_left rfl)
  intro y hy ne
  obtain ⟨j,_,rfl⟩ := (x_ne r gen s y).mp hy
  exact (coordinate_at r s k j).trans (ite_eq_right fun e => ne (congrArg (ray s) e))

section Combinatorics
omit [Fintype L]

theorem live_iff (s : Chamber g) (y : L) :
    live s y ↔ (g.rk y = 1 ∧ y ≤ s.2.1.val.val) ∨
      y = s.1.val ∨ y = s.2.2.1.val ∨ y = s.2.2.2.val := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    fin_cases i
    · exact .inl ⟨(Fan.left g _).property,(Fan.ends g _ _).mpr (.inl rfl)⟩
    · exact .inl ⟨(Fan.right g _).property,(Fan.ends g _ _).mpr (.inr rfl)⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact False.elim (hi rfl)
  rintro (⟨hr,he⟩|rfl|rfl|rfl)
  · rcases (Fan.ends g s.2.1.val ⟨y,hr⟩).mp he with e|e
    · exact ⟨0,by decide,congrArg Subtype.val e.symm⟩
    · exact ⟨1,by decide,congrArg Subtype.val e.symm⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩

theorem live_subset {s t : Chamber g} (sub : ∀ i, live s i → live t i) : s = t := by
  have rank {y : L} (hy : live t y) :
      (g.rk y = 1 → y ≤ t.2.1.val.val) ∧ (g.rk y = 3 → y = t.1.val) ∧
      (g.rk y = 4 → y = t.2.2.1.val) ∧ (g.rk y = 5 → y = t.2.2.2.val) := by
    rcases (live_iff _ _).mp hy with ⟨hr,h⟩|rfl|rfl|rfl
    · simp [hr,h]
    · simp [t.1.property]
    · simp [t.2.2.1.property.1]
    · simp [t.2.2.2.property.1]
  have all (i : Fin 6) (hi : i ≠ 5) := rank (sub _ ⟨i,hi,rfl⟩)
  have pe : s.1.val = t.1.val := (all 2 (by decide)).2.1 s.1.property
  have re : s.2.2.1.val = t.2.2.1.val := (all 3 (by decide)).2.2.1 s.2.2.1.property.1
  have fe : s.2.2.2.val = t.2.2.2.val := (all 4 (by decide)).2.2.2 s.2.2.2.property.1
  have join : ray s 0 ⊔ ray s 1 = s.2.1.val.val :=
    g.join_other (previous s 2 0 (by decide)) (previous s 2 1 (by decide))
      (by rw [s.2.1.val.property,(ranks s 0).1]; decide)
      (by rw [(ranks s 0).1,(ranks s 1).1]; decide)
      (fun e => Fan.ends_ne g s.2.1.val (Subtype.ext e.symm))
  have ee : s.2.1.val = t.2.1.val := by
    apply Subtype.ext
    apply g.eq_rank _ (s.2.1.val.property.trans t.2.1.val.property.symm)
    rw [← join]
    exact sup_le ((all 0 (by decide)).1 (Fan.left g _).property)
      ((all 1 (by decide)).1 (Fan.right g _).property)
  rcases s with ⟨p,⟨e,ep⟩,⟨R,rp⟩,⟨F,fp⟩⟩
  rcases t with ⟨q,⟨b,bq⟩,⟨U,uq⟩,⟨G,gu⟩⟩
  change e = b at ee
  change R = U at re
  change F = G at fe
  have eq : p = q := Subtype.ext pe
  subst q b U G
  rfl

private theorem swap {a b c : L} {d : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (ra : g.rk a = d) (rb : g.rk b = d + 1) (rc : g.rk c = d + 2) :
    ∃ y, g.rk y = d + 1 ∧ a ≤ y ∧ y ≤ c ∧ y ≠ b := by
  obtain ⟨y,⟨ay,yc,ne⟩,_⟩ := g.other (ab.lt_of_ne (fun e => by rw [e] at ra; omega))
    (bc.lt_of_ne (fun e => by rw [e] at rb; omega)) (by omega)
  have h := g.strict ay
  have k := g.strict yc
  exact ⟨y,by omega,ay.le,yc.le,ne⟩

/-- A wall exchange replaces either one endpoint of the edge, or one
face in the upper part of the chain. -/
theorem neighbor (s : Chamber g) (i : L) (hi : live s i) :
    ∃ t : Chamber g, ¬ live t i ∧ ∀ j, j ≠ i → live s j → live t j := by
  suffices ∃ t : Chamber g, t ≠ s ∧ ∀ j, j ≠ i → live s j → live t j by
    obtain ⟨t,ne,rest⟩ := this
    refine ⟨t,fun h => ne (live_subset ?_).symm,rest⟩
    intro j jh
    by_cases eq : j = i
    · exact eq.symm ▸ h
    exact rest j eq jh
  rcases (live_iff _ _).mp hi with ⟨ri,ie⟩|rfl|rfl|rfl
  · have other : ∃ v : Fan.V g, v.val ≤ s.2.1.val.val ∧
        ∀ j : L, j ≠ i → g.rk j = 1 → j ≤ s.2.1.val.val → j = v.val := by
      rcases (Fan.ends g _ ⟨i,ri⟩).mp ie with l|r
      · refine ⟨Fan.right g s.2.1.val,(Fan.ends g _ _).mpr (.inr rfl),fun j ne rj je => ?_⟩
        rcases (Fan.ends g _ ⟨j,rj⟩).mp je with eq|eq
        · exact False.elim (ne (congrArg Subtype.val (eq.trans l.symm)))
        exact congrArg Subtype.val eq
      refine ⟨Fan.left g s.2.1.val,(Fan.ends g _ _).mpr (.inl rfl),fun j ne rj je => ?_⟩
      rcases (Fan.ends g _ ⟨j,rj⟩).mp je with eq|eq
      · exact congrArg Subtype.val eq
      exact False.elim (ne (congrArg Subtype.val (eq.trans r.symm)))
    obtain ⟨v,ve,keep⟩ := other
    obtain ⟨e,re,ve',ep,ne⟩ := swap ve s.2.1.property v.property s.2.1.val.property s.1.property
    refine ⟨⟨s.1, ⟨⟨e,re⟩,ep⟩, s.2.2⟩, fun eq => ne (congrArg
      (fun t : Chamber g => t.2.1.val.val) eq), fun j ji hj => ?_⟩
    apply (live_iff _ _).mpr
    rcases (live_iff _ _).mp hj with ⟨rj,je⟩|upper
    · exact .inl ⟨rj,(keep j ji rj je).symm ▸ ve'⟩
    exact .inr upper
  · obtain ⟨p,rp,ep,pr,ne⟩ := swap s.2.1.property s.2.2.1.property.2
      s.2.1.val.property s.1.property s.2.2.1.property.1
    refine ⟨⟨⟨p,rp⟩,⟨s.2.1.val,ep⟩,⟨s.2.2.1.val,s.2.2.1.property.1,pr⟩,s.2.2.2⟩,
      fun eq => ne (congrArg (fun t : Chamber g => t.1.val) eq),fun j ji hj => ?_⟩
    apply (live_iff _ _).mpr
    rcases (live_iff _ _).mp hj with h|h|h
    · exact .inl h
    · exact False.elim (ji h)
    exact .inr (.inr h)
  · obtain ⟨u,ru,pu,uf,ne⟩ := swap s.2.2.1.property.2 s.2.2.2.property.2
      s.1.property s.2.2.1.property.1 s.2.2.2.property.1
    refine ⟨⟨s.1,s.2.1,⟨u,ru,pu⟩,⟨s.2.2.2.val,s.2.2.2.property.1,uf⟩⟩,
      fun eq => ne (congrArg (fun t : Chamber g => t.2.2.1.val) eq),fun j ji hj => ?_⟩
    apply (live_iff _ _).mpr
    rcases (live_iff _ _).mp hj with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact False.elim (ji h)
    exact .inr (.inr (.inr h))
  obtain ⟨f,rf,uf,_,ne⟩ := swap s.2.2.2.property.2 le_top
    s.2.2.1.property.1 s.2.2.2.property.1 g.top
  refine ⟨⟨s.1,s.2.1,s.2.2.1,⟨f,rf,uf⟩⟩,
    fun eq => ne (congrArg (fun t : Chamber g => t.2.2.2.val) eq),fun j ji hj => ?_⟩
  apply (live_iff _ _).mpr
  rcases (live_iff _ _).mp hj with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  exact False.elim (ji h)
end Combinatorics

/-- Supporting forms for the proper rays of the chamber subdivision.
The supporting form of a chamber touches exactly its own rays. -/
def Strict (h : L → ℝ) (f : Chamber g → Dual ℝ E) : Prop :=
  ∀ s : Chamber g, f s (point r ⊤) = 0 ∧ ∀ i : L,
    (g.rk i = 1 ∨ g.rk i = 3 ∨ g.rk i = 4 ∨ g.rk i = 5) →
    f s (point r i) ≤ h i ∧ (f s (point r i) = h i ↔ live s i)

variable {h : L → ℝ} {q : Chamber g → Dual ℝ E}

def o (q : Chamber g → Dual ℝ E) (z : E) (s : Chamber g) := q s z

section Comparison
omit [Fintype L]

theorem used_rank {s : Chamber g} {i : L} (hi : live s i) :
    g.rk i = 1 ∨ g.rk i = 3 ∨ g.rk i = 4 ∨ g.rk i = 5 := by
  rcases (live_iff _ _).mp hi with ⟨e,_⟩|rfl|rfl|rfl
  · exact .inl e
  · exact .inr (.inl s.1.property)
  · exact .inr (.inr (.inl s.2.2.1.property.1))
  exact .inr (.inr (.inr s.2.2.2.property.1))

theorem Strict.top (support : Strict r h q) (s : Chamber g) : q s (point r ⊤) = 0 :=
  (support s).1

theorem Strict.eq (support : Strict r h q) (s t : Chamber g) (i : L)
    (hs : live s i) (ht : live t i) : q s (point r i) = q t (point r i) :=
  (((support s).2 i (used_rank hs)).2.mpr hs).trans
    (((support t).2 i (used_rank ht)).2.mpr ht).symm

theorem Strict.lt (support : Strict r h q) (s t : Chamber g) (i : L)
    (hs : live s i) (ht : ¬ live t i) : q t (point r i) < q s (point r i) := by
  rw [((support s).2 _ (used_rank hs)).2.mpr hs]
  have cmp := (support t).2 i (used_rank hs)
  exact cmp.1.lt_of_ne (mt cmp.2.mp ht)

end Comparison

omit [Fintype L] in
theorem Strict.injective (support : Strict r h q) : Function.Injective q := by
  intro s t e
  apply live_subset
  intro i hi
  by_contra no
  exact (support.lt r s t i hi no).ne (congrArg (fun l : Dual ℝ E => l (point r i)) e.symm)

theorem Strict.generic (support : Strict r h q) (D : Finset (Dual ℝ E)) :
    ∃ z, Generic r z ∧ Function.Injective (o q z) ∧ ∀ f ∈ D, f ≠ 0 → f z ≠ 0 := by
  let diffs := univ.image fun p : Chamber g × Chamber g => q p.1 - q p.2
  obtain ⟨z,gen,hz⟩ := generic_avoiding r (diffs ∪ D)
  refine ⟨z,gen,fun s t eq => ?_,fun f hf => hz f (mem_union_right _ hf)⟩
  apply support.injective r
  apply sub_eq_zero.mp
  by_contra ne
  exact hz _ (mem_union_left _ (mem_image.mpr ⟨(s,t),mem_univ _,rfl⟩)) ne (sub_eq_zero.mpr eq)

theorem Strict.sep (support : Strict r h q) {z : E} (gen : Generic r z)
    (s t : Chamber g) (lt : q s z < q t z) :
    (∃ i, 0 < x r z i t ∧ x r z i s = 0) ∧ (∃ i, x r z i s < 0 ∧ x r z i t = 0) := by
  constructor
  · by_contra! no
    apply lt.not_ge
    rw [← evaluation r z t _ (support.top r t), ← evaluation r z t _ (support.top r s)]
    refine sum_le_sum fun i _ => ?_
    by_cases zero : x r z i t = 0
    · rw [zero,mul_zero,mul_zero]
    have it := (x_ne r gen _ _).mp zero
    by_cases is : live s i
    · rw [support.eq r t s i it is]
    have nonpos : x r z i t ≤ 0 :=
      le_of_not_gt (fun pos => is ((x_ne r gen _ _).mp (no i pos)))
    exact mul_le_mul_of_nonpos_right (support.lt r t s i it is).le nonpos
  by_contra! no
  apply lt.not_ge
  rw [← evaluation r z s _ (support.top r t), ← evaluation r z s _ (support.top r s)]
  refine sum_le_sum fun i _ => ?_
  by_cases zero : x r z i s = 0
  · rw [zero,mul_zero,mul_zero]
  have is := (x_ne r gen _ _).mp zero
  by_cases it : live t i
  · rw [support.eq r s t i is it]
  have nonneg : 0 ≤ x r z i s :=
    le_of_not_gt (fun neg => it ((x_ne r gen _ _).mp (no i neg)))
  exact mul_le_mul_of_nonneg_right (support.lt r s t i is it).le nonneg

/-- The difference of two adjacent supporting forms has only one
nonzero coordinate in the basis of either chamber. -/
theorem Strict.jump (support : Strict r h q) {z : E} (gen : Generic r z)
    (s t : Chamber g) (i : L) (rest : ∀ j, j ≠ i → live s j → live t j) :
    q s z - q t z = (q s (point r i) - q t (point r i)) * x r z i s := by
  rw [← evaluation r z s _ (support.top r s), ← evaluation r z s _ (support.top r t),
    ← sum_sub_distrib, sum_eq_single i _ (fun no => False.elim (no (mem_univ _))),sub_mul]
  intro j _ ne
  by_cases zero : x r z j s = 0
  · rw [zero,mul_zero,mul_zero,sub_self]
  have js := (x_ne r gen _ _).mp zero
  rw [support.eq r s t j js (rest j ne js), sub_self]

theorem Strict.earlier (support : Strict r h q) {z : E} (gen : Generic r z)
    (s : Chamber g) (i : L) (hi : 0 < x r z i s) :
    ∃ t, o q z t < o q z s ∧ ∀ j, j ≠ i → x r z j s ≠ 0 → x r z j t ≠ 0 := by
  have is := (x_ne r gen _ _).mp hi.ne'
  obtain ⟨t,miss,rest⟩ := neighbor s i is
  refine ⟨t,?_,fun j ne hj => (x_ne r gen _ _).mpr (rest j ne ((x_ne r gen _ _).mp hj))⟩
  apply sub_pos.mp
  rw [o, o, support.jump r gen s t i rest]
  exact mul_pos (sub_pos.mpr (support.lt r s t i is miss)) hi

theorem Strict.opposite (support : Strict r h q) {z : E} (gen : Generic r z)
    (s t : Chamber g) (i j : L) (is : live s i) (jt : live t j)
    (it : ¬ live t i) (js : ¬ live s j)
    (st : ∀ k, k ≠ i → live s k → live t k)
    (ts : ∀ k, k ≠ j → live t k → live s k) :
    x r z i s * x r z j t < 0 := by
  have a := sub_pos.mpr (support.lt r s t i is it)
  have b := sub_pos.mpr (support.lt r t s j jt js)
  have eq := support.jump r gen s t i st
  have ne : q s z - q t z ≠ 0 := eq.symm ▸ mul_ne_zero a.ne' ((x_ne r gen s i).mpr is)
  apply neg_of_mul_neg_right _ (mul_pos a b).le
  rw [mul_mul_mul_comm, ← eq, ← support.jump r gen t s j ts, ← neg_sub (q s z)]
  rw [mul_neg, neg_lt_zero]
  exact mul_self_pos.mpr ne

end SixFlags.Chambers
