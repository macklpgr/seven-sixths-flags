import Six.Polygon

/-! Finite localization in dimensions two and three of a five-dimensional fan.
Only one generic evaluation per maximal cone is needed.  A stress on triples
is represented by a quadratic column, by removing cones in reverse order.
The argument also treats repeated indices. -/

noncomputable section
open Finset Module
open scoped Classical
namespace SixFlags.Trace

variable {I M : Type} [Fintype I] [Fintype M]

/-- Products of two columns, and their linear combinations. -/
def quads (x : I → M → ℝ) := Submodule.span ℝ {y | ∃ i j, y = x i * x j}

omit [Fintype I] [Fintype M] in
theorem quad_mem (x : I → M → ℝ) (i j : I) : x i * x j ∈ quads x :=
  Submodule.subset_span ⟨i,j,rfl⟩

def eval (x : I → M → ℝ) (f : I → ℝ) (s : M) := ∑ i, f i * x i s

/-- The marked rays of a cone are its positive coordinates.  They exclude
all earlier cones. The complementary rays exclude all later ones. -/
structure Shell (I M : Type) [Fintype I] [Fintype M] where
  x : I → M → ℝ
  w : M → ℝ
  nz : ∀ s, w s ≠ 0
  o : M → ℝ
  inj : Function.Injective o
  size : ∀ s, (univ.filter fun i => 0 < x i s).card +
    (univ.filter fun i => x i s < 0).card = 5
  sep : ∀ s t, o s < o t →
    (∃ i, 0 < x i t ∧ x i s = 0) ∧ (∃ i, x i s < 0 ∧ x i t = 0)
  earlier : ∀ s i, 0 < x i s → ∃ t, o t < o s ∧ ∀ j, j ≠ i → x j s ≠ 0 → x j t ≠ 0
  forms : Submodule ℝ (I → ℝ)
  const : ∀ f ∈ forms, ∃ c, ∀ s, eval x f s = c
  coord : ∀ s i, x i s ≠ 0 → ∃ f ∈ forms, f i = 1 ∧
    ∀ j, x j s ≠ 0 → j ≠ i → f j = 0
  four : ∀ a b c d, ∑ s, w s * (x a s * x b s) * x c s * x d s = 0

abbrev Cube (I : Type) := I → I → I → ℝ

namespace Shell
variable (A : Shell I M)

def pos (s : M) := univ.filter fun i => 0 < A.x i s
def neg (s : M) := univ.filter fun i => A.x i s < 0

def onCone (s : M) (i j k : I) := A.x i s ≠ 0 ∧ A.x j s ≠ 0 ∧ A.x k s ≠ 0

def supported (S : Finset M) (W : Cube I) :=
  ∀ i j k, W i j k ≠ 0 → ∃ s ∈ S, A.onCone s i j k

structure Balanced (W : Cube I) : Prop where
  swap : ∀ i j k, W i j k = W j i k
  turn : ∀ i j k, W i j k = W i k j
  zero : ∀ f ∈ A.forms, ∀ j k, ∑ i, f i * W i j k = 0

def pairing (y : M → ℝ) : Cube I :=
  fun i j k => ∑ s, A.w s * y s * A.x i s * A.x j s * A.x k s

theorem pair_zero : A.pairing 0 = 0 := by
  funext i j k
  simp [pairing]

theorem pair_add (x y : M → ℝ) :
    A.pairing (x+y) = A.pairing x + A.pairing y := by
  funext i j k
  simp only [pairing, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem pair_smul (c : ℝ) (y : M → ℝ) : A.pairing (c • y) = c • A.pairing y := by
  funext i j k
  simp only [pairing, Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem pair_forms (y : M → ℝ) (f : I → ℝ) (j k : I) :
    ∑ i, f i * A.pairing y i j k =
      ∑ s, eval A.x f s * (A.w s * y s * A.x j s * A.x k s) := by
  simp only [pairing,eval,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring

theorem low {y : M → ℝ} (hy : y ∈ quads A.x) (j k : I) :
    ∑ s, A.w s * y s * A.x j s * A.x k s = 0 := by
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,l,rfl⟩ := ha
    exact A.four i l j k
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib,hx,hy,add_zero]
  | smul a x _ hx =>
    rw [← mul_zero a,← hx,mul_sum]
    exact sum_congr rfl fun s _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem pair_balanced {y : M → ℝ} (hy : y ∈ quads A.x) : A.Balanced (A.pairing y) where
  swap i j k := sum_congr rfl fun s _ => by ring
  turn i j k := sum_congr rfl fun s _ => by ring
  zero f hf j k := by
    obtain ⟨c,hc⟩ := A.const f hf
    rw [A.pair_forms]
    simp only [hc,← mul_sum,A.low hy,mul_zero]

theorem subtract {W : Cube I} (b : A.Balanced W) {y : M → ℝ}
    (hy : y ∈ quads A.x) : A.Balanced (W - A.pairing y) := by
  have p := A.pair_balanced hy
  exact ⟨fun i j k => congrArg₂ (· - ·) (b.swap i j k) (p.swap i j k),
    fun i j k => congrArg₂ (· - ·) (b.turn i j k) (p.turn i j k),
    fun f hf j k => by simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,b.zero f hf,p.zero f hf,
      sub_self]⟩

/-- On the last cone, the two retained factors of a repeated-index
monomial determine a row of the balance equations. If they already mark
this cone, no earlier cone can contribute. -/
theorem vanish {S : Finset M} {s : M} (last : ∀ t ∈ S, A.o t ≤ A.o s)
    {W : Cube I} (b : A.Balanced W) (h : A.supported S W) {i j k : I}
    (mark : A.pos s ⊆ {j,k}) : W i j k = 0 := by
  have only (a : I) (ha : W a j k ≠ 0) : A.x a s ≠ 0 := by
    obtain ⟨t,ht,u,v,z⟩ := h _ _ _ ha
    rcases (last t ht).eq_or_lt with e | l
    · rwa [← A.inj e]
    obtain ⟨c,hc,cz⟩ := (A.sep t s l).1
    rcases (show c = j ∨ c = k by simpa using mark (mem_filter.mpr ⟨mem_univ _,hc⟩)) with
      rfl|rfl
    · exact (v cz).elim
    exact (z cz).elim
  by_contra hn
  obtain ⟨f,hf,fi,fz⟩ := A.coord s i (only i hn)
  have e := b.zero f hf j k
  rw [sum_eq_single i,fi,one_mul] at e
  · exact hn e
  · intro a _ ne
    by_cases z : W a j k = 0
    · rw [z,mul_zero]
    rw [fz _ (only a z) ne,zero_mul]
  · simp

theorem essential {S : Finset M} {s : M} (last : ∀ t ∈ S, A.o t ≤ A.o s)
    {W : Cube I} (b : A.Balanced W) (h : A.supported S W) {i j k : I}
    (nz : W i j k ≠ 0) (m : A.pos s ⊆ {i,j,k}) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A.pos s = {i,j,k} := by
  have c : i ∈ A.pos s ∧ i ≠ j ∧ i ≠ k := by
    by_contra hn
    apply nz (A.vanish last b h ?_)
    intro d hd
    have e := m hd
    simp only [mem_insert,mem_singleton] at e ⊢
    rcases e with rfl|e
    · by_contra n
      exact hn ⟨hd,fun h => n (.inl h),fun h => n (.inr h)⟩
    exact e
  have d : j ∈ A.pos s ∧ j ≠ k := by
    by_contra hn
    apply nz
    rw [b.swap]
    apply A.vanish last b h
    intro a ha
    have e := m ha
    simp only [mem_insert,mem_singleton] at e ⊢
    rcases e with e|rfl|e
    · exact .inl e
    · exact .inr (by by_contra n; exact hn ⟨ha,n⟩)
    exact .inr e
  have e : k ∈ A.pos s := by
    by_contra hn
    apply nz
    rw [b.turn,b.swap]
    apply A.vanish last b h
    intro a ha
    have e := m ha
    simp only [mem_insert,mem_singleton] at e ⊢
    rcases e with e|e|rfl
    · exact .inl e
    · exact .inr e
    exact (hn ha).elim
  exact ⟨c.2.1,c.2.2,d.2,Subset.antisymm m (by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact c.1
    · exact d.1
    exact e)⟩

theorem perm {W : Cube I} (b : A.Balanced W) (i j k a c d : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (eq : ({i,j,k} : Finset I) = {a,c,d}) : W i j k = W a c d := by
  have h (x : I) (m : x ∈ ({i,j,k} : Finset I)) : x = a ∨ x = c ∨ x = d := by
    rw [eq] at m
    simpa only [mem_insert,mem_singleton] using m
  have p := h i (by simp)
  have q := h j (by simp)
  have r := h k (by simp)
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;>
      rcases r with rfl|rfl|rfl <;> first
    | contradiction
    | rfl
    | exact b.swap _ _ _
    | exact b.turn _ _ _
    | exact (b.swap _ _ _).trans (b.turn _ _ _)
    | exact (b.turn _ _ _).trans (b.swap _ _ _)
    | exact (b.swap _ _ _).trans ((b.turn _ _ _).trans (b.swap _ _ _))

variable {S : Finset M} {s : M} (init : ∀ s ∈ S, ∀ t, A.o t < A.o s → t ∈ S)
    (hs : s ∈ S) (last : ∀ t ∈ S, A.o t ≤ A.o s)

include init hs last in
theorem uncovered {W : Cube I} (b : A.Balanced W) (h : A.supported S W)
    {i j k : I} (nz : W i j k ≠ 0) (miss : ¬ ∃ t ∈ S.erase s, A.onCone t i j k) :
    A.onCone s i j k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A.pos s = {i,j,k} := by
  obtain ⟨t,ht,ont⟩ := h i j k nz
  have ts : t = s := Classical.byContradiction fun ne => miss ⟨t,mem_erase.mpr ⟨ne,ht⟩,ont⟩
  subst t
  refine ⟨ont,A.essential last b h nz ?_⟩
  intro a ha
  by_contra hn
  obtain ⟨t,lt,keep⟩ := A.earlier s a (mem_filter.mp ha).2
  have ht := init s hs t lt
  have ne : t ≠ s := fun eq => lt.ne (congrArg A.o eq)
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact miss ⟨t,mem_erase.mpr ⟨ne,ht⟩,keep i (Ne.symm hn.1) ont.1,
    keep j (Ne.symm hn.2.1) ont.2.1,keep k (Ne.symm hn.2.2) ont.2.2⟩

theorem pivot {i j k : I} (ont : A.onCone s i j k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (eq : A.pos s = {i,j,k}) :
    ∃ q ∈ quads A.x, (∀ t, A.o s < A.o t → q t = 0) ∧ A.pairing q i j k ≠ 0 := by
  have size := A.size s
  change (A.pos s).card + (A.neg s).card = 5 at size
  rw [eq,show ({i,j,k} : Finset I).card = 3 from card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩] at size
  obtain ⟨a,d,_,ad⟩ := card_eq_two.mp (show (A.neg s).card = 2 by omega)
  let q := A.x a * A.x d
  have qs : q s ≠ 0 := by
    have l : a ∈ A.neg s := by rw [ad]; simp
    have r : d ∈ A.neg s := by rw [ad]; simp
    exact mul_ne_zero (mem_filter.mp l).2.ne (mem_filter.mp r).2.ne
  have ql (t) (l : A.o s < A.o t) : q t = 0 := by
    obtain ⟨p,hp,pz⟩ := (A.sep s t l).2
    have mem : p ∈ A.neg s := mem_filter.mpr ⟨mem_univ _,hp⟩
    rw [ad,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl <;> simp [q,pz]
  refine ⟨q,quad_mem _ _ _,ql,?_⟩
  rw [pairing,sum_eq_single s]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (A.nz _) qs) ont.1)
      ont.2.1) ont.2.2
  · intro t _ ne
    rcases lt_or_gt_of_ne (A.inj.ne ne) with l|l
    · obtain ⟨p,hp,pz⟩ := (A.sep t s l).1
      have mem : p ∈ A.pos s := mem_filter.mpr ⟨mem_univ _,hp⟩
      rw [eq,mem_insert,mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl <;> simp [pz]
    simp [ql t l]
  simp

include init hs last in
theorem remove {W : Cube I} (b : A.Balanced W) (h : A.supported S W) :
    ∃ y ∈ quads A.x, A.supported (S.erase s) (W - A.pairing y) := by
  by_cases small : A.supported (S.erase s) W
  · exact ⟨0,Submodule.zero_mem _,by rwa [pair_zero,sub_zero]⟩
  unfold supported at small
  obtain ⟨i,hi⟩ := not_forall.mp small
  obtain ⟨j,hj⟩ := not_forall.mp hi
  obtain ⟨k,hk⟩ := not_forall.mp hj
  obtain ⟨nz,miss⟩ := not_imp.mp hk
  obtain ⟨ont,ij,ik,jk,eq⟩ := A.uncovered init hs last b h nz miss
  obtain ⟨q,hq,ql,valnz⟩ := A.pivot ont ij ik jk eq
  let y := (W i j k / A.pairing q i j k) • q
  have hy : y ∈ quads A.x := Submodule.smul_mem _ _ hq
  let Z := W - A.pairing y
  have zero : Z i j k = 0 := by
    simp only [Z,y,pair_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ valnz,sub_self]
  have hz : A.supported S Z := by
    intro u v z n
    by_cases e : W u v z = 0
    · by_contra none
      apply n
      change W u v z - A.pairing y u v z = 0
      rw [e,pairing,sum_eq_zero,sub_zero]
      intro t _
      by_cases l : A.o s < A.o t
      · simp [y,ql t l]
      have m : t ∈ S := (lt_or_eq_of_le (le_of_not_gt l)).elim (init s hs t)
        (fun eq => (A.inj eq).symm ▸ hs)
      have no : ¬ A.onCone t u v z := fun val => none ⟨t,m,val⟩
      simp only [onCone,ne_eq,not_and_or,not_not] at no
      rcases no with no|no|no <;> simp [no]
    exact h _ _ _ e
  refine ⟨y,hy,?_⟩
  change A.supported (S.erase s) Z
  intro u v z n
  by_contra none
  have bz := A.subtract b hy
  obtain ⟨_,_,_,_,eq'⟩ := A.uncovered init hs last bz hz n none
  exact n ((A.perm bz i j k u v z ij ik jk (eq.symm.trans eq')).symm.trans zero)

/-- Representation of arbitrary cubic stresses by quadratic columns.
The reverse shelling triangularizes the system, including the non-squarefree part. -/
theorem represent {W : Cube I} (b : A.Balanced W) (h : A.supported univ W) :
    ∃ y ∈ quads A.x, W = A.pairing y := by
  suffices ∀ S : Finset M, (∀ s ∈ S, ∀ t, A.o t < A.o s → t ∈ S) →
      ∀ Z : Cube I, A.Balanced Z → A.supported S Z → ∃ y ∈ quads A.x, Z = A.pairing y from
    this univ (by simp) W b h
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro init Z bz hz
    rcases S.eq_empty_or_nonempty with emp | hn
    · refine ⟨0,Submodule.zero_mem _,?_⟩
      rw [pair_zero]
      funext i j k
      by_contra n
      obtain ⟨t,ht,_⟩ := hz i j k n
      simp [emp] at ht
    obtain ⟨s,hs,last⟩ := S.exists_max_image A.o hn
    obtain ⟨q,hq,hz'⟩ := A.remove init hs last bz hz
    have cut : ∀ u ∈ S.erase s, ∀ t, A.o t < A.o u → t ∈ S.erase s := by
      intro u hu t l
      have us := (mem_erase.mp hu).2
      exact mem_erase.mpr ⟨fun e => (l.trans_le (last u us)).ne (congrArg A.o e),init u us t l⟩
    obtain ⟨y,hy,ey⟩ := ih _ (erase_ssubset hs) cut _ (A.subtract bz hq) hz'
    exact ⟨y+q,Submodule.add_mem _ hy hq,by rw [pair_add,← ey,sub_add_cancel]⟩

end Shell
end SixFlags.Trace
