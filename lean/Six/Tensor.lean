import Six.Spokes
import Six.Trace

/-! A separation argument in the space of ordered triples. Symmetrizing
the elementary tensor, without dividing by orbit size, deals uniformly
with edges, squares and cubes. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Spokes
open Trace

variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}
  {E : Type} [AddCommGroup E] [Module ℝ E] (r : g.Realization E)

def image : Submodule ℝ (Cube (W g)) where
  carrier := {z | ∃ A : W g → W g → Dual ℝ E, ∀ a b c, allowed a b c →
    cubic r A a b c = z a b c}
  zero_mem' := ⟨0,by simp [cubic,pair]⟩
  add_mem' := by
    rintro z y ⟨A,az⟩ ⟨B,by'⟩
    refine ⟨A+B,fun a b c h => ?_⟩
    simp only [Pi.add_apply,← az _ _ _ h,← by' _ _ _ h,cubic,pair,LinearMap.add_apply]
    ring
  smul_mem' := by
    rintro u z ⟨A,az⟩
    refine ⟨u • A,fun a b c h => ?_⟩
    simp only [Pi.smul_apply,← az _ _ _ h,cubic,pair,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul]
    ring

def hit {I : Type} (a i : I) : ℝ := if a = i then 1 else 0

def sym {I : Type} (a b c : I) : Cube I :=
  fun i j k =>
    hit i a * (hit j b * hit k c + hit k b * hit j c) +
    hit j a * (hit k b * hit i c + hit i b * hit k c) +
    hit k a * (hit i b * hit j c + hit j b * hit i c)

theorem sym_swap {I : Type} (a b c : I) : sym a b c = sym b a c := by
  funext i j k
  unfold sym
  ring

theorem sym_turn {I : Type} (a b c : I) : sym a b c = sym a c b := by
  funext i j k
  unfold sym
  ring

theorem sym_nz {I : Type} [DecidableEq I] {a b c i j k : I} (h : sym a b c i j k ≠ 0) :
    ({a,b,c} : Finset I) = {i,j,k} := by
  simp only [sym,hit] at h
  ext x
  simp only [mem_insert,mem_singleton]
  grind

theorem sym_off {a b c : W g} (n : ¬ allowed a b c) : sym a b c ∈ image r := by
  refine ⟨0,fun i j k h => ?_⟩
  simp only [cubic,pair,Pi.zero_apply,add_zero,LinearMap.zero_apply]
  by_contra ne
  obtain ⟨t,hi,hj,hk⟩ := h
  have ss : ({i,j,k} : Finset _) ⊆ corners t := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  rw [← sym_nz (Ne.symm ne)] at ss
  exact n ⟨t,ss (by simp),ss (by simp),ss (by simp)⟩

variable [Fintype L]

theorem sym_sum (f : Dual ℝ E) (b c : W g) :
    (∑ a : W g, f (coord r a) • sym a b c) ∈ image r := by
  let A : W g → W g → Dual ℝ E := fun i j => (hit i b * hit j c) • f
  refine ⟨A,fun i j k _ => ?_⟩
  have term (p q u a : W g) :
      f (coord r a) * (hit p a * (hit q b * hit u c + hit u b * hit q c)) =
      if a = p then f (coord r p) * (hit q b * hit u c + hit u b * hit q c) else 0 := by
    by_cases e : a = p
    · simp [e,hit]
    simp [hit,e,Ne.symm e]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sym]
  rw [show (∑ a : W g, f (coord r a) *
     (hit i a * (hit j b * hit k c + hit k b * hit j c) +
      hit j a * (hit k b * hit i c + hit i b * hit k c) +
      hit k a * (hit i b * hit j c + hit j b * hit i c))) =
    (∑ a : W g, f (coord r a) * (hit i a * (hit j b * hit k c + hit k b * hit j c))) +
    (∑ a : W g, f (coord r a) * (hit j a * (hit k b * hit i c + hit i b * hit k c))) +
    (∑ a : W g, f (coord r a) * (hit k a * (hit i b * hit j c + hit j b * hit i c))) by
      simp only [mul_add,sum_add_distrib]]
  simp only [term,sum_ite_eq',mem_univ,ite_true,cubic,pair,A,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

structure Equilibrium (z : Cube (W g)) : Prop where
  swap : ∀ a b c, z a b c = z b a c
  turn : ∀ a b c, z a b c = z a c b
  support : ∀ a b c, z a b c ≠ 0 → allowed a b c
  balance : ∀ f : Dual ℝ E, ∀ b c, ∑ a, f (coord r a) * z a b c = 0

theorem separated {x : Cube (W g)} (n : x ∉ image r) :
    ∃ l : Dual ℝ (Cube (W g)), l x ≠ 0 ∧
      Equilibrium r (fun a b c => l (sym a b c)) := by
  obtain ⟨l,h,k⟩ := Submodule.exists_le_ker_of_notMem n
  refine ⟨l,h,fun a b c => congrArg l (sym_swap a b c),
    fun a b c => congrArg l (sym_turn a b c),fun a b c nz => ?_,fun f b c => ?_⟩
  · exact Classical.byContradiction fun h => nz (LinearMap.mem_ker.mp (k (sym_off r h)))
  have e := LinearMap.mem_ker.mp (k (sym_sum r f b c))
  simpa only [map_sum,map_smul,smul_eq_mul] using e

def monomial (t : Triangle g) := sym (i t) (j t) (k t)

omit [Fintype L] in
theorem distinct (t : Triangle g) : i t ≠ j t ∧ i t ≠ k t ∧ j t ≠ k t :=
  ⟨fun he => Fan.ends_ne _ _ (Sum.inl.inj he),by simp [i,k],by simp [j,k]⟩

omit [Fintype L] in
theorem monomial_repeat (t : Triangle g) (a b c : W g)
    (rep : a = b ∨ a = c ∨ b = c) : monomial t a b c = 0 := by
  by_contra h
  have e := sym_nz (I:=W g) (a:=i t) (b:=j t) (c:=k t) h
  obtain ⟨ij,ik,jk⟩ := distinct t
  have n : ({a,b,c} : Finset (W g)).card = 3 := by
    rw [← e]
    exact card_eq_three.mpr ⟨_,_,_,ij,ik,jk,rfl⟩
  rcases rep with rfl|rfl|rfl
  · rw [insert_idem] at n
    exact (by decide : ¬ 3 ≤ 2) (n ▸ card_le_two (a:=a) (b:=c))
  · rw [insert_comm,insert_eq_of_mem (mem_singleton_self a)] at n
    exact (by decide : ¬ 3 ≤ 2) (n ▸ card_le_two (a:=b) (b:=a))
  rw [insert_eq_of_mem (mem_singleton_self b)] at n
  exact (by decide : ¬ 3 ≤ 2) (n ▸ card_le_two (a:=a) (b:=b))

omit [Fintype L] in
theorem monomial_triangle (s t : Triangle g) :
    monomial s (i t) (j t) (k t) = if s = t then 1 else 0 := by
  split
  · subst s
    obtain ⟨ij,ik,jk⟩ := distinct t
    simp [monomial,sym,hit,ij,ik,jk,ij.symm,ik.symm,jk.symm]
  next n =>
    by_contra ne
    exact n (corner_inj (sym_nz (I:=W g) (a:=i s) (b:=j s) (c:=k s) ne))

/-- Duality with no assumed independence of the repeated-index equations.
Only coefficients of distinct triangles need to vanish in the annihilator. -/
theorem triples_of_equilibrium
    (zero : ∀ z, Equilibrium r z → ∀ t, z (i t) (j t) (k t) = 0) : AllTriples r := by
  intro w
  let x := ∑ t : Triangle g, w t • monomial t
  have hx : x ∈ image r := by
    by_contra n
    obtain ⟨l,ne,h⟩ := separated r n
    apply ne
    unfold x; rw [map_sum]
    exact sum_eq_zero fun t _ => by
      rw [map_smul,show l (monomial t) = 0 from zero _ h t,smul_zero]
  obtain ⟨A,hA⟩ := hx
  refine ⟨A,fun a b c ok rep => ?_,fun t => ?_⟩
  · rw [hA _ _ _ ok]
    simp [x,monomial_repeat _ _ _ _ rep]
  rw [hA _ _ _ ⟨t,by simp [corners],by simp [corners],by simp [corners]⟩]
  simp [x,monomial_triangle]

end SixFlags.Spokes
