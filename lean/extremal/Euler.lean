import extremal.Sweep
import Six.Census
import Six.Local.SixDefs

noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {m : ℕ} {g : Grading L m}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def layer (g : Grading L m) (a b : L) (k : ℕ) :=
  univ.filter (fun x : L => a ≤ x ∧ x ≤ b ∧ g.rk x = g.rk a + k)

@[simp] theorem layer_mem {a b x : L} {k : ℕ} :
    x ∈ layer g a b k ↔ a ≤ x ∧ x ≤ b ∧ g.rk x = g.rk a + k := by simp [layer]

theorem layer_first {a b : L} (ab : a ≤ b) : (layer g a b 0).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨a,?_⟩
  ext x
  rw [layer_mem,mem_singleton,Nat.add_zero]
  constructor
  · exact fun t => (g.eq_rank t.1 t.2.2.symm).symm
  rintro rfl
  exact ⟨le_rfl,ab,rfl⟩

theorem layer_last {a b : L} {d : ℕ} (ab : a ≤ b) (hd : g.rk b = g.rk a + d) :
    (layer g a b d).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨b,?_⟩
  ext x
  rw [layer_mem,mem_singleton,← hd]
  constructor
  · exact fun t => g.eq_rank t.2.1 t.2.2
  rintro rfl
  exact ⟨ab,le_rfl,rfl⟩

/-- Relative rank layers of any nontrivial interval satisfy Euler's formula. -/
theorem layer_euler (r : g.Realization E) {a b : L} {d : ℕ} (ab : a < b)
    (hd : g.rk b = g.rk a + d) :
    (∑ k ∈ range (d+1), ((layer g a b k).card : ℤ) * (-1:ℤ)^k) = 0 := by
  let S := univ.filter (fun x : L => a ≤ x ∧ x ≤ b)
  let f (x : L) := g.rk x - g.rk a
  have e (x) (hx : x ∈ S) : g.rk a + f x = g.rk x :=
    Nat.add_sub_of_le (g.strict.monotone (mem_filter.mp hx).2.1)
  have m (x) (hx : x ∈ S) : f x ∈ range (d+1) := by
    have := g.strict.monotone (mem_filter.mp hx).2.2
    rw [mem_range]
    unfold f
    omega
  have c (k : ℕ) : S.filter (fun x => f x = k) = layer g a b k := by
    ext x
    rw [mem_filter,layer_mem]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,(e x h).symm⟩
    rintro ⟨ax,xb,rx⟩
    exact ⟨mem_filter.mpr ⟨mem_univ _,ax,xb⟩,by unfold f; omega⟩
  have sum : (-1:ℤ)^g.rk a * (∑ k ∈ range (d+1), ((layer g a b k).card : ℤ)*(-1:ℤ)^k) = 0 := by
    rw [← interval_euler r ab,← sum_fiberwise_of_maps_to m,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [c]
    have q : ∀ x ∈ layer g a b k, (-1:ℤ)^g.rk x = (-1:ℤ)^(g.rk a + k) :=
      fun _ h => congrArg (fun z => (-1:ℤ)^z) (layer_mem.mp h).2.2
    rw [sum_congr rfl q,sum_const,nsmul_eq_mul,pow_add,mul_left_comm]
  exact (mul_eq_zero.mp sum).resolve_left (pow_ne_zero _ (by decide))

theorem layer_four (r : g.Realization E) {a b : L} (ab : a ≤ b)
    (hd : g.rk b = g.rk a + 4) :
    (layer g a b 1).card + (layer g a b 3).card =
      (layer g a b 2).card + 2 := by
  have e := layer_euler r (ab.lt_of_ne (fun h => by rw [h] at hd; omega)) hd
  simp only [sum_range_succ,sum_range_zero,layer_first ab,layer_last ab hd] at e
  norm_num at e
  omega

theorem layer_five (r : g.Realization E) {a b : L} (ab : a ≤ b)
    (hd : g.rk b = g.rk a + 5) :
    (layer g a b 1).card + (layer g a b 3).card =
      (layer g a b 2).card + (layer g a b 4).card := by
  have e := layer_euler r (ab.lt_of_ne (fun h => by rw [h] at hd; omega)) hd
  simp only [sum_range_succ,sum_range_zero,layer_first ab,layer_last ab hd] at e
  norm_num at e
  omega

theorem layer_six (r : g.Realization E) {a b : L} (ab : a ≤ b)
    (hd : g.rk b = g.rk a + 6) :
    (layer g a b 1).card + (layer g a b 3).card + (layer g a b 5).card =
      (layer g a b 2).card + (layer g a b 4).card + 2 := by
  have e := layer_euler r (ab.lt_of_ne (fun h => by rw [h] at hd; omega)) hd
  simp only [sum_range_succ,sum_range_zero,layer_first ab,layer_last ab hd] at e
  norm_num at e
  omega


section RankSeven
variable {g : Grading L 7}

theorem layer_top (g : Grading L 7) (a : L) (k : ℕ) :
    layer g a ⊤ k = above g (g.rk a + k) a := by ext; simp [and_comm]

theorem euler_above (r : g.Realization E) : EulerAbove g := by
  intro a ha
  have ra := level_iff.mp ha
  have h := layer_four r (le_top : a ≤ ⊤) (by rw [ra,g.top])
  norm_num [layer_top,ra] at h
  rw [diamond_q g a ra]
  unfold d
  omega

theorem euler_below (r : g.Realization E) : EulerBelow g := by
  intro b hb
  have rb := level_iff.mp hb
  have m (k : ℕ) (hk : k < 7) :
      above g.dual k (OrderDual.toDual b) = (below g (7-k) b : Finset L) := by
    ext x
    rw [up_iff]
    change (7 - g.rk (OrderDual.ofDual x) = k ∧ OrderDual.ofDual x ≤ b) ↔
      OrderDual.ofDual x ∈ below g (7-k) b
    rw [down_iff]
    have := g.le_rank (OrderDual.ofDual x)
    exact and_congr_left (fun _ => by omega)
  have h := euler_above r.dual (OrderDual.toDual b)
    (level_iff.mpr (by change 7-g.rk b = 3; omega))
  rw [d,m 6 (by decide),m 4 (by decide)] at h
  refine h.trans (congrArg (· + 4) ?_)
  exact sum_congr rfl (fun x _ => swap_q g x)

theorem Local.slice_euler (r : g.Realization E) {e h : L}
    (re : g.rk e = 2) (rh : g.rk h = 6) (eh : e ≤ h) :
    (Local.slice g e 3 h).card + (Local.slice g e 5 h).card =
      (Local.slice g e 4 h).card + 2 := by
  have l (k : ℕ) : layer g e h k = Local.slice g e (2+k) h := by
    ext; simp [re,and_comm,and_assoc]
  have s := layer_four r eh (by omega)
  simp only [l] at s
  exact s
end RankSeven
end SixFlags
