import Six.Inputs
import extremal.SixRows
/-! Incidence sums on the actual graded lattice used in Sections 5 and 6. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}

theorem turn (g : Grading L 7) (i j : ℕ) (w : L → L → ℕ) :
    ∑ a ∈ level g i, ∑ b ∈ above g j a, w a b =
    ∑ b ∈ level g j, ∑ a ∈ below g i b, w a b := by
  have h (x : L) : above g j x = (level g j).filter (fun y => x ≤ y) := by ext; simp
  have k (y : L) : below g i y = (level g i).filter (fun x => x ≤ y) := by ext; simp
  simp only [h,k,sum_filter]
  rw [sum_comm]

def mass (g : Grading L 7) (i j : ℕ) := ∑ a ∈ level g i, (above g j a).card

theorem mass_down (g : Grading L 7) (i j : ℕ) :
    mass g i j = ∑ b ∈ level g j, (below g i b).card := by
  simpa [mass] using turn g i j (fun _ _ => 1)

theorem mass_L (g : Grading L 7) : mass g 1 3 = (polyTable g).L := by
  rw [mass_down]
  exact sum_congr rfl (fun a ha => polygon_vertices g a (level_iff.mp ha))

theorem mass_H (g : Grading L 7) : mass g 1 4 = (polyTable g).H := mass_down g 1 4

theorem dual_three (g : Grading L 7) :
    level g.dual 3 = (level g 4 : Finset L) := by
  ext x
  rw [level_iff]
  change 7 - g.rk (OrderDual.ofDual x) = 3 ↔ OrderDual.ofDual x ∈ level g 4
  rw [level_iff]
  omega

theorem swap_p (g : Grading L 7) (b : L) :
    p g.dual (OrderDual.toDual b) = q g b := by
  apply congrArg Finset.card
  ext x
  rw [down_iff]
  change (7 - g.rk (OrderDual.ofDual x) = 2 ∧ b ≤ OrderDual.ofDual x) ↔
      OrderDual.ofDual x ∈ above g 5 b
  rw [up_iff]
  exact and_congr_left fun _ => by omega

theorem dual_L (g : Grading L 7) : mass g 4 5 = (polyTable g.dual).L := by
  change mass g 4 5 = ∑ b ∈ level g.dual 3, p g.dual b
  rw [dual_three]
  exact sum_congr rfl fun b _ => (swap_p g b).symm

theorem dual_A (g : Grading L 7) :
    (polyTable g.dual).A = ∑ a ∈ level g 3, ∑ b ∈ above g 4 a, q g b := by
  rw [turn g 3 4 (fun _ b => q g b)]
  change (∑ b ∈ level g.dual 3, p g.dual b * d g.dual b) = _
  rw [dual_three]
  refine sum_congr rfl ?_
  intro b _
  have h : above g.dual 4 b = (below g 3 (OrderDual.ofDual b) : Finset L) := by
    ext x
    rw [up_iff]
    change (7 - g.rk (OrderDual.ofDual x) = 4 ∧ OrderDual.ofDual x ≤ OrderDual.ofDual b) ↔
      OrderDual.ofDual x ∈ below g 3 (OrderDual.ofDual b)
    rw [down_iff]
    exact and_congr_left fun _ => by omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm,d,h]
  exact congrArg ((below g 3 b).card * ·) (swap_p g b)

def weight (g : Grading L 7) :=
  ∑ a ∈ level g 3, ∑ b ∈ above g 4 a, p g a * q g b

def orders (g : Grading L 7) :=
  ∑ a ∈ level g 3, p g a * (above g 6 a).card

theorem cells_eq (he : EulerAbove g) :
    2*orders g + 2*(polyTable g).A = 4*(polyTable g).L + weight g := by
  change 2*(∑ a ∈ level g 3, p g a * (above g 6 a).card) +
    2*(∑ a ∈ level g 3, p g a * d g a) = 4*(∑ a ∈ level g 3, p g a) + weight g
  unfold weight
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro a ha
  rw [← mul_sum]
  have e := congrArg (fun n => p g a * n) (he a ha)
  linarith

theorem chain_eq (g : Grading L 7) :
    weight g + 9*f23 g = 3*(polyTable g).A + 3*(polyTable g.dual).A +
      (polyTable g).cross := by
  rw [dual_A,← table_incidence g]
  simp only [Six.Table.A,Six.Table.cross,polyTable,weight,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro a ha
  have hp := p_three g (level_iff.mp ha)
  simp only [d,← mul_sum]
  have hq : (∑ b ∈ above g 4 a, q g b) =
      (∑ b ∈ above g 4 a, (q g b - 3)) + 3*(above g 4 a).card := by
    rw [Nat.mul_comm 3,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun b hb => (Nat.sub_add_cancel (q_three g (up_iff.mp hb).1)).symm
  rw [hq]
  have r : p g a = (p g a - 3) + 3 := (Nat.sub_add_cancel hp).symm
  generalize p g a - 3 = z at *
  rw [r]
  ring

open Barany (mids mid_iff)
theorem diamond_q (g : Grading L 7) (a : L) (ha : g.rk a = 3) :
    ∑ b ∈ above g 4 a, q g b = (above g 5 a).card * 2 := by
  have ht (b) (hb : b ∈ above g 4 a) : a < b ∧ g.rk b = 4 := by
    obtain ⟨r,l⟩ := up_iff.mp hb
    exact ⟨l.lt_of_ne (fun e => by rw [e] at ha; omega),r⟩
  have hu (c) (hc : c ∈ above g 5 a) :
      a ≤ c ∧ g.rk c = 5 ∧ mids a c ⊆ above g 4 a := by
    obtain ⟨r,l⟩ := up_iff.mp hc
    refine ⟨l,r,fun b hb => up_iff.mpr ⟨?_,(mid_iff.mp hb).1.le⟩⟩
    have := mid_rank (g:=g) hb (by omega)
    omega
  have eq (b) (hb : b ∈ above g 4 a) :
      above g 5 b = (above g 5 a).filter (fun c => b ∈ mids a c) := by
    obtain ⟨ab,rb⟩ := ht b hb
    ext c
    simp only [mem_filter,up_iff,mid_iff]
    exact ⟨fun t => ⟨⟨t.1,ab.le.trans t.2⟩,ab,
      t.2.lt_of_ne (fun e => by rw [e] at rb; have := t.1; omega)⟩,
      fun t => ⟨t.1.1,t.2.2.le⟩⟩
  calc
    _ = ∑ b ∈ above g 4 a, ((above g 5 a).filter (fun c => b ∈ mids a c)).card :=
      sum_congr rfl (fun b hb => congrArg Finset.card (eq b hb))
    _ = ∑ c ∈ above g 5 a, ((above g 4 a).filter (fun b => b ∈ mids a c)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = (above g 5 a).card * 2 := by
      apply sum_const_nat
      intro c hc
      obtain ⟨l,r,u⟩ := hu c hc
      have e : (above g 4 a).filter (fun b => b ∈ mids a c) = mids a c := by
        ext b
        exact mem_filter.trans (and_iff_right_of_imp (fun hm => u hm))
      rw [e,mid_count (g:=g) l (by omega)]

theorem mass_A (g : Grading L 7) : (polyTable g.dual).A = 2*mass g 3 5 := by
  rw [dual_A,mass,Nat.mul_comm,sum_mul]
  exact sum_congr rfl fun _ ha => diamond_q g _ (level_iff.mp ha)

theorem weight_sides (g : Grading L 7) :
    weight g = 2 * ∑ c ∈ level g 5, ∑ a ∈ below g 3 c, p g a := by
  rw [← turn g 3 5 (fun a _ => p g a),mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum,diamond_q g a (level_iff.mp ha),sum_const,smul_eq_mul]
  ring

theorem length_min (g : Grading L 7) {c : L} (hc : g.rk c = 5) :
    3*(below g 2 c).card ≤ ∑ a ∈ below g 3 c, p g a := by
  calc
    _ = ∑ _e ∈ below g 2 c, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ below g 2 c, ((below g 3 c).filter (fun a => e ≤ a)).card := by
      refine sum_le_sum ?_
      intro e he
      obtain ⟨re,ec⟩ := down_iff.mp he
      have w := three_up g ec (by omega)
      rw [re] at w
      have eq : (below g 3 c).filter (fun a => e ≤ a) =
          (above g 3 e).filter (fun a => a ≤ c) := by ext; simp [and_left_comm,and_comm]
      rw [eq]
      exact w
    _ = ∑ a ∈ below g 3 c, ((below g 2 c).filter (fun e => e ≤ a)).card :=
      Barany.transpose _ _ (· ≤ ·)
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      unfold p
      apply congrArg Finset.card
      ext e
      simp only [mem_filter,down_iff]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.trans (down_iff.mp ha).2⟩,t.2⟩⟩

theorem lengths_eq (g : Grading L 7) : 6 * mass g 2 5 ≤ weight g := by
  rw [weight_sides,mass_down,show 6 = 2*3 by decide,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  exact (sum_le_sum fun _ hc => length_min g (level_iff.mp hc))

def EulerIntervals (g : Grading L 7) : Prop := ∀ {a b : L}, a < b →
    (∑ x ∈ (univ.filter (fun x : L => a ≤ x ∧ x ≤ b)), (-1:ℤ)^g.rk x) = 0

omit [Fintype L] in
private theorem split_ranks (g : Grading L 7) (s : Finset L) :
    (∑ x ∈ s, (-1:ℤ)^g.rk x) =
      ∑ i ∈ range 8, (↑(s.filter fun x => g.rk x = i).card : ℤ) * (-1:ℤ)^i := by
  have b : ∀ x ∈ s, g.rk x ∈ range 8 := fun x _ => mem_range.mpr (Nat.lt_succ_of_le (g.le_rank x))
  rw [← sum_fiberwise_of_maps_to b (fun x => (-1:ℤ)^g.rk x)]
  refine sum_congr rfl ?_
  intro i _
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem vertex_euler (he : EulerIntervals g) {v : L} (hv : g.rk v = 1) :
    (above g 2 v).card + (above g 4 v).card + (above g 6 v).card =
      (above g 3 v).card + (above g 5 v).card + 2 := by
  have h := he (show v < ⊤ from lt_top_iff_ne_top.mpr (fun e => by rw [e,g.top] at hv; contradiction))
  rw [split_ranks] at h
  have a (i : ℕ) : ((univ.filter fun x : L => v ≤ x ∧ x ≤ ⊤).filter fun x => g.rk x = i) =
      above g i v := by ext; simp [and_comm]
  have z : above g 0 v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨rx,vx⟩ := up_iff.mp hx
    have := g.strict.monotone vx
    omega
  have u : above g 1 v = {v} := by
    ext x
    rw [up_iff,mem_singleton]
    exact ⟨fun t => (g.eq_rank t.2 (hv.trans t.1.symm)).symm,by rintro rfl; exact ⟨hv,le_rfl⟩⟩
  have t : above g 7 v = {⊤} := by
    ext x
    rw [up_iff,mem_singleton]
    exact ⟨fun w => g.eq_rank le_top (w.1.trans g.top.symm),by rintro rfl; exact ⟨g.top,le_top⟩⟩
  simp only [sum_range_succ,sum_range_zero,a,z,u,t,card_empty,card_singleton] at h
  norm_num at h
  omega

theorem four_euler (he : EulerIntervals g) {c : L} (hc : g.rk c = 5) :
    (below g 1 c).card + (below g 3 c).card =
      (below g 2 c).card + (below g 4 c).card := by
  have h := he (show ⊥ < c from bot_lt_iff_ne_bot.mpr (fun e => by rw [e,g.bot] at hc; contradiction))
  rw [split_ranks] at h
  have a (i : ℕ) : ((univ.filter fun x : L => ⊥ ≤ x ∧ x ≤ c).filter fun x => g.rk x = i) =
      below g i c := by ext; simp [and_comm]
  have z (i : ℕ) (hi : 5 < i) : below g i c = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨rx,xc⟩ := down_iff.mp hx
    have := g.strict.monotone xc
    omega
  have u : below g 5 c = {c} := by
    ext x
    rw [down_iff,mem_singleton]
    exact ⟨fun t => g.eq_rank t.2 (t.1.trans hc.symm),by rintro rfl; exact ⟨hc,le_rfl⟩⟩
  have t : below g 0 c = {⊥} := by
    ext x
    rw [down_iff,mem_singleton]
    exact ⟨fun w => (g.eq_rank bot_le (g.bot.trans w.1.symm)).symm,by rintro rfl; exact ⟨g.bot,bot_le⟩⟩
  simp only [sum_range_succ,sum_range_zero,a,z 6 (by decide),z 7 (by decide),u,t,card_empty,card_singleton] at h
  norm_num at h
  omega

theorem mass_euler (he : EulerIntervals g) :
    2*(polyTable g).H + (polyTable g.dual).A ≤
    2*mass g 2 5 + 2*(polyTable g).L + 2*(polyTable g.dual).L + 4*(level g 1).card := by
  have e : mass g 1 2 + mass g 1 4 + mass g 1 6 =
      mass g 1 3 + mass g 1 5 + (level g 1).card * 2 := by
    simp only [mass,← sum_add_distrib]
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun _ hv => vertex_euler he (level_iff.mp hv)
  have f : mass g 1 5 + mass g 3 5 = mass g 2 5 + mass g 4 5 := by
    simp only [mass_down,← sum_add_distrib]
    exact sum_congr rfl fun _ hc => four_euler he (level_iff.mp hc)
  rw [← mass_H,mass_A,← mass_L,← dual_L]
  omega

def census (he : EulerIntervals g) (ha : EulerAbove g) :
    Census (polyTable g) (polyTable g.dual) (Fintype.card L - 1) (f23 g) :=
  ⟨weight g,mass g 2 5,orders g,(level g 1).card,level_count g (by decide),
    chain_eq g,mass_euler he,lengths_eq g,cells_eq ha⟩

end SixFlags
