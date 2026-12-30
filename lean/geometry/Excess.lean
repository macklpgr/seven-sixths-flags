import Six.Figures
import extremal.Euler
import Five.Mids

/-! Counts for the polygon inequality of a five-dimensional polytope. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.ShadowCount
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 6}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def cells (g : Grading L 6) (i : ℕ) := univ.filter (fun x : L => g.rk x = i)

@[simp] theorem cells_iff {x : L} {i : ℕ} : x ∈ cells g i ↔ g.rk x = i := by simp [cells]

def lower (g : Grading L 6) (i : ℕ) (x : L) := (cells g i).filter (· ≤ x)
def upper (g : Grading L 6) (i : ℕ) (x : L) := (cells g i).filter (x ≤ ·)
def pairs (g : Grading L 6) (i j : ℕ) := ∑ y ∈ cells g j, (lower g i y).card

theorem flip (g : Grading L 6) (i j : ℕ) :
    pairs g i j = ∑ x ∈ cells g i, (upper g j x).card := by
  simp only [pairs, lower, upper, card_filter]
  rw [sum_comm]

theorem edge_ends (g : Grading L 6) : pairs g 1 2 = countRank g 2 * 2 := by
  change (∑ e ∈ cells g 2, (lower g 1 e).card) = (cells g 2).card * 2
  apply sum_const_nat
  intro e he
  have re := cells_iff.mp he
  have eq : lower g 1 e = Barany.mids ⊥ e := by
    ext x
    rw [lower,mem_filter,cells_iff,Barany.mid_iff]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨bot_lt_iff_ne_bot.mpr (fun h => by rw [h,g.bot] at a; contradiction),
        b.lt_of_ne (fun h => by rw [h] at a; omega)⟩
    intro t
    have := g.strict t.1
    have := g.strict t.2
    have := g.bot
    exact ⟨by omega,t.2.le⟩
  rw [eq,Barany.mid_count (g:=g) bot_le (by rw [re,g.bot])]

theorem ridge_sides (g : Grading L 6) : pairs g 4 5 = countRank g 4 * 2 := by
  rw [flip]
  change _ = (cells g 4).card * 2
  apply sum_const_nat
  intro e he
  have re := cells_iff.mp he
  have eq : upper g 5 e = Barany.mids e ⊤ := by
    ext x
    rw [upper,mem_filter,cells_iff,Barany.mid_iff]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨b.lt_of_ne (fun h => by rw [h] at re; omega),
        lt_top_iff_ne_top.mpr (fun h => by rw [h,g.top] at a; contradiction)⟩
    intro t
    have := g.strict t.1
    have := g.strict t.2
    have := g.top
    exact ⟨by omega,t.1.le⟩
  rw [eq,Barany.mid_count (g:=g) le_top (by rw [re,g.top])]

theorem euler (r : g.Realization E) :
    countRank g 1 + countRank g 3 + countRank g 5 = countRank g 2 + countRank g 4 + 2 := by
  have h := layer_six r (bot_le : (⊥:L) ≤ ⊤) (by rw [g.top,g.bot])
  have eq (i : ℕ) : layer g ⊥ ⊤ i = cells g i := by ext; simp [g.bot]
  simp only [eq] at h
  exact h

theorem veuler (r : g.Realization E) :
    pairs g 1 2 + pairs g 1 4 = pairs g 1 3 + pairs g 1 5 := by
  simp only [flip,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  have rx := cells_iff.mp hx
  have eq (i : ℕ) : layer g x ⊤ i = upper g (1+i) x := by ext; simp [upper,rx,and_comm]
  have h := layer_five r (le_top : x ≤ ⊤) (by rw [g.top,rx])
  simp only [eq] at h
  exact h

def excess (g : Grading L 6) (i j : ℕ) : ℤ :=
  (pairs g i j : ℤ) - (j : ℤ) * countRank g j

/-- The error term relative to the simplicial Dehn–Sommerville formula. -/
theorem defect (r : g.Realization E) :
    (4:ℤ) * countRank g 2 - countRank g 3 =
      10 * (countRank g 1 : ℤ) - 20 + excess g 4 5 - 3 * excess g 1 5 +
      3 * excess g 1 4 - 3 * excess g 1 3 := by
  have := euler r
  have := veuler r
  have := edge_ends g
  have := ridge_sides g
  unfold excess
  norm_num
  omega

theorem first_card (g : Grading L 6) {a b : L} (ab : a ≤ b) :
    g.rk b - g.rk a ≤ (layer g a b 1).card := by
  obtain rfl | lt := ab.eq_or_lt
  · simp
  obtain ⟨y,ay,yb,ep⟩ := g.backStep lt
  obtain ⟨w,aw,wb,rw,wn⟩ := g.escape ay ab yb.not_ge
  have sub : layer g a y 1 ⊂ layer g a b 1 := by
    constructor
    · intro x hx
      obtain ⟨ax,xy,rx⟩ := layer_mem.mp hx
      exact layer_mem.mpr ⟨ax,xy.trans yb.le,rx⟩
    · intro h
      exact wn (layer_mem.mp (h (layer_mem.mpr ⟨aw.le,wb,rw⟩))).2.1
  have := card_lt_card sub
  have := first_card g ay
  omega
termination_by g.rk b
decreasing_by omega

theorem vertices_min (g : Grading L 6) (x : L) : g.rk x ≤ (lower g 1 x).card := by
  have eq : layer g ⊥ x 1 = lower g 1 x := by ext; simp [lower,g.bot,and_comm]
  simpa only [eq,g.bot,Nat.sub_zero] using first_card g (bot_le : ⊥ ≤ x)

theorem facets_min (g : Grading L 6) (x : L) : g.rk x ≤ (lower g (g.rk x - 1) x).card := by
  have b := g.le_rank x
  by_cases h : g.rk x = 0
  · simp [h]
  let S : Finset L := lower g (g.rk x - 1) x
  have eq : layer g.dual (OrderDual.toDual x) ⊤ 1 =
      (show Finset Lᵒᵈ from S) := by
    ext y
    rw [layer_mem]
    change (OrderDual.ofDual y ≤ x ∧ y ≤ (⊤ : Lᵒᵈ) ∧
      6 - g.rk (OrderDual.ofDual y) = 6 - g.rk x + 1) ↔
      OrderDual.ofDual y ∈ lower g (g.rk x - 1) x
    have := g.le_rank (OrderDual.ofDual y)
    rw [lower,mem_filter,cells_iff]
    simp only [le_top, true_and]
    constructor <;> intro e <;> constructor <;> first | omega | tauto
  have t := first_card g.dual (le_top : OrderDual.toDual x ≤ ⊤)
  rw [eq,g.dual.top] at t
  change 6 - (6 - g.rk x) ≤ (lower g (g.rk x - 1) x).card at t
  omega

theorem positive (g : Grading L 6) (i j : ℕ)
    (h : i = 1 ∨ i = j - 1) : 0 ≤ excess g i j := by
  have t : (cells g j).card * j ≤ pairs g i j := by
    calc
      _ = ∑ _x ∈ cells g j, j := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have e := cells_iff.mp hx
        rcases h with rfl | rfl
        · exact e ▸ vertices_min g x
        simpa only [e] using facets_min g x
  unfold excess
  rw [sub_nonneg]
  exact_mod_cast (Nat.mul_comm j (cells g j).card).trans_le t

/-- A bound allowing nonsimplicial facets and polygons provided their total
    number of excess vertices is small enough. -/
theorem sparse_excess (r : g.Realization E)
    (p : 3 * excess g 1 3 + 3 * excess g 1 5 ≤ 10 * (countRank g 1 : ℤ) - 20) :
    countRank g 3 ≤ 4 * countRank g 2 := by
  have := positive g 4 5 (Or.inr rfl)
  have := positive g 1 4 (Or.inl rfl)
  have := defect r
  omega

theorem no_excess (g : Grading L 6) (j : ℕ)
    (h : ∀ x ∈ cells g j, (lower g 1 x).card = j) : excess g 1 j = 0 := by
  have z : pairs g 1 j = countRank g j * j := sum_const_nat h
  rw [excess,z,Nat.cast_mul,mul_comm,sub_self]

theorem simplicial (r : g.Realization E)
    (t : ∀ x ∈ cells g 3, (lower g 1 x).card = 3)
    (f : ∀ x ∈ cells g 5, (lower g 1 x).card = 5) :
    countRank g 3 ≤ 4 * countRank g 2 := by
  apply sparse_excess r
  rw [no_excess g 3 t, no_excess g 5 f]
  have n := vertices_min g ⊤
  rw [g.top,show lower g 1 ⊤ = cells g 1 from by ext; simp [lower]] at n
  change 6 ≤ countRank g 1 at n
  omega


/-- At a vertex, each incident polygon determines two different incident edges,
    and the join of those two edges recovers the polygon. -/
theorem neighbors (g : Grading L 6) {x : L} (rx : g.rk x = 1) :
    2 * (upper g 3 x).card ≤ (upper g 2 x).card * ((upper g 2 x).card - 1) := by
  have a (z) (hz : z ∈ upper g 3 x) :
      ((upper g 2 x).filter (· ≤ z)).card = 2 := by
    obtain ⟨rz,xz⟩ := mem_filter.mp hz
    rw [cells_iff] at rz
    have eq : ((upper g 2 x).filter (· ≤ z)) = Barany.mids x z := by
      ext y
      simp only [upper,mem_filter,cells_iff,Barany.mid_iff]
      constructor
      · rintro ⟨⟨ry,xy⟩,yz⟩
        exact ⟨xy.lt_of_ne (fun e => by rw [e] at rx; omega),
          yz.lt_of_ne (fun e => by rw [e] at ry; omega)⟩
      intro h
      have := g.strict h.1
      have := g.strict h.2
      exact ⟨⟨by omega,h.1.le⟩,h.2.le⟩
    rw [eq,Barany.mid_count (g:=g) xz (by omega)]
  have b (y) (hy : y ∈ upper g 2 x) :
      ((upper g 3 x).filter (y ≤ ·)).card ≤ (upper g 2 x).card - 1 := by
    obtain ⟨ry,xy⟩ := mem_filter.mp hy
    rw [cells_iff] at ry
    let U := (upper g 3 x).filter (y ≤ ·)
    have p (z) (hz : z ∈ U) : ∃ w ∈ (upper g 2 x).erase y, y ⊔ w = z := by
      obtain ⟨hz,yz⟩ := mem_filter.mp hz
      have rz := cells_iff.mp (mem_filter.mp hz).1
      obtain ⟨w,⟨xw,wz,ne⟩,_⟩ := g.other
        (xy.lt_of_ne (fun e => by rw [e] at rx; omega))
        (yz.lt_of_ne (fun e => by rw [e] at ry; omega)) (by omega)
      have rw : g.rk w = 2 := by have := g.strict xw; have := g.strict wz; omega
      exact ⟨w,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨cells_iff.mpr rw,xw.le⟩⟩,
        g.join_other yz wz.le (by omega) (by omega) ne⟩
    choose w hw eq using p
    rw [← card_erase_of_mem hy]
    apply card_le_card_of_injOn (fun z => if hz : z ∈ U then w z hz else y)
    · intro z hz
      change z ∈ U at hz
      simp only [dite_eq_left hz]
      exact hw z hz
    · intro z hz t ht e
      change z ∈ U at hz
      change t ∈ U at ht
      simp only [dite_eq_left hz,dite_eq_left ht] at e
      exact (eq z hz).symm.trans ((congrArg (y ⊔ ·) e).trans (eq t ht))
  rw [Nat.mul_comm 2]
  exact Barany.rows _ _ (fun z y => y ≤ z) (fun z hz => (a z hz).ge) b

def degree (g : Grading L 6) (x : L) := (upper g 2 x).card

/-- No realizability assumption is needed for the direct degree bound. -/
theorem degree_bound (g : Grading L 6) :
    6 * countRank g 3 ≤ ∑ x ∈ cells g 1, degree g x * (degree g x - 1) := by
  have a := positive g 1 3 (Or.inl rfl)
  unfold excess at a
  norm_num at a
  have b := sum_le_sum (s:=cells g 1) (fun x hx => neighbors g (cells_iff.mp hx))
  rw [← mul_sum,← flip] at b
  unfold degree
  omega

theorem degree_shadow (g : Grading L 6)
    (h : (∑ x ∈ cells g 1, degree g x * (degree g x - 1)) ≤
        12 * ∑ x ∈ cells g 1, degree g x) :
    countRank g 3 ≤ 4 * countRank g 2 := by
  have b := (degree_bound g).trans h
  unfold degree at b
  rw [← flip,edge_ends] at b
  omega

theorem bounded_degree (g : Grading L 6)
    (h : ∀ x ∈ cells g 1, degree g x ≤ 13) : countRank g 3 ≤ 4 * countRank g 2 := by
  apply degree_shadow
  rw [mul_sum]
  refine sum_le_sum (fun x hx => ?_)
  rw [Nat.mul_comm 12]
  exact Nat.mul_le_mul_left _ (by have := h x hx; omega)


section Six
variable {j : Grading L 7}

/-- The two local tests can be used independently at different vertices. -/
def localTest (g : Grading L 6) : Prop :=
  (3 * excess g 1 3 + 3 * excess g 1 5 ≤ 10 * (countRank g 1 : ℤ) - 20 +
     3 * excess g 1 4) ∨
  (∑ x ∈ cells g 1, degree g x * (degree g x - 1)) ≤
    12 * (∑ x ∈ cells g 1, degree g x) + 2 * (excess g 1 3).toNat

theorem test_suffices (r : g.Realization E) (h : localTest g) :
    countRank g 3 ≤ 4 * countRank g 2 := by
  rcases h with a | a
  · have := defect r
    have := positive g 4 5 (Or.inr rfl)
    omega
  have b := sum_le_sum (s:=cells g 1) (fun x hx => neighbors g (cells_iff.mp hx))
  rw [← mul_sum,← flip] at b
  unfold degree excess at a
  have t := positive g 1 3 (Or.inl rfl)
  unfold excess at t
  norm_num at a t
  rw [← flip g 1 2,edge_ends] at a
  omega

theorem shadow_of_tests (r : j.Realization E)
    (h : ∀ (v : L) (hv : j.rk v = 1), localTest (figure hv)) :
    (polyTable j).H ≤ 4 * (polyTable j).L := by
  rw [← mass_H,← mass_L,mass,mass,mul_sum]
  refine sum_le_sum fun v hv => ?_
  have e := level_iff.mp hv
  have l := test_suffices (figureReal r e) (h v e)
  rw [figure_count,figure_count] at l
  exact l

end Six
end SixFlags.ShadowCount

