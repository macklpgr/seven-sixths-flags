import Six.Sums
import Six.Local.SixCells
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {e h t z r x y : L}
  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def numP (g : Grading L 7) (e h : L) := ((slice g e 3 h).filter (P g)).card
def numQ (g : Grading L 7) (e h : L) := ((slice g e 4 h).filter (Q g)).card
def delta (g : Grading L 7) (e h : L) :=
  ∑ z ∈ slice g e 5 h, ((slice g e 4 z).card - 3)
def uncovered (g : Grading L 7) (e h : L) :=
  (slice g e 3 h).card + excessQ g e h - (numP g e h + 2*numQ g e h)
def waste (g : Grading L 7) (e h : L) :=
  (slice g e 5 h).card + 8*delta g e h + 6*adj g e h + 4*excessQ g e h -
    (2*numP g e h + 2*numQ g e h)
def cost (g : Grading L 7) (e h : L) :=
  waste g e h + uncovered g e h + delta g e h + adj g e h + excessQ g e h
def allCells (g : Grading L 7) (w : L → L → ℕ) :=
  ∑ e ∈ level g 2, ∑ h ∈ above g 6 e, w e h

theorem totalVertices (g : Grading L 7) :
    allCells g (fun e h => (slice g e 3 h).card) = orders g := by
  have v := triple g 2 3 6 (fun _ _ _ => 1)
  simpa only [allCells,orders,p,sum_const,smul_eq_mul,mul_one] using v

theorem cofacets (g : Grading L 7) {z : L} (rz : g.rk z = 5) :
    (above g 6 z).card = 2 := by
  have l : above g 6 z = slice g z 6 ⊤ := by ext; simp
  rw [l]
  exact two le_top (by omega) g.top

theorem totalFaces (g : Grading L 7) :
    allCells g (fun e h => (slice g e 5 h).card) = 2*mass g 2 5 := by
  have v := triple g 2 5 6 (fun _ _ _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at v
  unfold allCells
  rw [v,mass_down,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [cofacets g (level_iff.mp hz),Nat.mul_comm]

theorem totalDelta (g : Grading L 7) :
    allCells g (delta g) + 6*mass g 2 5 = weight g := by
  unfold allCells delta
  rw [triple g 2 5 6 (fun e _z _h => (slice g e 4 _z).card - 3),
    mass_down,weight_sides,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have rz := level_iff.mp hz
  have f : ∑ a ∈ below g 3 z, p g a = ∑ e ∈ below g 2 z, (slice g e 3 z).card := by
    have r := countPairs g ⊥ z 2 3
    have w (i : ℕ) (u : L) : slice g ⊥ i u = below g i u := by ext; simp
    simp only [w] at r
    exact r.symm
  rw [f,mul_sum,Nat.mul_comm 6,← smul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ra,az⟩ := down_iff.mp ha
  have l := three (g:=g) (i:=3) az (by omega) rz
  rw [sum_const,smul_eq_mul,cofacets g rz,← polygon (g:=g) (i:=3) (by omega : g.rk a + 1 = 3) rz]
  omega

theorem marked_four (he : EulerAbove g) (rt : g.rk t = 3) (pt : P g t) :
    (above g 6 t).card = 4 := by
  have l := he t (level_iff.mpr rt)
  have a := pt.2
  have b (x) (hx : x ∈ above g 4 t) : q g x = 3 := by
    obtain ⟨rx,tx⟩ := up_iff.mp hx
    have := q_lt_d (g:=g) (a:=t) (b:=x) (pair_iff.mpr ⟨rt,rx,tx⟩)
    have := q_three g rx
    omega
  rw [sum_const_nat b] at l
  unfold d at *
  omega

theorem marked_six (he : EulerAbove g.dual) (rr : g.rk r = 4) (qr : Q g r) :
    (below g 2 r).card = 6 := by
  let b := OrderDual.toDual r
  have rb : g.dual.rk b = 3 := by change 7-g.rk r = 3; omega
  have pb := (Pdual g r).mpr qr
  have n := marked_four he rb pb
  have l := he b (level_iff.mpr rb)
  rw [diamond_q g.dual b rb] at l
  have e : above g.dual 5 b = (below g 2 r : Finset L) := by
    ext u
    rw [up_iff]
    change (7 - g.rk (OrderDual.ofDual u) = 5 ∧ OrderDual.ofDual u ≤ r) ↔
      OrderDual.ofDual u ∈ below g 2 r
    rw [down_iff]
    exact and_congr_left fun _ => by omega
  rw [e] at l
  have w : d g.dual b = 4 := pb.2
  rw [w,n] at l
  change 2*4 + 2*4 = (below g 2 r).card * 2 + 4 at l
  omega

theorem tableK (g : Grading L 7) :
    (polyTable g).K = 4 * ∑ a ∈ level g 3, if P g a then p g a else 0 := by
  unfold Six.Table.K
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P g a
  · have hh : (polyTable g).p a > 3 ∧ (polyTable g).d a = 4 := h
    rw [ite_eq_left hh,ite_eq_left h]
    rfl
  have hh : ¬((polyTable g).p a > 3 ∧ (polyTable g).d a = 4) := h
  rw [ite_eq_right hh,ite_eq_right h]

theorem totalP (he : EulerAbove g) :
    allCells g (numP g) = (polyTable g).K := by
  unfold allCells numP
  simp only [card_filter]
  rw [triple g 2 3 6 (fun _ t _ => if P g t then 1 else 0)]
  rw [tableK]
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  by_cases h : P g t
  · simp [h,marked_four he (level_iff.mp ht) h,p,Nat.mul_comm]
  simp [h]

theorem totalQ (he : EulerAbove g.dual) :
    2 * allCells g (numQ g) = 3*(polyTable g.dual).K := by
  unfold allCells numQ
  simp only [card_filter]
  rw [triple g 2 4 6 (fun _ r _ => if Q g r then 1 else 0)]
  rw [tableK]
  rw [← Nat.mul_assoc, mul_sum, mul_sum, dual_three]
  simp only [sum_const,smul_eq_mul]
  apply sum_congr rfl
  intro b hb
  have rb : g.rk b = 4 := level_iff.mp hb
  have hp : P g.dual b ↔ Q g b := Pdual g b
  simp only [hp,show p g.dual b = q g b from swap_p g b]
  by_cases h : Q g b
  · simp only [ite_eq_left h,mul_one,marked_six he rb h,q_facets g rb]
    ring
  simp [h]
