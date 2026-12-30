import Six.Local.SixDefs
import Mathlib.Tactic.IntervalCases
/-! Incidences of three-dimensional face intervals in rank seven. -/
noncomputable section
open scoped Classical
open Finset Kalai
namespace SixFlags.Local
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
  {a b c e h t r z x y : L} {i j : ℕ}

lemma two (h : a ≤ b) (ha : g.rk a + 1 = i) (hb : g.rk b = i+1) :
    (slice g a i b).card = 2 := by
  have s : slice g a i b = Barany.mids a b := by
    ext x
    rw [mem, Barany.mid_iff]
    constructor
    · rintro ⟨hx,ax,xb⟩
      exact ⟨ax.lt_of_ne (fun u => by rw [u] at ha; omega),
        xb.lt_of_ne (fun u => by rw [u] at hx; omega)⟩
    · rintro ⟨ax,xb⟩
      have := g.strict ax
      have := g.strict xb
      exact ⟨by omega,ax.le,xb.le⟩
  rw [s]
  exact mid_count (g:=g) h (by omega)

lemma three (h : a ≤ b) (ha : g.rk a + 1 = i) (hb : g.rk b = i+2) :
    3 ≤ (slice g a i b).card := by
  have l := three_up g h (by omega)
  rw [ha] at l
  have e : (above g i a).filter (· ≤ b) = slice g a i b := by
    ext x; simp [and_assoc]
  rw [e] at l
  exact l

lemma otherOfTwo {α : Type} {s : Finset α} (h : s.card = 2) (x : α) :
    ∃ y ∈ s, y ≠ x := by
  obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card (s:={x}) (t:=s) (by simp [h])
  exact ⟨y,hy,by simpa using ne⟩

lemma other (h : a ≤ b) (ha : g.rk a + 1 = i) (hb : g.rk b = i+1)
    (x : L) : ∃ y ∈ slice g a i b, y ≠ x :=
  otherOfTwo (two h ha hb) x

lemma eqTwo {α : Type} {s : Finset α} (h : s.card = 2) {x y : α} (hx : x ∈ s)
    (hy : y ∈ s) (ne : x ≠ y) : s = {x,y} := by
  symm
  exact eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hy]) (by simp [h,ne])

lemma eqThree {α : Type} {s : Finset α} (h : s.card = 3) {x y z : α} (hx : x ∈ s)
    (hy : y ∈ s) (hz : z ∈ s) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    s = {x,y,z} := by
  symm
  exact eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hy,hz])
    (by simp [h,xy,xz,yz,card_insert_of_notMem])

lemma upFilter (ax : a ≤ x) :
    (slice g a i b).filter (x ≤ ·) = slice g x i b := by
  ext y
  simp only [mem_filter,mem]
  exact ⟨fun k => ⟨k.1.1,k.2,k.1.2.2⟩,fun k => ⟨⟨k.1,ax.trans k.2.1,k.2.2⟩,k.2.1⟩⟩

lemma downFilter (yb : y ≤ b) :
    (slice g a i b).filter (· ≤ y) = slice g a i y := by
  ext x
  simp only [mem_filter,mem]
  exact ⟨fun k => ⟨k.1.1,k.1.2.1,k.2⟩,fun k => ⟨⟨k.1,k.2.1,k.2.2.trans yb⟩,k.2.2⟩⟩

omit [Lattice L] [BoundedOrder L] [Fintype L] in
lemma flip (s u : Finset L) (f : L → L → Prop) :
    (∑ x ∈ s, (u.filter (f x)).card) = ∑ y ∈ u, (s.filter (fun x => f x y)).card := by
  simp only [card_filter]; rw [sum_comm]

lemma countPairs (g : Grading L 7) (a b : L) (i j : ℕ) :
    (∑ x ∈ slice g a i b, (slice g x j b).card) =
    ∑ y ∈ slice g a j b, (slice g a i y).card := by
  refine Eq.trans ?_ ((flip (slice g a i b) (slice g a j b) (· ≤ ·)).trans ?_)
  · exact sum_congr rfl fun x hx => by rw [upFilter (mem.mp hx).2.1]
  · exact sum_congr rfl fun y hy => by rw [downFilter (mem.mp hy).2.2]

lemma polygon (ha : g.rk a + 1 = i) (hb : g.rk b = i+2) :
    (slice g a i b).card = (slice g a (i+1) b).card := by
  have h (x) (hx : x ∈ slice g a i b) : (slice g x (i+1) b).card = 2 :=
    two (mem.mp hx).2.2 (by rw [(mem.mp hx).1]) hb
  have k (y) (hy : y ∈ slice g a (i+1) b) : (slice g a i y).card = 2 :=
    two (mem.mp hy).2.1 ha (mem.mp hy).1
  have e := countPairs g a b i (i+1)
  rw [sum_const_nat h,sum_const_nat k] at e
  omega

lemma dual (e : i+j=7) :
    slice g.dual (OrderDual.toDual b) j (OrderDual.toDual a) = (slice g a i b : Finset L) := by
  ext x
  rw [mem]
  change (7 - g.rk (OrderDual.ofDual x) = j ∧ OrderDual.ofDual x ≤ b ∧ a ≤ OrderDual.ofDual x) ↔
    OrderDual.ofDual x ∈ slice g a i b
  rw [mem]
  have := g.le_rank (OrderDual.ofDual x)
  exact and_congr (by omega) and_comm

lemma never (ht : g.rk t = 3) (hr : g.rk r = 4) (h : t ≤ r) (a : P g t) : ¬Q g r := by
  intro b
  have := q_lt_d (g:=g) (a:=t) (b:=r) (pair_iff.mpr ⟨ht,hr,h⟩)
  have := a.2
  have := b.1
  omega

lemma Pdual (g : Grading L 7) (x : L) : P g.dual (OrderDual.toDual x) ↔ Q g x := by
  have a : below g.dual 2 (OrderDual.toDual x) = (above g 5 x : Finset L) := by
    ext i
    rw [down_iff]
    change (7 - g.rk (OrderDual.ofDual i) = 2 ∧ x ≤ OrderDual.ofDual i) ↔
      OrderDual.ofDual i ∈ above g 5 x
    rw [up_iff]
    exact and_congr (by omega) Iff.rfl
  have b : above g.dual 4 (OrderDual.toDual x) = (below g 3 x : Finset L) := by
    ext i
    rw [up_iff]
    change (7 - g.rk (OrderDual.ofDual i) = 4 ∧ OrderDual.ofDual i ≤ x) ↔
      OrderDual.ofDual i ∈ below g 3 x
    rw [down_iff]
    exact and_congr (by omega) Iff.rfl
  unfold P Q p d q
  rw [a,b]; rfl

lemma Qdual (g : Grading L 7) (x : L) : Q g.dual (OrderDual.toDual x) ↔ P g x := by
  have b : below g.dual 3 (OrderDual.toDual x) = (above g 4 x : Finset L) := by
    ext i
    rw [down_iff]
    change (7 - g.rk (OrderDual.ofDual i) = 3 ∧ x ≤ OrderDual.ofDual i) ↔
      OrderDual.ofDual i ∈ above g 4 x
    rw [up_iff]
    exact and_congr (by omega) Iff.rfl
  unfold Q P d
  rw [swap_q,b]; rfl

/-- A marked vertex of a cell has exactly three neighbors. -/
lemma simple (rt : g.rk t = 3) (rh : g.rk h = 6) (th : t ≤ h)
    (a : P g t) : (slice g t 4 h).card = 3 := by
  have ht : h ≠ ⊤ := fun u => by rw [u,g.top] at rh; omega
  obtain ⟨r,tr,_,rr,n⟩ := g.escape th (show t ≤ ⊤ from le_top) (fun u => ht (top_le_iff.mp u))
  have lt : slice g t 4 h ⊂ above g 4 t := by
    refine ⟨fun y hy => up_iff.mpr ⟨(mem.mp hy).1,(mem.mp hy).2.1⟩,?_⟩
    intro s
    exact n (mem.mp (s (show r ∈ above g 4 t from up_iff.mpr ⟨by omega,tr.le⟩))).2.2
  have := card_lt_card lt
  have := three th (g:=g) (i:=4) (by omega) rh
  have v : (above g 4 t).card = 4 := a.2
  omega

end SixFlags.Local
