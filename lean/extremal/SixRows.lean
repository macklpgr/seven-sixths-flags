import extremal.SixTree
import Six.Pressure

/-! Long-polygon and marked-polygon estimates for actual rank-seven
realizations. The table uses the primal rank-three faces as rows. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
open Barany (mids mid_iff)
namespace SixFlags

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def d (g : Grading L 7) (a : L) := (above g 4 a).card
def vertices (g : Grading L 7) (b : L) := (below g 1 b).card

def polyTable (g : Grading L 7) : Six.Table L where
  faces := level g 3
  p := p g
  d := d g
  z a := ∑ b ∈ above g 4 a, (q g b - 3)
  H := ∑ b ∈ level g 4, vertices g b
  bad := ∑ b ∈ level g 4, if q g b > 3 then vertices g b else 0

@[simp] theorem level_iff {a : L} {k : ℕ} : a ∈ level g k ↔ g.rk a = k := by
  simp [level]

/-- A polygon has equally many vertices and edges, by counting
the intermediate rank-one / rank-two pairs in both directions. -/
theorem polygon_vertices (g : Grading L 7) (a : L) (ha : g.rk a = 3) :
    vertices g a = p g a := by
  have first (v) (hv : v ∈ below g 1 a) :
      ((below g 2 a).filter (fun e => v ≤ e)).card = 2 := by
    obtain ⟨rv,va⟩ := down_iff.mp hv
    have m : (below g 2 a).filter (fun e => v ≤ e) = mids v a := by
      ext e
      simp only [mem_filter,down_iff,mid_iff]
      constructor
      · rintro ⟨⟨re,ea⟩,ve⟩
        exact ⟨ve.lt_of_ne (fun h => by rw [h] at rv; omega),
          ea.lt_of_ne (fun h => by rw [h] at re; omega)⟩
      · rintro ⟨ve,ea⟩
        have := g.strict ve
        have := g.strict ea
        exact ⟨⟨by omega,ea.le⟩,ve.le⟩
    rw [m,mid_count (g:=g) va (by omega)]
  have second (e) (he : e ∈ below g 2 a) :
      ((below g 1 a).filter (fun v => v ≤ e)).card = 2 := by
    obtain ⟨re,ea⟩ := down_iff.mp he
    have rb := g.bot
    have m : (below g 1 a).filter (fun v => v ≤ e) = mids ⊥ e := by
      ext v
      simp only [mem_filter,down_iff,mid_iff]
      constructor
      · rintro ⟨⟨rv,_⟩,ve⟩
        exact ⟨bot_lt_iff_ne_bot.mpr (fun h => by rw [h] at rv; omega),
          ve.lt_of_ne (fun h => by rw [h] at rv; omega)⟩
      · rintro ⟨bv,ve⟩
        have := g.strict bv
        have := g.strict ve
        exact ⟨⟨by omega,ve.le.trans ea⟩,ve.le⟩
    rw [m,mid_count (g:=g) bot_le (by omega)]
  have h : (below g 1 a).card * 2 = (below g 2 a).card * 2 := by
    rw [← sum_const_nat first,← sum_const_nat second]
    simp only [card_filter]
    rw [sum_comm]
  unfold vertices p
  omega

/-- A facet polygon of a three-polytope has at most one fewer side
than the number of facets. Here the assertion is in the polar link. -/
theorem q_lt_d {a b : L} (hab : (a,b) ∈ pairs g) : q g b < d g a := by
  obtain ⟨ra,rb,ab⟩ := pair_iff.mp hab
  have f (c) (hc : c ∈ above g 5 b) : ∃ x ∈ mids a c, x ≠ b := by
    obtain ⟨rc,bc⟩ := up_iff.mp hc
    obtain ⟨x,y,ne,e⟩ := card_eq_two.mp (mid_count (g:=g) (ab.trans bc) (by omega))
    by_cases h : x = b
    · exact ⟨y,by rw [e]; simp,h ▸ ne.symm⟩
    exact ⟨x,by rw [e]; simp,h⟩
  choose x mem ne using f
  have j (c) (hc : c ∈ above g 5 b) : x c hc ⊔ b = c := by
    obtain ⟨rc,bc⟩ := up_iff.mp hc
    exact mid_join (g:=g) (mem c hc) (mid_iff.mpr
      ⟨ab.lt_of_ne (fun e => by rw [e] at ra; omega),
      bc.lt_of_ne (fun e => by rw [e] at rb; omega)⟩) (ne c hc) (by omega)
  have e : (above g 5 b).card ≤ ((above g 4 a).erase b).card := by
    apply card_le_card_of_injOn (fun c => if hc : c ∈ above g 5 b then x c hc else b)
    · intro c hc
      change c ∈ above g 5 b at hc
      simp only [dite_eq_left hc]
      refine mem_erase.mpr ⟨ne c hc,up_iff.mpr ⟨?_,(mid_iff.mp (mem c hc)).1.le⟩⟩
      have rc := (up_iff.mp hc).1
      have := mid_rank (g:=g) (mem c hc) (by omega)
      omega
    · intro c hc y hy he
      change c ∈ above g 5 b at hc
      change y ∈ above g 5 b at hy
      simp only [dite_eq_left hc,dite_eq_left hy] at he
      exact (j c hc).symm.trans ((congrArg (fun t => t ⊔ b) he).trans (j y hy))
  exact e.trans_lt (card_erase_lt_of_mem (up_iff.mpr ⟨rb,ab⟩))

theorem tree_primal (r : g.Realization E) (b : L) (hb : g.rk b = 4)
    (t : Finset L) (ht : t ⊆ below g 3 b) :
    ∑ v ∈ below g 1 b, ((t.filter (fun a => v ≤ a)).card - 1) ≤ 6*t.card := by
  have ax : above g.dual 4 (OrderDual.toDual b) = (below g 3 b : Finset L) := by
    ext i
    rw [up_iff]
    change (7 - g.rk (OrderDual.ofDual i) = 4 ∧ OrderDual.ofDual i ≤ b) ↔
      OrderDual.ofDual i ∈ below g 3 b
    rw [down_iff]
    exact and_congr_left (fun _ => by omega)
  have av : above g.dual 6 (OrderDual.toDual b) = (below g 1 b : Finset L) := by
    ext i
    rw [up_iff]
    change (7 - g.rk (OrderDual.ofDual i) = 6 ∧ OrderDual.ofDual i ≤ b) ↔
      OrderDual.ofDual i ∈ below g 1 b
    rw [down_iff]
    exact and_congr_left (fun _ => by omega)
  have rb : g.dual.rk (OrderDual.toDual b) = 3 := by
    change 7 - g.rk b = 3
    omega
  have w := tree_bound r.dual _ rb t (by rw [ax]; exact ht)
  rw [av] at w
  exact w

/-- Multiplicity estimate for any set of polygons in an actual three-face. -/
theorem polygon_sum (r : g.Realization E) (b : L) (hb : g.rk b = 4)
    (t : Finset L) (ht : t ⊆ below g 3 b) :
    ∑ a ∈ t, p g a ≤ vertices g b + 6*t.card := by
  have e (a) (ha : a ∈ t) :
      p g a = ((below g 1 b).filter (fun v => v ≤ a)).card := by
    obtain ⟨ra,ab⟩ := down_iff.mp (ht ha)
    rw [← polygon_vertices g a ra]
    apply congrArg Finset.card
    ext v
    simp only [mem_filter,down_iff]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans ab⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  calc
    _ = ∑ a ∈ t, ((below g 1 b).filter (fun v => v ≤ a)).card := sum_congr rfl e
    _ = ∑ v ∈ below g 1 b, (t.filter (fun a => v ≤ a)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ v ∈ below g 1 b, (1 + ((t.filter (fun a => v ≤ a)).card - 1)) := by
      exact sum_le_sum fun _ _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one]
      exact Nat.add_le_add_left (tree_primal r b hb t ht) _

theorem penalty (r : g.Realization E) (b : L) (hb : g.rk b = 4) :
    ∑ a ∈ below g 3 b, (p g a - 6) ≤ vertices g b := by
  let U := (below g 3 b).filter (fun a => 6 < p g a)
  have a := polygon_sum r b hb U (filter_subset _ _)
  have e : ∑ i ∈ U, p g i = ∑ i ∈ U, ((p g i - 6) + 6) := by
    apply sum_congr rfl
    intro i hi
    exact (Nat.sub_add_cancel (mem_filter.mp hi).2.le).symm
  rw [e,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 6] at a
  have u : ∑ i ∈ U, (p g i - 6) = ∑ i ∈ below g 3 b, (p g i - 6) := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> omega
  rw [u] at a
  omega

theorem count_by_rows (g : Grading L 7) (w : L → ℕ) :
    ∑ a ∈ level g 3, w a * d g a =
      ∑ b ∈ level g 4, ∑ a ∈ below g 3 b, w a := by
  have eq (a) : w a * d g a = ∑ b ∈ level g 4, if a ≤ b then w a else 0 := by
    have e : (level g 4).filter (fun b => a ≤ b) = above g 4 a := by
      ext i; simp
    rw [← sum_filter,e,sum_const,smul_eq_mul,Nat.mul_comm]
    rfl
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have e : (level g 3).filter (fun a => a ≤ b) = below g 3 b := by
    ext i; simp
  rw [← sum_filter,e]

def charge (g : Grading L 7) (a : L) :=
  if d g a = 4 then 5 * (p g a - 6) else 4 * (p g a - 6)

private theorem price_sum (g : Grading L 7) :
    (∑ a ∈ level g 3, Six.Table.price (p g a) (d g a)) =
      ∑ b ∈ level g 4, ∑ a ∈ below g 3 b, charge g a := by
  rw [← count_by_rows]
  apply sum_congr rfl
  intro a _
  unfold Six.Table.price charge
  split <;> rw [Nat.mul_assoc]

private theorem price_row (r : g.Realization E) (b : L) (hb : g.rk b = 4) :
    (∑ a ∈ below g 3 b, charge g a) + (if q g b > 3 then vertices g b else 0) ≤
      5 * vertices g b := by
  have v := penalty r b hb
  split
  next hq =>
    have w : (∑ a ∈ below g 3 b, charge g a) = 4 * ∑ a ∈ below g 3 b, (p g a - 6) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      obtain ⟨ra,ab⟩ := down_iff.mp ha
      have := q_lt_d (g:=g) (pair_iff.mpr ⟨ra,hb,ab⟩)
      rw [charge,ite_eq_right (by omega)]
    rw [w]
    omega
  next =>
    rw [Nat.add_zero]
    have w : (∑ a ∈ below g 3 b, charge g a) ≤ 5 * ∑ a ∈ below g 3 b, (p g a - 6) := by
      rw [mul_sum]
      exact sum_le_sum fun a _ => by unfold charge; split <;> omega
    omega

/-- The long-polygon field of Six.Table.Laws for the geometric table. -/
theorem table_long (r : g.Realization E) :
    (∑ a ∈ (polyTable g).faces, Six.Table.price ((polyTable g).p a) ((polyTable g).d a)) +
      (polyTable g).bad ≤ 5 * (polyTable g).H := by
  simp only [polyTable,price_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum (fun b hb => price_row r b (level_iff.mp hb))

private theorem mark_row (r : g.Realization E) (b : L) (hb : g.rk b = 4) :
    (∑ a ∈ below g 3 b, if p g a > 3 then p g a else 0) ≤
      vertices g b + 6 * ∑ a ∈ below g 3 b, if p g a > 3 then 1 else 0 := by
  rw [← sum_filter,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
  exact polygon_sum r b hb _ (filter_subset _ _)

/-- The marked-polygon field of Six.Table.Laws for the geometric table. -/
theorem table_marked (r : g.Realization E) :
    (∑ a ∈ (polyTable g).faces, if (polyTable g).p a > 3 then
      (polyTable g).p a * (polyTable g).d a else 0) ≤
      (polyTable g).H + 6*(polyTable g).D := by
  have l := count_by_rows g (fun a => if p g a > 3 then p g a else 0)
  have u := count_by_rows g (fun a => if p g a > 3 then 1 else 0)
  simp only [ite_mul,zero_mul,one_mul] at l u
  simp only [Six.Table.D,polyTable]
  erw [l,u,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun b hb => mark_row r b (level_iff.mp hb))

theorem table_incidence (g : Grading L 7) :
    ∑ a ∈ (polyTable g).faces, (polyTable g).d a = f23 g := by
  have row (a) (ha : a ∈ level g 3) :
      ((pairs g).filter (fun z => z.1 = a)).card = d g a := by
    apply card_bij (fun z _ => z.2)
    · rintro ⟨x,b⟩ h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨_,rb,xb⟩ := pair_iff.mp h
      exact up_iff.mpr ⟨rb,e ▸ xb⟩
    · intro z hz y hy e
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm) e
    intro b hb
    obtain ⟨rb,ab⟩ := up_iff.mp hb
    exact ⟨(a,b),mem_filter.mpr ⟨pair_iff.mpr ⟨level_iff.mp ha,rb,ab⟩,rfl⟩,rfl⟩
  have t := sum_card_fiberwise_eq_card_filter (pairs g) (level g 3) Prod.fst
  have incl : ∀ z ∈ pairs g, z.1 ∈ level g 3 := fun _ hz =>
    level_iff.mpr (pair_iff.mp hz).1
  rw [filter_true_of_mem incl,sum_congr rfl row] at t
  exact t


/-- Every interval of rank three has at least three atoms. -/
theorem three_up (g : Grading L 7) {a b : L} (ab : a ≤ b) (h : g.rk b = g.rk a + 3) :
    3 ≤ ((above g (g.rk a + 1) a).filter (fun x => x ≤ b)).card := by
  have l := ab.lt_of_ne (fun e => by rw [e] at h; omega)
  obtain ⟨w,aw,wb,rw'⟩ := g.backStep l
  have ma : (mids a w).card = 2 := mid_count (g:=g) aw (by omega)
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp ma
  have mx : x ∈ mids a w := by rw [e]; simp
  have my : y ∈ mids a w := by rw [e]; simp
  obtain ⟨ax,xw⟩ := mid_iff.mp mx
  obtain ⟨ay,yw⟩ := mid_iff.mp my
  have rx := mid_rank (g:=g) mx (by omega)
  have ry := mid_rank (g:=g) my (by omega)
  obtain ⟨u,mu,uw⟩ : ∃ u ∈ mids x b, u ≠ w := by
    obtain ⟨u,v,n,d⟩ := card_eq_two.mp (mid_count (g:=g) (xw.trans wb).le (by omega))
    by_cases z : u = w
    · exact ⟨v,by rw [d]; simp,z ▸ n.symm⟩
    exact ⟨u,by rw [d]; simp,z⟩
  have ru := mid_rank (g:=g) mu (by omega)
  obtain ⟨xu,ub⟩ := mid_iff.mp mu
  obtain ⟨z,mz,zx⟩ : ∃ z ∈ mids a u, z ≠ x := by
    obtain ⟨p,q,n,d⟩ := card_eq_two.mp (mid_count (g:=g) (ax.trans xu).le (by omega))
    by_cases t : p = x
    · exact ⟨q,by rw [d]; simp,t ▸ n.symm⟩
    exact ⟨p,by rw [d]; simp,t⟩
  have rz := mid_rank (g:=g) mz (by omega)
  obtain ⟨az,zu⟩ := mid_iff.mp mz
  have yz : y ≠ z := by
    intro e
    have j := mid_join (g:=g) mx my ne (by omega)
    have t : x ⊔ y ≤ u := sup_le xu.le (e.le.trans zu.le)
    rw [j] at t
    exact uw (g.eq_rank t (by omega)).symm
  exact two_lt_card.mpr ⟨x,mem_filter.mpr ⟨up_iff.mpr ⟨rx,ax.le⟩,(xw.trans wb).le⟩,
    y,mem_filter.mpr ⟨up_iff.mpr ⟨ry,ay.le⟩,(yw.trans wb).le⟩,
    z,mem_filter.mpr ⟨up_iff.mpr ⟨rz,az.le⟩,(zu.trans ub).le⟩,ne,zx.symm,yz⟩

theorem p_three (g : Grading L 7) {a : L} (ha : g.rk a = 3) : 3 ≤ p g a := by
  have t := three_up g (show ⊥ ≤ a from bot_le) (by rw [g.bot,ha])
  rw [g.bot] at t
  rw [← polygon_vertices g a ha]
  have e : (above g 1 ⊥).filter (fun x => x ≤ a) = below g 1 a := by ext; simp
  unfold vertices
  rw [← e]
  exact t

theorem q_three (g : Grading L 7) {b : L} (hb : g.rk b = 4) : 3 ≤ q g b := by
  have t := three_up g (show b ≤ ⊤ from le_top) (by rw [g.top,hb])
  simpa only [hb,le_top,filter_true,q] using t

theorem d_four (g : Grading L 7) {a : L} (ha : g.rk a = 3) : 4 ≤ d g a := by
  have l := (le_top : a ≤ ⊤).lt_of_ne (fun e => by rw [e,g.top] at ha; omega)
  obtain ⟨b,ab,_,rb⟩ := g.step l
  have rb' : g.rk b = 4 := by omega
  have := q_three g rb'
  have := q_lt_d (g:=g) (pair_iff.mpr ⟨ha,rb',ab.le⟩)
  omega

/-- Three-dimensional Euler relations on the two families of intervals. -/
def EulerBelow (g : Grading L 7) : Prop := ∀ b ∈ level g 4,
  2*vertices g b + 2*(below g 3 b).card = (∑ a ∈ below g 3 b, p g a) + 4

def EulerAbove (g : Grading L 7) : Prop := ∀ a ∈ level g 3,
  2*(above g 6 a).card + 2*d g a = (∑ b ∈ above g 4 a, q g b) + 4

theorem q_facets (g : Grading L 7) {b : L} (hb : g.rk b = 4) :
    (above g 6 b).card = q g b := by
  have eq (k : ℕ) (hk : k ≤ 6) :
      below g.dual (7-k) (OrderDual.toDual b) = (above g k b : Finset L) := by
    ext i
    rw [down_iff]
    change (7 - g.rk (OrderDual.ofDual i) = 7-k ∧ b ≤ OrderDual.ofDual i) ↔
      OrderDual.ofDual i ∈ above g k b
    rw [up_iff]
    exact and_congr_left (fun _ => by omega)
  have w := polygon_vertices g.dual (OrderDual.toDual b) (by change 7-g.rk b = 3; omega)
  unfold vertices p at w
  rw [show 1 = 7-6 by decide,eq 6 (by decide),show 2=7-5 by decide,eq 5 (by decide)] at w
  exact w

theorem link_sides (g : Grading L 7) {a : L} (ha : g.rk a = 3) :
    3*(above g 6 a).card ≤ ∑ b ∈ above g 4 a, q g b := by
  have e (b) (hb : b ∈ above g 4 a) :
      ((above g 6 a).filter (fun c => b ≤ c)).card = q g b := by
    obtain ⟨rb,ab⟩ := up_iff.mp hb
    rw [← q_facets g rb]
    apply congrArg Finset.card
    ext c
    simp only [mem_filter,up_iff]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,ab.trans t.2⟩,t.2⟩⟩
  calc
    _ = ∑ _c ∈ above g 6 a, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ above g 6 a, ((above g 4 a).filter (fun b => b ≤ c)).card := by
      apply sum_le_sum
      intro c hc
      obtain ⟨rc,ac⟩ := up_iff.mp hc
      have w := three_up g ac (by omega)
      rw [ha] at w
      exact w
    _ = ∑ b ∈ above g 4 a, ((above g 6 a).filter (fun c => b ≤ c)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = _ := sum_congr rfl e

theorem table_rows (he : EulerAbove g) :
    ∀ a ∈ (polyTable g).faces,
      3 ≤ (polyTable g).p a ∧ 4 ≤ (polyTable g).d a ∧
      (polyTable g).z a + 12 ≤ 3*(polyTable g).d a := by
  intro a ha
  have ra := level_iff.mp (show a ∈ level g 3 from ha)
  refine ⟨p_three g ra,d_four g ra,?_⟩
  have z : (∑ b ∈ above g 4 a, q g b) = (polyTable g).z a + 3*d g a := by
    calc
      _ = ∑ b ∈ above g 4 a, ((q g b - 3) + 3) := by
        apply sum_congr rfl
        intro b hb
        exact (Nat.sub_add_cancel (q_three g (up_iff.mp hb).1)).symm
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 3]; rfl
  have w := he a ha
  have v := link_sides g ra
  change (polyTable g).z a + 12 ≤ 3*d g a
  omega

theorem table_euler (he : EulerBelow g) :
    2*(polyTable g).H + 2*f23 g = (polyTable g).A + 4*(level g 4).card := by
  have h := sum_congr (s₁:=level g 4) rfl he
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at h
  have i := count_by_rows g (fun _ => 1)
  simp only [one_mul,sum_const,smul_eq_mul,mul_one] at i
  have c := table_incidence g
  change (∑ a ∈ level g 3, d g a) = f23 g at c
  have j := count_by_rows g (p g)
  change 2*(∑ b ∈ level g 4, vertices g b) + 2*f23 g =
    (∑ a ∈ level g 3, p g a * d g a) + 4*(level g 4).card
  rw [← c,i,j]
  rw [Nat.mul_comm 4]
  exact h

theorem level_count (g : Grading L 7) {k : ℕ} (hk : 0 < k) :
    (level g k).card ≤ Fintype.card L - 1 := by
  have sub : level g k ⊆ (univ : Finset L).erase ⊥ := by
    intro i hi
    have ri := level_iff.mp hi
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro h
    rw [h,g.bot] at ri
    omega
  simpa using card_le_card sub

theorem table_count (g : Grading L 7) :
    (polyTable g).faces.card ≤ Fintype.card L - 1 := level_count g (by decide : 0 < 3)

theorem table_euler_bounds (he : EulerBelow g) {N : ℕ} (hn : Fintype.card L - 1 ≤ N) :
    (polyTable g).A ≤ 2*(polyTable g).H + 2*f23 g ∧
    2*(polyTable g).H + 2*f23 g ≤ (polyTable g).A + 4*N := by
  have n := (level_count g (show 0 < 4 by decide)).trans hn
  have e := table_euler he
  omega

theorem dual_incidence (g : Grading L 7) : f23 g.dual = f23 g := by
  have h := swap_sum g (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  exact h.symm

theorem dual_bad (g : Grading L 7) :
    (polyTable g.dual).bad = ∑ a ∈ level g 3, if p g a > 3 then (above g 6 a).card else 0 := by
  have e : level g.dual 4 = (level g 3 : Finset L) := by
    ext i
    rw [level_iff]
    change 7 - g.rk (OrderDual.ofDual i) = 4 ↔ OrderDual.ofDual i ∈ level g 3
    rw [level_iff]
    omega
  simp only [polyTable,e]
  apply sum_congr rfl
  intro i _
  change (if q g.dual (OrderDual.toDual (OrderDual.ofDual i)) > 3 then _ else 0) = _
  rw [swap_q]
  apply if_congr Iff.rfl _ rfl
  · unfold vertices
    apply congrArg Finset.card
    ext j
    rw [down_iff]
    change (7 - g.rk (OrderDual.ofDual j) = 1 ∧ OrderDual.ofDual i ≤ OrderDual.ofDual j) ↔
      OrderDual.ofDual j ∈ above g 6 (OrderDual.ofDual i)
    rw [up_iff]
    exact and_congr_left (fun _ => by omega)

theorem table_simple (he : EulerAbove g) :
    (polyTable g).D ≤ 2*(polyTable g.dual).bad := by
  rw [dual_bad,mul_sum]
  apply sum_le_sum
  intro a ha
  change (if p g a > 3 then d g a else 0) ≤ _
  split
  · have l : 3*d g a ≤ ∑ b ∈ above g 4 a, q g b := by
      have m := sum_le_sum (s:=above g 4 a) (fun b hb => q_three g (up_iff.mp hb).1)
      rw [sum_const,smul_eq_mul,Nat.mul_comm] at m
      exact m
    have := he a ha
    omega
  omega
end SixFlags
