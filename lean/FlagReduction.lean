import Planar
import Five.Main
import Six.Local.SixCombine

/-! From incidences to flags, and the six-dimensional bound for one group.
The edge figure construction follows the vertex figure in Six/Figures.lean. -/

noncomputable section
open scoped Classical
open Finset Kalai SixFlags.Sweep
namespace Seven

variable {L E : Type} [Lattice L] [BoundedOrder L]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

section
variable {d : ℕ} (g : Grading L d)

/-- Fill a chain one rank at a time, first up to the lower face, then
to the upper face and finally to the top. -/
theorem through {k : ℕ} {x a : L}
    (hx : g.rk x = k+1) (ha : g.rk a = k) (ax : a ≤ x) :
    ∃ f : g.Flag, f.get (k+1) = x ∧ f.get k = a := by
  let goal (i : ℕ) : L := if i ≤ k then a else if i ≤ k+1 then x else ⊤
  have mono (i : ℕ) : goal i ≤ goal (i+1) := by
    unfold goal
    split_ifs <;> first | exact le_top | exact ax | exact le_rfl | omega
  have large (i) (hi : i ≤ d) : i ≤ g.rk (goal i) := by
    unfold goal
    split_ifs <;> first | omega | rw [g.top]; exact hi
  let next (i : ℕ) (b : L) :=
    if h : b < goal (i+1) then (g.step h).choose else b
  let f : ℕ → L := Nat.rec ⊥ next
  have step (i : ℕ) : f (i+1) = next i (f i) := rfl
  have rank (i : ℕ) (hi : i ≤ d) : g.rk (f i) = i ∧ f i ≤ goal i := by
    induction i with
    | zero => exact ⟨g.bot,bot_le⟩
    | succ i ih =>
      obtain ⟨e,l⟩ := ih (by omega)
      have u : f i < goal (i+1) :=
        (l.trans (mono i)).lt_of_ne (fun h => by
          have := large (i+1) hi
          rw [← h,e] at this
          omega)
      rw [step,show next i (f i) = _ from dite_eq_left u]
      exact ⟨(g.step u).choose_spec.2.2.trans (by rw [e]),(g.step u).choose_spec.2.1⟩
  have fm (i : ℕ) (_ : i < d) : f i ≤ f (i+1) := by
    rw [step]
    unfold next
    split
    next h => exact (g.step h).choose_spec.1.le
    next => exact le_rfl
  have hd := hx ▸ g.le_rank x
  have hk : k ≤ d := by omega
  refine ⟨Grading.Flag.ofFun f fm (fun i hi => (rank i hi).1),?_,?_⟩
  · rw [Grading.Flag.ofFun_get hd]
    apply g.eq_rank _ ((rank _ hd).1.trans hx.symm)
    simpa [goal] using (rank _ hd).2
  · rw [Grading.Flag.ofFun_get hk]
    apply g.eq_rank _ ((rank _ hk).1.trans ha.symm)
    simpa [goal] using (rank _ hk).2

variable [Fintype L]

theorem pairsFlags (A B : Finset L) (R : L → L → Prop) {k : ℕ}
    (hA : ∀ x ∈ A, g.rk x = k+1) (hB : ∀ a ∈ B, g.rk a = k)
    (ord : ∀ x a, R x a → a ≤ x) :
    (edgeSet A B R).card ≤ g.flags := by
  let pair (f : g.Flag) := (f.get (k+1), f.get k)
  have sub : edgeSet A B R ⊆ univ.image pair := by
    rintro ⟨x,a⟩ h
    obtain ⟨h,l⟩ := mem_filter.mp h
    obtain ⟨xa,ab⟩ := mem_product.mp h
    obtain ⟨f,hf,he⟩ := through g (hA x xa) (hB a ab) (ord x a l)
    exact mem_image.mpr ⟨f,mem_univ _,Prod.ext hf he⟩
  exact (card_le_card sub).trans ((card_image_le).trans_eq card_univ)
end

variable [Fintype L]

theorem sixCap {g : Grading L 7} (r : g.Realization E)
    (p : SixFlags.PolygonInequality)
    (A B : Finset L) (R : L → L → Prop)
    (hA : ∀ x ∈ A, g.rk x = 3) (hB : ∀ a ∈ B, g.rk a = 2)
    (ord : ∀ x a, R x a → a ≤ x) :
    (edgeSet A B R).card ≤ Six.constant * (Fintype.card L - 1) :=
  (pairsFlags g A B R (k:=2) hA hB ord).trans (SixFlags.linear_of_five p r)

variable {g : Grading L 8} {e : L}

def edgeFigure (he : g.rk e = 2) : Grading (Set.Ici e) 6 where
  rk x := g.rk x.val - 2
  bot := by change g.rk e - 2 = 0; omega
  top := by change g.rk ⊤ - 2 = 6; rw [g.top]
  strict := by
    intro x y l
    have := g.strict (show x.val < y.val from l)
    have := g.strict.monotone (show e ≤ x.val from x.property)
    dsimp
    omega
  step := by
    intro x y l
    obtain ⟨z,xz,zy,rz⟩ := g.step (show x.val < y.val from l)
    have := g.strict.monotone (show e ≤ x.val from x.property)
    exact ⟨⟨z,le_trans x.property xz.le⟩,xz,zy,by dsimp; omega⟩
  diamond := by
    intro x y l d
    have := g.strict.monotone (show e ≤ x.val from x.property)
    obtain ⟨a,b,ne,eq⟩ := g.diamond (show x.val ≤ y.val from l) (by omega)
    have xa : x.val < a := (Set.mem_Ioo.mp (eq.symm ▸ (show a ∈ ({a,b} : Set L) by simp))).1
    have xb : x.val < b := (Set.mem_Ioo.mp (eq.symm ▸ (show b ∈ ({a,b} : Set L) by simp))).1
    refine ⟨⟨a,le_trans x.property xa.le⟩,⟨b,le_trans x.property xb.le⟩,
      fun c => ne (congrArg Subtype.val c),?_⟩
    ext z
    change z.val ∈ Set.Ioo x.val y.val ↔ _
    rw [eq]
    simp [Subtype.ext_iff]

def edgeReal (r : g.Realization E) (he : g.rk e = 2) :
    (edgeFigure he).Realization (E ⧸ plane r e) where
  vec x := (plane r e).mkQ (r.vec x.val)
  form y := (plane r e).liftQ (r.form y.val) (plane_zero r y.property)
  nn x y := r.nn x.val y.val
  zero x y := r.zero x.val y.val
  dim := by
    have h := (plane r e).finrank_quotient_add_finrank
    rw [plane_rank,he,r.dim] at h
    omega

theorem figureEdges (he : g.rk e = 2) :
    SixFlags.countRank (edgeFigure he) 2 = ((layer g 4).filter (e ≤ ·)).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    have h : g.rk x.val - 2 = 2 := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_layer.mpr (by omega),x.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro x hx
  obtain ⟨h,l⟩ := mem_filter.mp hx
  refine ⟨⟨x,l⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  change g.rk x - 2 = 2
  rw [mem_layer.mp h]

/-- Delete ranks zero and one from a flag through e. -/
def tailFlag (he : g.rk e = 2) (C : g.Flag) (h : C.get 2 = e) :
    (edgeFigure he).Flag :=
  Grading.Flag.ofFun
    (fun n => ⟨C.get (n+2),show e ≤ C.get (n+2) by rw [← h]; exact C.mono (by omega)⟩)
    (fun n _ => C.mono (by omega : n+2 ≤ n+1+2))
    (fun n hn => by
      change g.rk (C.get (n+2)) - 2 = n
      rw [C.rank (by omega : n+2 ≤ 8),Nat.add_sub_cancel])

theorem throughEdge (he : g.rk e = 2) :
    (univ.filter (fun C : g.Flag => C.get 2 = e)).card ≤ 2 * (edgeFigure he).flags := by
  conv_rhs => rw [← endsCount he,Grading.flags,← card_univ,← card_product]
  apply card_le_card_of_injOn
    (fun C => (C.get 1, if h : C.get 2 = e then tailFlag he C h else Classical.arbitrary _))
  · intro C hC
    apply mem_product.mpr
    refine ⟨mem_under.mpr ⟨C.rank (by decide),?_⟩,mem_univ _⟩
    change C.get 1 ≤ e
    rw [← (mem_filter.mp hC).2]
    exact C.mono (by decide)
  intro C hC D hD h
  have c := (mem_filter.mp hC).2
  have d := (mem_filter.mp hD).2
  simp only [dite_eq_left c,dite_eq_left d,Prod.mk.injEq] at h
  apply Grading.Flag.ext
  intro i hi
  match i with
  | 0 => simp
  | 1 => exact h.1
  | n+2 =>
    have hh := congrArg (fun Z : (edgeFigure he).Flag => (Z.get n).val) h.2
    simp only [tailFlag,Grading.Flag.ofFun_get (by omega : n ≤ 6)] at hh
    exact hh

/-- The flag reduction for rank eight via the five-dimensional edge figures. -/
theorem flagReduction (r : g.Realization E) (p : SixFlags.PolygonInequality)
    (three : ∀ T ∈ layer g 4, (under g 2 T).card ≤ 3*(under g 3 T).card) :
    g.flags ≤ 10368 * ∑ T ∈ layer g 4, (under g 3 T).card := by
  have throughEach (e) (h : e ∈ layer g 2) :
      (univ.filter (fun C : g.Flag => C.get 2 = e)).card ≤
        3456*((layer g 4).filter (e ≤ ·)).card := by
    have he := mem_layer.mp h
    have u := throughEdge he
    have v : (edgeFigure he).flags ≤ 432 * SixFlags.countRank (edgeFigure he) 3 :=
      Barany.polygon_bound (edgeReal r he)
    have w := p (edgeReal r he)
    rw [figureEdges] at w
    omega
  have fibers := sum_card_fiberwise_eq_card_filter univ (layer g 2)
    (fun C : g.Flag => C.get 2)
  rw [filter_true_of_mem (fun C _ => mem_layer.mpr (C.rank (by decide))),card_univ] at fibers
  have t := sum_le_sum throughEach
  rw [fibers,← mul_sum,Barany.transpose (layer g 2) (layer g 4) (· ≤ ·)] at t
  have h := sum_le_sum three
  rw [← mul_sum] at h
  change g.flags ≤ 3456 * ∑ T ∈ layer g 4, (under g 2 T).card at t
  omega

end Seven
