import Six.Exact
import extremal.TotalCost
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {g : Grading L 7}

  {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {v : L}

open Sweep
def figure (hv : g.rk v = 1) : Grading (Set.Ici v) 6 where
  rk x := g.rk x.val - 1
  bot := by change g.rk v - 1 = 0; omega
  top := by change g.rk ⊤ - 1 = 6; rw [g.top]
  strict := by
    intro x y l
    have a := g.strict (show x.val < y.val from l)
    have b := g.strict.monotone (show v ≤ x.val from x.property)
    dsimp
    omega
  step := by
    intro x y l
    obtain ⟨z,xz,zy,rz⟩ := g.step (show x.val < y.val from l)
    have b := g.strict.monotone (show v ≤ x.val from x.property)
    exact ⟨⟨z,le_trans x.property xz.le⟩,xz,zy,by dsimp; omega⟩
  diamond := by
    intro x y l d
    have b := g.strict.monotone (show v ≤ x.val from x.property)
    obtain ⟨a,b,ne,eq⟩ := g.diamond (show x.val ≤ y.val from l) (by omega)
    have xa : x.val < a := (Set.mem_Ioo.mp (eq.symm ▸ (show a ∈ ({a,b} : Set L) by simp))).1
    have xb : x.val < b := (Set.mem_Ioo.mp (eq.symm ▸ (show b ∈ ({a,b} : Set L) by simp))).1
    refine ⟨⟨a,le_trans x.property xa.le⟩,⟨b,le_trans x.property xb.le⟩,
      fun c => ne (congrArg Subtype.val c),?_⟩
    ext z
    change z.val ∈ Set.Ioo x.val y.val ↔ _
    rw [eq]
    simp [Subtype.ext_iff]

def figureReal (r : g.Realization E) (hv : g.rk v = 1) :
    (figure hv).Realization (E ⧸ plane r v) where
  vec x := (plane r v).mkQ (r.vec x.val)
  form y := (plane r v).liftQ (r.form y.val) (plane_zero r y.property)
  nn x y := r.nn x.val y.val
  zero x y := r.zero x.val y.val
  dim := by
    have a := (plane r v).finrank_quotient_add_finrank
    rw [plane_rank,hv,r.dim] at a
    omega

def countRank {M : Type} [Lattice M] [BoundedOrder M] [Fintype M]
    (j : Grading M 6) (i : ℕ) := (univ.filter fun x => j.rk x = i).card

/-- The sharp polygon inequality in dimension five. -/
def PolygonInequality : Prop := ∀ {M : Type} [Lattice M] [BoundedOrder M] [Fintype M]
    {j : Grading M 6} {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
    j.Realization W → countRank j 3 ≤ 4*countRank j 2

theorem figure_count (hv : g.rk v = 1) (i : ℕ) :
    countRank (figure hv) i = (above g (i+1) v).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    have eq : g.rk x.val - 1 = i := (mem_filter.mp hx).2
    have l := g.strict.monotone (show v ≤ x.val from x.property)
    exact up_iff.mpr ⟨by omega,x.property⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  intro x hx
  obtain ⟨rx,vx⟩ := up_iff.mp hx
  refine ⟨⟨x,vx⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  change g.rk x - 1 = i
  omega

theorem from_five (p : PolygonInequality) (r : g.Realization E) :
    (polyTable g).H ≤ 4*(polyTable g).L := by
  rw [← mass_H,← mass_L,mass,mass,mul_sum]
  refine sum_le_sum fun v hv => ?_
  have l := p (figureReal r (level_iff.mp hv))
  rw [figure_count,figure_count] at l
  exact l

theorem exceptional_of_five (p : PolygonInequality) (r : g.Realization E) :
    (univ.filter (fun c : g.Flag => ¬ Local.Exact g (c.get 2) (c.get 6) ∨
      ¬ Local.Exact g.dual (OrderDual.toDual (c.get 5)) (OrderDual.toDual (c.get 1)))).card ≤
      144000000*(Fintype.card L - 1) := by
  apply le_trans (Local.either_exceptional_flags r (Local.exceptional_size r)
    (Local.exceptional_size r.dual))
  have s := Local.total_cost r (from_five p r) (from_five p r.dual)
  have t := Local.total_cost r.dual (from_five p r.dual) (from_five p r.dual.dual)
  rw [show Fintype.card Lᵒᵈ = Fintype.card L from rfl] at t
  omega

end SixFlags
