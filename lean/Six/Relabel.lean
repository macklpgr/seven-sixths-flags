import Six.Assembly
import Six.Walls

/-! Put the vertex and polygon labels first. All other faces keep their
labels, including faces with identically zero coordinate columns. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace SixFlags.Trace.Shell
variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]

def relabel (A : Shell I M) (e : J ≃ I) : Shell J M where
  x := fun j => A.x (e j)
  w := A.w
  nz := A.nz
  o := A.o
  inj := A.inj
  size s := by
    have count (p : I → Prop) [DecidablePred p] :
        (univ.filter fun j => p (e j)).card = (univ.filter p).card := by
      rw [← Fintype.card_subtype,← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
    rw [count (fun i => 0 < A.x i s),count (fun i => A.x i s < 0),A.size]
  sep s t lt := by
    obtain ⟨⟨i,hi,iz⟩,⟨j,hj,jz⟩⟩ := A.sep s t lt
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact ⟨⟨i,hi,iz⟩,j,hj,jz⟩
  earlier s i hi := by
    obtain ⟨t,l,k⟩ := A.earlier s (e i) hi
    exact ⟨t,l,fun j n => k _ (e.injective.ne n)⟩
  forms := A.forms.map (LinearMap.funLeft ℝ ℝ e)
  const := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨c,hc⟩ := A.const f hf
    exact ⟨c,fun s => (e.sum_comp (fun i => f i * A.x i s)).trans (hc s)⟩
  coord s i hi := by
    obtain ⟨f,hf,fi,fz⟩ := A.coord s (e i) hi
    exact ⟨_,⟨f,hf,rfl⟩,fi,fun j nz ne => fz _ nz (e.injective.ne ne)⟩
  four a b c d := A.four (e a) (e b) (e c) (e d)

end SixFlags.Trace.Shell

namespace SixFlags.Spokes
open Trace Chambers
variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6}

theorem face_inj : Function.Injective (face (g:=g)) := by
  rintro (v|p) (u|q) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · have a := v.property; rw [show v.val = q.val from e,q.property] at a; contradiction
  · have a := p.property; rw [show p.val = u.val from e,u.property] at a; contradiction
  exact congrArg Sum.inr (Subtype.ext e)

abbrev High (g : Grading L 6) := {i : L // i ∉ Set.range (face (g:=g))}
abbrev Labels (g : Grading L 6) := Rays g (High g)

def labels (g : Grading L 6) : Labels g ≃ L :=
  (Equiv.sumCongr (Equiv.ofInjective _ face_inj) (Equiv.refl (High g))).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range (face (g:=g))))

theorem labels_inl (v : W g) : labels g (.inl v) = face v := rfl
theorem labels_inr (v : High g) : labels g (.inr v) = v.val := rfl

theorem high {i : L} (h : 3 < g.rk i) : i ∉ Set.range (face (g:=g)) := by
  rintro ⟨v|p,rfl⟩
  · rw [face,v.property] at h; omega
  rw [face,p.property] at h; omega

def triangle (s : Chamber g) : Triangle g := ⟨s.1,s.2.1⟩
def third (s : Chamber g) : High g := ⟨s.2.2.1.val,high (by rw [s.2.2.1.property.1]; decide)⟩
def fourth (s : Chamber g) : High g := ⟨s.2.2.2.val,high (by rw [s.2.2.2.property.1]; decide)⟩

theorem above (t : Triangle g) : ∃ s : Chamber g, triangle s = t := by
  have ne {x : L} (h : g.rk x < 6) : x < ⊤ :=
    lt_top_iff_ne_top.mpr (fun e => by rw [e,g.top] at h; omega)
  obtain ⟨a,ha,_,ra⟩ := g.step (ne (x:=t.1.val) (by rw [t.1.property]; decide))
  rw [t.1.property] at ra
  obtain ⟨b,hb,_,rb⟩ := g.step (ne (x:=a) (by omega))
  exact ⟨⟨t.1,t.2,⟨a,ra,ha.le⟩,⟨b,by omega,hb.le⟩⟩,rfl⟩

theorem low_iff (s : Chamber g) (v : W g) : live s (face v) ↔ v ∈ corners (triangle s) := by
  rw [live_iff]
  cases v with
  | inl v =>
    rw [old_mem,face]
    have no {y : L} (n : g.rk y ≠ 1) : v.val ≠ y := fun e => n (e ▸ v.property)
    simp [triangle,v.property,no (y:=s.1.val) (by rw [s.1.property]; decide),
      no (y:=s.2.2.1.val) (by rw [s.2.2.1.property.1]; decide),
      no (y:=s.2.2.2.val) (by rw [s.2.2.2.property.1]; decide)]
  | inr p =>
    rw [center_mem,face]
    have no {y : L} (n : g.rk y ≠ 3) : p.val ≠ y := fun e => n (e ▸ p.property)
    simp [triangle,p.property,Subtype.ext_iff,
      no (y:=s.2.2.1.val) (by rw [s.2.2.1.property.1]; decide),
      no (y:=s.2.2.2.val) (by rw [s.2.2.2.property.1]; decide)]

theorem high_iff (s : Chamber g) (v : High g) :
    live s v.val ↔ v = third s ∨ v = fourth s := by
  rw [live_iff]
  have n : g.rk v.val ≠ 1 := fun e => v.property ⟨.inl ⟨_,e⟩,rfl⟩
  have m : v.val ≠ s.1.val := fun e => v.property ⟨.inr s.1,e.symm⟩
  simp [n,m,Subtype.ext_iff,third,fourth]

end SixFlags.Spokes
