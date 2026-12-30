import Six.Sections
import Six.Measures
import Six.Planar

/-! # Propagation on a vertex star

On a common wall choose two free extensions of the vertex. Restricting
a kernel vector twice puts it in the kernel of a planar form of positive
degree. Thus its two chamber evaluations coincide. -/

noncomputable section
open scoped Classical Matrix
open Finset Module Kalai
namespace SixFlags.Chambers.Valid
open Trace

variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6} [Fintype L]
  {E : Type} [AddCommGroup E] [Module ℝ E] {r : g.Realization E}
  {A : Shell L (Chamber g)} (V : Valid r A)
  {h : L → ℝ} {q : Chamber g → Dual ℝ E}

include V

theorem vertex_square (ch : Coarse r h q) (v : L) (rv : g.rk v = 1) (occ : occurs g {v}) :
    0 < h ⬝ᵥ A.mat {v} h 2 *ᵥ h := by
  rw [A.square]
  obtain ⟨s,sub⟩ := occ
  have vp : v ≠ s.1.val := fun e => by rw [e,s.1.property] at rv; contradiction
  have ok : Carrier.ready s {v} := by simp [Carrier.ready,vp.symm]
  exact V.coarse_integral ch (by simp) (Carrier.complete sub (mem_singleton_self _) rv ok _ (by simp))

theorem propagation (ch : Coarse r h q) (v : L) (rv : g.rk v = 1) (occ : occurs g {v})
    (step : ∀ {D : Finset L} {n : ℕ} {i : L} {x : L → ℝ},
      D.card + n = 2 → v ∈ D → i ∈ neighbors g D → free g D i →
      extendable g (insert i D) (n+2) → A.mat D h (n+1) *ᵥ x = 0 →
      A.mat (insert i D) h n *ᵥ x = 0) :
    0 < h ⬝ᵥ A.mat {v} h 2 *ᵥ h ∧
      ∀ f, A.mat {v} h 2 *ᵥ f = 0 → ∃ c, ∀ s, A.x v s ≠ 0 → eval A.x f s = c := by
  refine ⟨V.vertex_square ch v rv occ,fun f ker => ?_⟩
  suffices ∃ c, ∀ s, ({v} : Finset L) ⊆ raysAt A.x s → eval A.x f s = c by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,fun s vs => hc s (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,vs⟩))⟩
  refine V.along occ (eval A.x f) ?_
  intro s t W sub dim ws wt
  have vw := singleton_subset_iff.mp sub
  have all := (V.incident _).mp ws
  obtain ⟨j,jw,k,kw,jv,kv,kj,fj,fk,_,ej,ek⟩ :=
    extension_pair g rv vw dim ⟨s,all⟩
  have pj : insert j ({v} : Finset L) = {v,j} := by ext; simp [or_comm]
  have pk : insert k ({v,j} : Finset L) = {v,j,k} := by ext; simp; tauto
  have nj : j ∈ neighbors g {v} :=
    step_in (fun a ha => all a (sub ha)) (all j jw) (by simp [jv])
  have pv : ({v,j} : Finset L) ⊆ W := insert_subset vw (singleton_subset_iff.mpr jw)
  have nk : k ∈ neighbors g {v,j} :=
    step_in (fun a ha => all a (pv ha)) (all k kw) (by simp [kv,kj])
  have two : ({v,j} : Finset L).card = 2 := card_eq_two.mpr ⟨v,j,jv.symm,rfl⟩
  have three : ({v,j,k} : Finset L).card = 3 :=
    card_eq_three.mpr ⟨v,j,k,jv.symm,kv.symm,kj.symm,rfl⟩
  have a := step (n:=1) (by simp) (mem_singleton_self _) nj fj (by rw [pj]; exact ej) ker
  rw [pj] at a
  have b := step (n:=0) (by rw [two]) (mem_insert_self _ _) nk fk (by rw [pk]; exact ek) a
  rw [pk] at b
  have pos : 0 < h ⬝ᵥ A.mat {v,j,k} h 0 *ᵥ h := by
    rw [A.square]
    exact V.coarse_integral ch (by rw [three]) ek
  obtain ⟨c,val⟩ := (A.planar V.sign _ three h pos).2 f b
  have small : ({v,j,k} : Finset L) ⊆ W := by rw [← pk]; exact insert_subset kw pv
  exact (val s (small.trans ws)).trans (val t (small.trans wt)).symm

end SixFlags.Chambers.Valid
