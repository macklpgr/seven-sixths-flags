import Six.Strict
import Six.Walls

/-! # Extensions of faces in a vertex star

On the coarse support the center of a polygon and all its vertices
have the same supporting form. In a chain of free extensions, the
second endpoint must therefore be inserted before the polygon. -/

noncomputable section
open scoped Classical
open Finset Kalai
namespace SixFlags.Chambers

variable {L : Type} [Lattice L] [BoundedOrder L] (g : Grading L 6)

/-- A face of the triangulated boundary. -/
def occurs (D : Finset L) := ∃ s : Chamber g, ∀ i ∈ D, live s i

/-- Some coarse supporting form incident with D misses i. -/
def free (D : Finset L) (i : L) :=
  ∃ s : Chamber g, (∀ j ∈ D, live s j) ∧ ¬ (live s i ∨ i ≤ s.1.val)

/-- Each step adds one new ray missed by an earlier incident support. -/
def extendable (D : Finset L) : ℕ → Prop
  | 0 => occurs g D
  | n+1 => ∃ i ∉ D, free g D i ∧ extendable (insert i D) n

namespace Carrier
variable {g} {s : Chamber g} {D : Finset L} {v u : L}

theorem old (lv : live s v) (rv : g.rk v = 1) : v ≤ s.2.1.val.val := by
  rcases (live_iff _ _).mp lv with ⟨_,ve⟩|rfl|rfl|rfl
  · exact ve
  · rw [s.1.property] at rv; contradiction
  · rw [s.2.2.1.property.1] at rv; contradiction
  rw [s.2.2.2.property.1] at rv; contradiction

theorem endpoints (lv : live s v) (rv : g.rk v = 1)
    (lu : live s u) (ru : g.rk u = 1) (ne : u ≠ v) {a : L} (la : live s a)
    (ra : g.rk a = 1) : a = v ∨ a = u := by
  let e := s.2.1.val
  have side (x : L) (lx : live s x) (rx : g.rk x = 1) :
      x = (Fan.left g e).val ∨ x = (Fan.right g e).val := by
    rcases (Fan.ends g e ⟨x,rx⟩).mp (old lx rx) with eq|eq
    · exact .inl (congrArg Subtype.val eq)
    exact .inr (congrArg Subtype.val eq)
  have av := side v lv rv
  have au := side u lu ru
  have aa := side a la ra
  grind

/-- In the three-face, choose another polygon through v avoiding u.
The resulting chamber retains both upper rays. -/
theorem away (lv : live s v) (rv : g.rk v = 1)
    (lu : live s u) (ru : g.rk u = 1) (ne : u ≠ v) :
    ∃ t : Chamber g, live t v ∧ live t s.2.2.1.val ∧ live t s.2.2.2.val ∧
      ¬ (live t u ∨ u ≤ t.1.val) := by
  let R := s.2.2.1.val
  have vr : v ≤ R := ((old lv rv).trans s.2.1.property).trans s.2.2.1.property.2
  have ur : u ≤ R := ((old lu ru).trans s.2.1.property).trans s.2.2.1.property.2
  have nv : ¬ u ≤ v := fun l => ne (g.eq_rank l (ru.trans rv.symm))
  obtain ⟨a,ar,va,ra,ua⟩ := g.dual.escape
    (show OrderDual.toDual R ≤ OrderDual.toDual u from ur)
    (show OrderDual.toDual R ≤ OrderDual.toDual v from vr)
    (show ¬ OrderDual.toDual v ≤ OrderDual.toDual u from nv)
  let p := OrderDual.ofDual a
  have rp : g.rk p = 3 := by
    change 6 - g.rk p = 6 - g.rk R + 1 at ra
    rw [show g.rk R = 4 from s.2.2.1.property.1] at ra
    omega
  have vp : v ≤ p := va
  have pr : p ≤ R := ar.le
  obtain ⟨e,ve,ep,re⟩ := g.step (vp.lt_of_ne (fun eq => by rw [eq,rp] at rv; contradiction))
  rw [rv] at re
  let t : Chamber g := ⟨⟨p,rp⟩,⟨⟨e,re⟩,ep⟩,⟨R,s.2.2.1.property.1,pr⟩,s.2.2.2⟩
  refine ⟨t,(live_iff _ _).mpr (.inl ⟨rv,ve.le⟩),⟨3,by decide,rfl⟩,
    ⟨4,by decide,rfl⟩,?_⟩
  exact fun h => ua (h.elim (fun l => (old l ru).trans t.2.1.property) id)

theorem free_vertex (sub : ∀ i ∈ D, live s i) (vd : v ∈ D) (rv : g.rk v = 1)
    (lu : live s u) (ru : g.rk u = 1) (out : u ∉ D) (absent : s.1.val ∉ D) :
    free g D u := by
  have ne : u ≠ v := fun h => out (h.symm ▸ vd)
  obtain ⟨t,a,b,c,d⟩ := away (sub v vd) rv lu ru ne
  refine ⟨t,fun i hi => ?_,d⟩
  have li := sub i hi
  rcases (live_iff s i).mp li with ⟨ri,_⟩|rfl|rfl|rfl
  · rcases endpoints (sub v vd) rv lu ru ne li ri with rfl|rfl
    · exact a
    exact (out hi).elim
  · exact (absent hi).elim
  · exact b
  exact c

/-- All three nonvertex labels can be exchanged across their wall.
Such a label cannot belong to the other polygon as a proper subface. -/
theorem free_high (sub : ∀ i ∈ D, live s i) (lu : live s u) (out : u ∉ D)
    (high : g.rk u ≠ 1) : free g D u := by
  obtain ⟨t,miss,rest⟩ := neighbor s u lu
  refine ⟨t,fun i hi => rest i (fun eq => out (eq ▸ hi)) (sub i hi),fun h => ?_⟩
  have le := h.resolve_left miss
  have m := g.strict.monotone le
  rw [t.1.property] at m
  have used := used_rank lu
  have eq := g.eq_rank le (show g.rk u = g.rk t.1.val by rw [t.1.property]; omega)
  exact miss ((live_iff _ _).mpr (.inr (.inl eq)))

def allRays (s : Chamber g) := (univ.erase (5 : Fin 6)).image (ray s)

theorem mem_all (s : Chamber g) (i : L) : i ∈ allRays s ↔ live s i := by
  simp [allRays,live]

theorem five (s : Chamber g) : (allRays s).card = 5 := by
  rw [allRays,card_image_of_injective _ (ray_injective s),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem missing (s : Chamber g) (size : D.card < 5) :
    ∃ i ∉ D, live s i := by
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (allRays s).card by rw [five]; exact size)
  exact ⟨i,out,(mem_all s i).mp hi⟩

/-- Both endpoints must precede the polygon center. -/
def ready (s : Chamber g) (D : Finset L) :=
  s.1.val ∈ D → ∀ i, live s i → g.rk i = 1 → i ∈ D

theorem free_missing (sub : ∀ i ∈ D, live s i) (vd : v ∈ D) (rv : g.rk v = 1)
    (ok : ready s D) (lu : live s u) (out : u ∉ D) : free g D u := by
  by_cases ru : g.rk u = 1
  · exact free_vertex sub vd rv lu ru out (fun p => out (ok p u lu ru))
  exact free_high sub lu out ru

theorem next (sub : ∀ i ∈ D, live s i) (vd : v ∈ D) (rv : g.rk v = 1)
    (size : D.card < 5) : ∃ i ∉ D, live s i ∧ ready s (insert i D) := by
  by_cases sat : ∀ i, live s i → g.rk i = 1 → i ∈ D
  · obtain ⟨i,out,li⟩ := missing s size
    exact ⟨i,out,li,fun _ j lj rj => mem_insert_of_mem (sat _ lj rj)⟩
  push Not at sat
  obtain ⟨i,li,ri,out⟩ := sat
  refine ⟨i,out,li,fun _ j lj rj => ?_⟩
  rcases endpoints (sub v vd) rv li ri (fun e => out (e.symm ▸ vd)) lj rj with rfl|rfl
  · exact mem_insert_of_mem vd
  exact mem_insert_self _ _

theorem add_live (sub : ∀ i ∈ D, live s i) (lu : live s u) :
    ∀ i ∈ insert u D, live s i := by
  intro i hi
  rcases mem_insert.mp hi with eq|m
  · exact eq.symm ▸ lu
  exact sub _ m

theorem complete (sub : ∀ i ∈ D, live s i) (vd : v ∈ D) (rv : g.rk v = 1)
    (ok : ready s D) (n : ℕ) (count : D.card + n = 5) : extendable g D n := by
  induction n generalizing D with
  | zero => exact ⟨s,sub⟩
  | succ n ih =>
    obtain ⟨i,out,li,ready'⟩ := next sub vd rv (by omega)
    refine ⟨i,out,free_missing sub vd rv ok li out,
      ih (add_live sub li) (mem_insert_of_mem vd) ready' ?_⟩
    rw [card_insert_of_notMem out]
    omega

end Carrier

open Carrier

theorem extension_step {D : Finset L} {v : L} (rv : g.rk v = 1)
    (vd : v ∈ D) (size : D.card < 5) (occ : occurs g D) :
    ∃ i ∉ D, occurs g (insert i D) ∧ extendable g (insert i D) (4 - D.card) := by
  obtain ⟨s,sub⟩ := occ
  obtain ⟨i,out,li,ok⟩ := Carrier.next sub vd rv size
  refine ⟨i,out,⟨s,add_live sub li⟩,
     complete (add_live sub li) (mem_insert_of_mem vd) rv ok _ ?_⟩
  rw [card_insert_of_notMem out]
  omega

/-- Pick two of the three nonpolygon labels different from v. Even
after one label is deleted to form a wall, at least two remain. -/
theorem extension_pair {W : Finset L} {v : L} (rv : g.rk v = 1)
    (vw : v ∈ W) (size : W.card = 4) (occ : occurs g W) :
    ∃ j ∈ W, ∃ k ∈ W, j ≠ v ∧ k ≠ v ∧ k ≠ j ∧
      free g {v} j ∧ free g {v,j} k ∧ extendable g {v} 4 ∧
      extendable g {v,j} 3 ∧ extendable g {v,j,k} 2 := by
  obtain ⟨s,sub⟩ := occ
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v,s.1.val} : Finset L).card < W.card from
      lt_of_le_of_lt (card_le_two) (by rw [size]; decide))
  obtain ⟨k,hk,nk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v,s.1.val,j} : Finset L).card < W.card from
      lt_of_le_of_lt (card_le_three) (by rw [size]; decide))
  simp only [mem_insert,mem_singleton,not_or] at nj nk
  have vp : v ≠ s.1.val := fun eq => by rw [eq,s.1.property] at rv; contradiction
  have d : ∀ i ∈ ({v} : Finset L), live s i := by simpa using sub v vw
  have e : ∀ i ∈ ({v,j} : Finset L), live s i := by simp [sub _ vw,sub _ hj]
  have f : ∀ i ∈ ({v,j,k} : Finset L), live s i := by simp [sub _ vw,sub _ hj,sub _ hk]
  have r₁ : ready s {v} := by simp [ready,vp.symm]
  have r₂ : ready s {v,j} := by simp [ready,vp.symm,Ne.symm nj.2]
  have r₃ : ready s {v,j,k} := by simp [ready,vp.symm,Ne.symm nj.2,Ne.symm nk.2.1]
  refine ⟨j,hj,k,hk,nj.1,nk.1,nk.2.2,
    free_missing d (mem_singleton_self v) rv r₁ (sub j hj) (by simp [nj.1]),
    free_missing e (mem_insert_self v _) rv r₂ (sub k hk) (by simp [nk.1,nk.2.2]),
    complete d (mem_singleton_self v) rv r₁ 4 (by simp),
    complete e (mem_insert_self v _) rv r₂ 3 ?_,complete f (mem_insert_self v _) rv r₃ 2 ?_⟩
  · rw [card_eq_two.mpr ⟨v,j,Ne.symm nj.1,rfl⟩]
  rw [card_eq_three.mpr ⟨v,j,k,Ne.symm nj.1,Ne.symm nk.1,Ne.symm nk.2.2,rfl⟩]

end SixFlags.Chambers
