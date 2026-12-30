import Six.Propagation
import Six.Weak
import Six.StarKernel

/-! # The index argument for an old vertex

First take a strictly convex support function. At each face, remove its
linear part and restrict to the neighboring rays. This puts the derivative
matrices in the form required by the positive-index induction. Pass to the
coarser support by continuity, then propagate kernel vectors using the
extensions which retain positive degree.
-/

noncomputable section
open scoped Classical Matrix
open Finset Module Kalai
namespace SixFlags.Chambers.Valid
open Cubic Trace Stress

variable {L : Type} [Lattice L] [BoundedOrder L] {g : Grading L 6} [Fintype L]
  {E : Type} [AddCommGroup E] [Module ℝ E] {r : g.Realization E}
  {A : Shell L (Chamber g)} (V : Valid r A)
  {h u : L → ℝ} {q : Chamber g → Dual ℝ E}
  {D : Finset L} {n : ℕ}

def localPart (S : Finset L) (h u : L → ℝ) := fun i => if i ∈ S then h i - u i else 0

include V

theorem replace_support {F : Finset L} (sub : D ⊆ F)
    (size : F.card + n = 3) (occ : occurs g F)
    (hu : u ∈ A.forms) (eq : ∀ i ∈ D, h i = u i) :
    A.mat F h n *ᵥ localPart (neighbors g D) h u = A.mat F h n *ᵥ h := by
  have e : A.mat F h n *ᵥ localPart (neighbors g D) h u = A.mat F h n *ᵥ (h-u) := by
    apply V.trim
    intro i hi
    by_cases d : i ∈ D
    · simp [localPart,eq i d]
    have ni : i ∈ neighbors g D := by
      rcases hi with fi | fi
      · obtain ⟨s,hs⟩ := occ
        exact step_in (fun j m => hs j (sub m)) (hs i fi) d
      obtain ⟨s,hs⟩ := (nbr.mp fi).2
      exact step_in (fun j m => hs j (mem_insert_of_mem (sub m))) (hs i (mem_insert_self _ _)) d
    simp [localPart,ni]
  rwa [Matrix.mulVec_sub,A.kill F h n size hu,sub_zero] at e

theorem expand_support (size : D.card + n = 2)
    (hu : u ∈ A.forms) (eq : ∀ i ∈ D, h i = u i) :
    A.mat D h (n+1) =
      ∑ i, localPart (neighbors g D) h u i • A.mat (insert i D) h n := by
  rw [A.expansion size hu eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : i ∈ neighbors g D
  · simp [localPart,a]
  by_cases b : i ∈ D
  · simp [localPart,eq i b]
  simp [V.vanished b a]

theorem strict_off (sh : Strict r h q) (size : D.card + n = 3)
    {i j : L} (hi : i ∈ neighbors g D) (hj : j ∈ neighbors g D) (ne : i ≠ j) :
    0 ≤ A.mat D h n i j ∧
    (occurs g (insert j (insert i D)) → 0 < A.mat D h n i j) := by
  have a := (nbr.mp hi).1
  have b : j ∉ insert i D := by simp [ne.symm,(nbr.mp hj).1]
  rw [A.entry_insert a b]
  by_cases occ : occurs g (insert j (insert i D))
  · have pos : 0 < A.integral (insert j (insert i D)) h n :=
      V.strict_integral sh (by rw [card_insert_of_notMem b,card_insert_of_notMem a]; omega) occ
    exact ⟨pos.le,fun _ => pos⟩
  rw [V.integral_zero h n occ]
  exact ⟨le_rfl,fun m => (occ m).elim⟩

theorem strict_one (sh : Strict r h q) (size : D.card + n = 3) (occ : occurs g D) :
    OnePositive (A.mat D h n) := by
  induction n generalizing D with
  | zero =>
    exact (A.planar V.sign D (by omega) h
      (by rw [A.square]; exact V.strict_integral sh (by omega) occ)).1
  | succ n ih =>
    obtain ⟨u,hu,eq,more⟩ := V.shift sh occ
    have dim (i : L) (hi : i ∈ neighbors g D) : (insert i D).card + n = 3 := by
      rw [card_insert_of_notMem (nbr.mp hi).1]; omega
    refine OnePositive.of_active (A.symmetric D h (n+1)) (neighbors g D)
      (has_neighbor occ (by omega)) (fun i => A.mat (insert i D) h n)
      h (localPart (neighbors g D) h u) (V.cover h size occ)
      (fun i hi => by simp [localPart,hi]) ?_
      (V.replace_support (Subset.refl D) size occ hu eq)
      (V.expand_support (by omega) hu eq) (fun i _ => A.symmetric _ _ _)
      (fun i hi => ih (dim i hi) (nbr.mp hi).2) ?_ ?_
      (fun _ hi _ hj ne => (V.strict_off sh size hi hj ne).1) ?_
    · intro i hi
      simpa [localPart,hi] using more i (nbr.mp hi).1 (nbr.mp hi).2
    · intro i hi
      rw [V.replace_support (subset_insert i D) (dim i hi) (nbr.mp hi).2 hu eq]
      exact A.restrict_h (nbr.mp hi).1 h n
    · intro i hi
      rw [A.entry_h (nbr.mp hi).1]
      exact V.strict_integral sh (by have := dim i hi; omega) (nbr.mp hi).2
    · intro f adj
      exact V.connected occ (by omega) f fun i j ne inc =>
        adj i j ((V.strict_off sh size i.property j.property ne).2 inc)

theorem coarse_one (ch : Coarse r h q) (size : D.card + n = 3) (occ : occurs g D) :
    OnePositive (A.mat D h n) :=
  ch.onePositive fun _ _ sh => V.strict_one sh size occ

theorem coarse_regular (ch : Coarse r h q) {v : L} (rv : g.rk v = 1) (vd : v ∈ D)
    (size : D.card + n = 3) (occ : occurs g D) :
    A.mat D h n *ᵥ h ≠ 0 := by
  obtain ⟨k,out,_,ex⟩ := extension_step g rv vd (by omega) occ
  rw [show 4 - D.card = n+1 by omega] at ex
  have pos : 0 < (A.mat D h n *ᵥ h) k := by
    rw [A.entry_h out]
    exact V.coarse_integral ch (by rw [card_insert_of_notMem out]; omega) ex
  exact fun e => pos.ne' (congrFun e k)

theorem step (ch : Coarse r h q) {v : L} (rv : g.rk v = 1) {i : L} {x : L → ℝ}
    (size : D.card + n = 2) (vd : v ∈ D) (hi : i ∈ neighbors g D) (fr : free g D i)
    (ex : extendable g (insert i D) (n+2)) (ker : A.mat D h (n+1) *ᵥ x = 0) :
    A.mat (insert i D) h n *ᵥ x = 0 := by
  have occ : occurs g D := by
    obtain ⟨s,hs⟩ := (nbr.mp hi).2
    exact ⟨s,fun j hj => hs _ (mem_insert_of_mem hj)⟩
  obtain ⟨u,hu,eq,more⟩ := V.coarse_shift ch occ
  let S := neighbors g D
  let a := localPart S h u
  let B := fun j : L => A.mat (insert j D) h n
  have dim (j : ↥S) : (insert j.val D).card + n = 3 := by
    rw [card_insert_of_notMem (nbr.mp j.property).1]; omega
  have expand : A.mat D h (n+1) = ∑ j : ↥S, a j.val • B j.val := by
    rw [V.expand_support size hu eq,← sum_subset (subset_univ S)]
    · exact sum_subtype S (fun _ => Iff.rfl) (fun j => a j • B j)
    · intro j _ out
      simp [localPart,show j ∉ neighbors g D from out]
  have coeff (j : ↥S) : 0 ≤ a j.val ∧ (0 < a j.val ↔ free g D j.val) := by
    obtain ⟨out,inc⟩ := nbr.mp j.property
    simpa [a,localPart,j.property] using more j.val out inc
  refine OnePositive.propagate (B := fun j : ↥S => B j.val) (a := fun j : ↥S => a j.val)
    (p := h) expand (fun j => A.symmetric _ _ _) (fun j =>
      V.coarse_one ch (dim j) (nbr.mp j.property).2) (fun j => (coeff j).1)
    (fun j _ => V.coarse_regular ch rv (mem_insert_of_mem vd) (dim j) (nbr.mp j.property).2)
    ?_ ?_ ker ⟨i,hi⟩ ((coeff ⟨i,hi⟩).2.mpr fr) ?_
  · intro j _
    unfold B
    rw [A.square]
    exact V.coarse_nonneg ch (by have := dim j; omega)
  · intro y ky j
    unfold B
    rw [A.restrict_h (nbr.mp j.property).1,dotProduct_comm]
    exact congrFun ky j.val
  · change 0 < h ⬝ᵥ A.mat (insert i D) h n *ᵥ h
    rw [A.square]
    exact V.coarse_integral ch (by rw [card_insert_of_notMem (nbr.mp hi).1]; omega) ex

theorem link (ch : Coarse r h q) (v : L) (rv : g.rk v = 1) (active : Nonempty (A.Star v)) :
    Nonempty (A.Link h v) := by
  have occ : occurs g {v} := by
    obtain ⟨s⟩ := active
    refine ⟨s.val,?_⟩
    simpa using (V.col s.val v).mp s.property
  obtain ⟨pos,constant⟩ := V.propagation ch v rv occ (V.step ch rv)
  exact A.link_of_mat v h active V.unit V.sign (V.coarse_one ch (by simp) occ) pos constant

end SixFlags.Chambers.Valid
