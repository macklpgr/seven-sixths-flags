import Six.Moments
import Six.Inertia

/-! Products with powers of a support column. All matrices are pulled
back to the full label set. This lets successive restrictions use the
same coordinates and the same linear relations. -/
noncomputable section
open scoped Classical Matrix
open Finset Module
namespace SixFlags.Trace.Shell

variable {I M : Type} [Fintype I] [Fintype M] (A : Shell I M)

def mass (D : Finset I) (h : I → ℝ) (n : ℕ) (s : M) :=
  A.w s * (∏ i ∈ D, A.x i s) * eval A.x h s ^ n

def integral (D : Finset I) (h : I → ℝ) (n : ℕ) := ∑ s, A.mass D h n s

def mat (D : Finset I) (h : I → ℝ) (n : ℕ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ s, A.mass D h n s * A.x i s * A.x j s

theorem symmetric (D : Finset I) (h : I → ℝ) (n : ℕ) : (A.mat D h n).IsSymm := by
  ext i j
  exact sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem apply_mat (D : Finset I) (h : I → ℝ) (n : ℕ) (f : I → ℝ) (i : I) :
    (A.mat D h n *ᵥ f) i = ∑ s, A.mass D h n s * A.x i s * eval A.x f s := by
  simp only [Matrix.mulVec,dotProduct,mat,Matrix.of_apply,eval,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bilinear (D : Finset I) (h : I → ℝ) (n : ℕ) (f g : I → ℝ) :
    f ⬝ᵥ A.mat D h n *ᵥ g =
    ∑ s, A.mass D h n s * eval A.x f s * eval A.x g s := by
  simp only [dotProduct,apply_mat,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  generalize eval A.x g s = t
  simp only [eval,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem square (D : Finset I) (h : I → ℝ) (n : ℕ) :
    h ⬝ᵥ A.mat D h n *ᵥ h = A.integral D h (n+2) := by
  rw [bilinear]
  exact sum_congr rfl fun _ _ => by unfold mass; rw [pow_add,sq]; ring

theorem mass_insert {D : Finset I} {i : I} (hi : i ∉ D) (h : I → ℝ) (n : ℕ) (s : M) :
    A.mass (insert i D) h n s = A.mass D h n s * A.x i s := by
  rw [mass,mass,prod_insert hi]
  ring

theorem entry_insert {D : Finset I} {i j : I} (hi : i ∉ D) (hj : j ∉ insert i D)
    (h : I → ℝ) (n : ℕ) :
    A.mat D h n i j = A.integral (insert j (insert i D)) h n := by
  simp only [mat,Matrix.of_apply,integral,mass_insert _ hj,mass_insert _ hi]

theorem entry_h {D : Finset I} {i : I} (hi : i ∉ D) (h : I → ℝ) (n : ℕ) :
    (A.mat D h n *ᵥ h) i = A.integral (insert i D) h (n+1) := by
  rw [apply_mat]
  exact sum_congr rfl fun _ _ => by rw [mass_insert _ hi]; unfold mass; rw [pow_succ]; ring

theorem restrict_h {D : Finset I} {i : I} (hi : i ∉ D) (h : I → ℝ) (n : ℕ) :
    A.mat (insert i D) h n *ᵥ h = A.mat D h (n+1) i := by
  funext j
  rw [apply_mat]
  exact sum_congr rfl fun _ _ => by rw [mass_insert _ hi]; unfold mass; rw [pow_succ]; ring

theorem low_terms (D : Finset I) (h : I → ℝ) (n : ℕ) (l : List I)
    (size : D.card + n + l.length = 4) :
    ∑ s, A.mass D h n s * (l.map fun i => A.x i s).prod = 0 := by
  induction n generalizing l with
  | zero =>
    let k := D.toList ++ l
    have count : k.length = 4 := by simpa [k] using size
    have van : ∑ s, A.w s * (k.map fun i => A.x i s).prod = 0 := by
      obtain ⟨a,b,c,d,eq⟩ : ∃ a b c d, k = [a,b,c,d] := by
        clear_value k
        cases k with
        | nil => simp at count
        | cons a xs =>
          cases xs with
          | nil => simp at count
          | cons b xs =>
            cases xs with
            | nil => simp at count
            | cons c xs =>
              cases xs with
              | nil => simp at count
              | cons d xs =>
                have : xs = [] := by simpa using count
                exact ⟨a,b,c,d,by rw [this]⟩
      rw [eq]
      simpa only [List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,mul_assoc]
        using A.four a b c d
    simpa [k,mass,Finset.prod_map_toList,mul_assoc] using van
  | succ n ih =>
    have zero (i : I) (_ : i ∈ (univ : Finset I)) :
        h i * (∑ s, A.mass D h n s * ((i::l).map fun a => A.x a s).prod) = 0 := by
      rw [ih _ (by rw [List.length_cons]; omega),mul_zero]
    apply Eq.trans _ (sum_eq_zero zero)
    simp only [mul_sum,List.map_cons,List.prod_cons]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun (i:I) (s:M) =>
      h i * (A.mass D h n s * (A.x i s * (l.map fun a => A.x a s).prod)))]
    refine sum_congr rfl fun s _ => ?_
    rw [mass,pow_succ]

    simp only [eval,mul_sum,sum_mul,mass]
    exact sum_congr rfl fun _ _ => by ring

theorem kill (D : Finset I) (h : I → ℝ) (n : ℕ) (size : D.card + n = 3)
    {u : I → ℝ} (hu : u ∈ A.forms) : A.mat D h n *ᵥ u = 0 := by
  obtain ⟨c,hc⟩ := A.const u hu
  funext i
  rw [apply_mat]
  have k := A.low_terms D h n [i] (by simp [size])
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at k
  simp only [hc,← sum_mul,k,zero_mul,Pi.zero_apply]

theorem expansion {D : Finset I} {h : I → ℝ} {n : ℕ} (size : D.card + n = 2)
    {u : I → ℝ} (hu : u ∈ A.forms) (eq : ∀ i ∈ D, h i = u i) :
    A.mat D h (n+1) = ∑ i, (h i - u i) • A.mat (insert i D) h n := by
  obtain ⟨c,hc⟩ := A.const u hu
  ext j k
  have zero := A.low_terms D h n [j,k] (by simp [size])
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc] at zero
  have term (i : I) : (h i - u i) * A.mat (insert i D) h n j k =
      ∑ s, (h i - u i) * (A.mass D h n s * A.x i s * A.x j s * A.x k s) := by
    by_cases hi : i ∈ D
    · simp [eq i hi]
    simp only [mat,Matrix.of_apply,mass_insert _ hi,mul_sum]
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,term]
  rw [sum_comm]
  change (∑ s, A.mass D h (n+1) s * A.x j s * A.x k s) = _
  rw [← sub_zero (∑ s, A.mass D h (n+1) s * A.x j s * A.x k s),
      ← zero_mul c,← zero,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [← hc s]
  simp only [mass,pow_succ,eval,mul_sum,sum_mul,sub_mul,sum_sub_distrib]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

theorem recurrence {D : Finset I} {h : I → ℝ} {n : ℕ} (size : D.card + n = 4)
    {u : I → ℝ} (hu : u ∈ A.forms) (eq : ∀ i ∈ D, h i = u i) :
    A.integral D h (n+1) = ∑ i, (h i - u i) * A.integral (insert i D) h n := by
  obtain ⟨c,hc⟩ := A.const u hu
  have zero := A.low_terms D h n [] (by simpa using size)
  simp only [List.map_nil,List.prod_nil,mul_one] at zero
  have term (i : I) : (h i - u i) * A.integral (insert i D) h n =
      ∑ s, (h i - u i) * (A.mass D h n s * A.x i s) := by
    by_cases hi : i ∈ D
    · simp [eq i hi]
    simp only [integral,mass_insert _ hi,mul_sum]
  simp only [term]
  rw [sum_comm,integral,← sub_zero (∑ s, A.mass D h (n+1) s),← zero_mul c,← zero,
      sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [← hc s]
  simp only [mass,pow_succ,eval,mul_sum,sub_mul,sum_sub_distrib]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring
end SixFlags.Trace.Shell
