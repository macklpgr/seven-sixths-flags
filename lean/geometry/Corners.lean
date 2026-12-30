import Kalai.Diamond

/-!
A generic height on a homogeneous configuration of vertices. In ambient
dimension at most four, at most two rank-three faces at a given vertex
can extend across its height in both directions.
-/

noncomputable section
open scoped Classical
open Kalai.Exposed Finset Module Submodule
namespace Barany
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E)

/- Avoid finitely many hyperplanes in the space of heights. -/
omit [Fintype ι] [FiniteDimensional ℝ E] in
private theorem chooseForm (s : Finset (ι × ι)) (hi : Function.Injective v) :
    ∃ t : E →ₗ[ℝ] ℝ, ∀ p ∈ s, p.1 ≠ p.2 → t (v p.1) ≠ t (v p.2) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨t,ht⟩ := ih
    by_cases e : p.1 = p.2
    · refine ⟨t, fun q hq hn => ?_⟩
      rcases mem_insert.mp hq with rfl | hq
      · exact (hn e).elim
      exact ht q hq hn
    obtain ⟨f,hf,_⟩ := exists_le_ker_of_notMem
      (show v p.1 - v p.2 ∉ (⊥ : Submodule ℝ E) by
        simpa only [Submodule.mem_bot,sub_eq_zero] using hi.ne e)
    rw [map_sub] at hf
    let B := (insert p s).image (fun q =>
      (t (v q.2) - t (v q.1)) / (f (v q.1) - f (v q.2)))
    obtain ⟨r,hr⟩ := B.exists_notMem
    refine ⟨t + r • f, fun q hq hn heq => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at heq
    by_cases eq : f (v q.1) - f (v q.2) = 0
    · rw [sub_eq_zero.mp eq] at heq
      rcases mem_insert.mp hq with rfl | hq
      · exact hf eq
      · exact ht q hq hn (add_right_cancel heq)
    apply hr
    refine mem_image.mpr ⟨q,hq,?_⟩
    rw [div_eq_iff eq,mul_sub]
    linarith only [heq]

/- The cut parallel to the two common level planes has codimension two. -/
omit [Fintype ι] in
private theorem cut_dimension (h t : E →ₗ[ℝ] ℝ) (hv : ∀ i, h (v i) = 1)
    (S : Submodule ℝ E) {i j : ι} (hi : v i ∈ S) (hj : v j ∈ S)
    (lt : t (v j) < t (v i)) :
    finrank ℝ (S ⊓ (LinearMap.ker h ⊓ LinearMap.ker t) : Submodule ℝ E) + 2 ≤ finrank ℝ S := by
  have s : S ⊓ LinearMap.ker h < S := by
    refine (inf_le_left : S ⊓ LinearMap.ker h ≤ S).lt_of_not_ge (fun he => ?_)
    have := LinearMap.mem_ker.mp (he hi).2
    simp [hv] at this
  have r : S ⊓ (LinearMap.ker h ⊓ LinearMap.ker t) < S ⊓ LinearMap.ker h := by
    refine (inf_le_inf_left S inf_le_left).lt_of_not_ge (fun he => ?_)
    have hsub : v j - v i ∈ S ⊓ LinearMap.ker h :=
      ⟨S.sub_mem hj hi, LinearMap.mem_ker.mpr (by simp [hv])⟩
    have eq := LinearMap.mem_ker.mp (he hsub).2.2
    rw [map_sub] at eq
    exact lt.ne (sub_eq_zero.mp eq)
  have := finrank_lt_finrank_of_lt s
  have := finrank_lt_finrank_of_lt r
  omega

/-- Three rays each exposed separately would force at least three dimensions. -/
private theorem no_three (U : Submodule ℝ E) (d : finrank ℝ U ≤ 2)
    {x y z : E} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (f g k : E →ₗ[ℝ] ℝ)
    (fx : f x = 0) (fy : 0 < f y) (fz : 0 < f z)
    (gx : 0 < g x) (gy : g y = 0) (gz : 0 < g z)
    (kx : 0 < k x) (ky : 0 < k y) (kz : k z = 0) : False := by
  let a := f y / k y
  let b := f z / g z
  let F := f - a • k - b • g
  have Fy : F y = 0 := by simp [F,a,gy,div_mul_cancel₀ _ ky.ne']
  have Fz : F z = 0 := by simp [F,b,kz,div_mul_cancel₀ _ gz.ne']
  have Fx : F x < 0 := by
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply,smul_eq_mul,fx]
    have ha : 0 < a := div_pos fy ky
    have hb : 0 < b := div_pos fz gz
    linarith only [mul_pos ha kx, mul_pos hb gx]
  let V := U ⊓ LinearMap.ker F
  let W := V ⊓ LinearMap.ker g
  have h₁ : V < U := (inf_le_left : V ≤ U).lt_of_not_ge
    (fun le => Fx.ne (LinearMap.mem_ker.mp (le hx).2))
  have h₂ : W < V := (inf_le_left : W ≤ V).lt_of_not_ge
    (fun le => gz.ne' (LinearMap.mem_ker.mp (le ⟨hz,LinearMap.mem_ker.mpr Fz⟩).2))
  have h₃ : (⊥ : Submodule ℝ E) < W := by
    refine bot_lt_iff_ne_bot.mpr (fun eq => ?_)
    have ym : y ∈ W := ⟨⟨hy, LinearMap.mem_ker.mpr Fy⟩, LinearMap.mem_ker.mpr gy⟩
    rw [eq, Submodule.mem_bot] at ym
    exact fy.ne' (by rw [ym,map_zero])
  have := finrank_lt_finrank_of_lt h₁
  have := finrank_lt_finrank_of_lt h₂
  have := finrank_lt_finrank_of_lt h₃
  omega

/- The positive combination of the two incident directions with zero height
is nonzero since the central vertex is exposed. It remains strictly positive
on every other incident facet's supporting form. -/
omit [Fintype ι] in
private theorem face_witness (h t : E →ₗ[ℝ] ℝ) (hv : ∀ i, h (v i) = 1)
    (hs : ∀ i, IsFace v {i}) {i j k : ι} {X : Face v}
    (hr : rank v X = 3) (hi : i ∈ X.val)
    (hj : j ∈ X.val) (lt : t (v j) < t (v i))
    (hk : k ∈ X.val) (gt : t (v i) < t (v k)) :
    ∃ w ∈ (LinearMap.ker h ⊓ LinearMap.ker t : Submodule ℝ E), w ∈ space v X ∧
      ∀ Y : Face v, rank v Y = 3 → i ∈ Y.val → X ≠ Y →
        ∀ f : E →ₗ[ℝ] ℝ, (∀ l, 0 ≤ f (v l)) → (∀ l, l ∈ Y.val ↔ f (v l) = 0) →
        0 < f w := by
  let a := t (v k) - t (v i)
  let b := t (v i) - t (v j)
  let w := a • (v j - v i) + b • (v k - v i)
  have ha : 0 < a := sub_pos.mpr gt
  have hb : 0 < b := sub_pos.mpr lt
  have mem (S : Face v) (si : i ∈ S.val) (sj : j ∈ S.val) (sk : k ∈ S.val) :
      w ∈ space v S := by
    have vi := mem_space v si
    exact (space v S).add_mem
      ((space v S).smul_mem a ((space v S).sub_mem (mem_space v sj) vi))
      ((space v S).smul_mem b ((space v S).sub_mem (mem_space v sk) vi))
  have eq (f : E →ₗ[ℝ] ℝ) (fi : f (v i) = 0) :
      f w = a * f (v j) + b * f (v k) := by simp [w,fi]
  have hw : w ∈ (LinearMap.ker h ⊓ LinearMap.ker t : Submodule ℝ E) := by
    refine ⟨LinearMap.mem_ker.mpr (by simp [w,hv]),LinearMap.mem_ker.mpr ?_⟩
    simp only [w,a,b,map_add,map_smul,map_sub,smul_eq_mul]
    ring
  have hn : w ≠ 0 := by
    obtain ⟨g,hg,eg⟩ := hs i
    have gj : 0 < g (v j) := lt_of_le_of_ne (hg j) (fun hz => by
      have ji : j = i := (eg j).mpr hz.symm
      exact lt.ne (by rw [ji]))
    have pos : 0 < g w := by
      rw [eq g ((eg i).mp (Set.mem_singleton i))]
      exact add_pos_of_pos_of_nonneg (mul_pos ha gj) (mul_nonneg hb.le (hg k))
    intro hz
    exact pos.ne' (by rw [hz,map_zero])
  refine ⟨w,hw,mem X hi hj hk,fun Y ry yi hne f hf ef => ?_⟩
  rw [eq f ((ef i).mp yi)]
  by_contra! le
  have yj : j ∈ Y.val := by
    apply (ef j).mpr
    by_contra n
    exact le.not_gt (add_pos_of_pos_of_nonneg
      (mul_pos ha (lt_of_le_of_ne (hf j) (Ne.symm n))) (mul_nonneg hb.le (hf k)))
  have yk : k ∈ Y.val := by
    apply (ef k).mpr
    by_contra n
    exact le.not_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg ha.le (hf j)) (mul_pos hb (lt_of_le_of_ne (hf k) (Ne.symm n))))
  let S := space v (X ⊓ Y)
  let W := S ⊓ (LinearMap.ker h ⊓ LinearMap.ker t)
  have sw : w ∈ W := ⟨mem (X ⊓ Y) ⟨hi,yi⟩ ⟨hj,yj⟩ ⟨hk,yk⟩,hw⟩
  have pos : (⊥ : Submodule ℝ E) < W := bot_lt_iff_ne_bot.mpr
    (fun e => hn (by rw [e,Submodule.mem_bot] at sw; exact sw))
  have hp := finrank_lt_finrank_of_lt pos
  have dim : finrank ℝ W + 2 ≤ rank v (X ⊓ Y) :=
    cut_dimension v h t hv S (mem_space v (X := X ⊓ Y) ⟨hi,yi⟩)
      (mem_space v (X := X ⊓ Y) ⟨hj,yj⟩) lt
  have e₁ : X ⊓ Y = X := (inf_le_left : X ⊓ Y ≤ X).eq_of_not_lt
    (fun hl => by have := rank_strict v hl; omega)
  have e₂ : X ⊓ Y = Y := (inf_le_right : X ⊓ Y ≤ Y).eq_of_not_lt
    (fun hl => by have := rank_strict v hl; omega)
  exact hne (e₁.symm.trans e₂)

/-- There is an injective height for which every vertex lies on at most two
rank-three faces crossing its own level. -/
theorem corners (hd : Module.finrank ℝ E ≤ 4) (h : E →ₗ[ℝ] ℝ)
    (hv : ∀ i, h (v i) = 1) (hi : Function.Injective v) (hs : ∀ i, IsFace v {i}) :
    ∃ t : ι → ℝ, Function.Injective t ∧ ∀ i,
      (Finset.univ.filter (fun X : Face v => rank v X = 3 ∧ i ∈ X.val ∧
        (∃ j ∈ X.val, t j < t i) ∧ (∃ j ∈ X.val, t i < t j))).card ≤ 2 := by
  obtain ⟨t,ht⟩ := chooseForm v univ hi
  refine ⟨fun i => t (v i),fun i j hij => by
    by_contra hn
    exact ht (i,j) (mem_univ _) hn hij, fun i => ?_⟩
  by_contra! hcard
  obtain ⟨X,Y,Z,hX,hY,hZ,nxy,nxz,nyz⟩ := Finset.two_lt_card_iff.mp hcard
  obtain ⟨rx,xi,⟨jx,xj,lx⟩,kx,xk,ux⟩ := (mem_filter.mp hX).2
  obtain ⟨ry,yi,⟨jy,yj,ly⟩,ky,yk,uy⟩ := (mem_filter.mp hY).2
  obtain ⟨rz,zi,⟨jz,zj,lz⟩,kz,zk,uz⟩ := (mem_filter.mp hZ).2
  let U := LinearMap.ker h ⊓ LinearMap.ker t
  have dim : finrank ℝ U ≤ 2 := by
    have du := cut_dimension v h t hv ⊤ Submodule.mem_top
      Submodule.mem_top lx
    rw [top_inf_eq,finrank_top] at du
    change finrank ℝ U + 2 ≤ _ at du
    omega
  obtain ⟨x,hx,sx,px⟩ := face_witness v h t hv hs rx xi xj lx xk ux
  obtain ⟨y,hy,sy,py⟩ := face_witness v h t hv hs ry yi yj ly yk uy
  obtain ⟨z,hz,sz,pz⟩ := face_witness v h t hv hs rz zi zj lz zk uz
  obtain ⟨f,hf,ef,kf⟩ := ker_of_face v X
  obtain ⟨g,hg,eg,kg⟩ := ker_of_face v Y
  obtain ⟨k,hk,ek,kk⟩ := ker_of_face v Z
  exact no_three U dim hx hy hz f g k
    (LinearMap.mem_ker.mp (kf sx)) (py X rx xi nxy.symm f hf ef) (pz X rx xi nxz.symm f hf ef)
    (px Y ry yi nxy g hg eg) (LinearMap.mem_ker.mp (kg sy)) (pz Y ry yi nyz.symm g hg eg)
    (px Z rz zi nxz k hk ek) (py Z rz zi nyz k hk ek) (LinearMap.mem_ker.mp (kk sz))

end Barany
