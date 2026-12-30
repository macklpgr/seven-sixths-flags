import Five.Band
import Mathlib.Tactic.IntervalCases

/-! The exact multiplicity of an edge in a three-face. -/
noncomputable section
open scoped Classical
open Finset Module Kalai
namespace Barany
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] (g : Grading L 6)

def fiber (z : L × L) :=
  mids ⊥ z.1 ×ˢ (mids z.1 z.2 ×ˢ mids z.2 ⊤)

theorem fiber_size (z : L × L) (hz : z ∈ band g) : (fiber z).card = 8 := by
  rcases z with ⟨a,b⟩
  obtain ⟨ha,hb,h⟩ := (band_iff g).mp hz
  have rb := g.bot
  have rt := g.top
  simp only [fiber,card_product]
  rw [mid_count (g:=g) bot_le (by omega),mid_count (g:=g) h (by omega),
      mid_count (g:=g) le_top (by omega)]

def entry (C : g.Flag) : L × L := (C.get 2,C.get 4)
theorem entry_in (C : g.Flag) : entry g C ∈ band g :=
  (band_iff g).mpr ⟨C.rank (by decide),C.rank (by decide),C.mono (by decide)⟩

def oddPart (C : g.Flag) : L × L × L := (C.get 1,C.get 3,C.get 5)
theorem odd_in (C : g.Flag) : oddPart g C ∈ fiber (entry g C) := by
  simp only [oddPart,fiber,entry,mem_product,mid_iff]
  refine ⟨⟨?_,C.strict (by decide) (by decide)⟩,
    ⟨C.strict (by decide) (by decide),C.strict (by decide) (by decide)⟩,
    C.strict (by decide) (by decide),?_⟩
  · simpa using C.strict (i:=0) (j:=1) (by decide) (by decide)
  · simpa using C.strict (i:=5) (j:=6) (by decide) (by decide)

theorem fiber_count (z : L × L) (hz : z ∈ band g) :
    (univ.filter (fun C : g.Flag => entry g C = z)).card = 8 := by
  rw [← fiber_size g z hz]
  refine card_bij (fun C _ => oddPart g C) ?_ ?_ ?_
  · intro C h
    rw [← (mem_filter.mp h).2]
    exact odd_in g C
  · intro C h D k e
    have f := (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
    simp only [entry,oddPart,Prod.mk.injEq] at f e
    apply Grading.Flag.ext
    intro i hi
    interval_cases i <;> simp only [Grading.Flag.bot,Grading.Flag.top,f.1,f.2,e.1,e.2.1,e.2.2]
  rcases z with ⟨a,b⟩
  obtain ⟨ha,hb,hab⟩ := (band_iff g).mp hz
  rintro ⟨v,x,y⟩ hh
  simp only [fiber,mem_product] at hh
  obtain ⟨hv,hx,hy⟩ := hh
  have rb := g.bot
  have rt := g.top
  have rv := mid_rank (g:=g) hv (by omega)
  have rx := mid_rank (g:=g) hx (by omega)
  have ry := mid_rank (g:=g) hy (by omega)
  obtain ⟨h0,h1⟩ := mid_iff.mp hv
  obtain ⟨h2,h3⟩ := mid_iff.mp hx
  obtain ⟨h4,h5⟩ := mid_iff.mp hy
  let f : ℕ → L
    | 0 => ⊥
    | 1 => v
    | 2 => a
    | 3 => x
    | 4 => b
    | 5 => y
    | _ => ⊤
  have hf (i : ℕ) (h : i < 6) : f i ≤ f (i+1) := by
    interval_cases i
    · exact h0.le
    · exact h1.le
    · exact h2.le
    · exact h3.le
    · exact h4.le
    · exact h5.le
  have he (i : ℕ) (h : i ≤ 6) : g.rk (f i) = i := by
    interval_cases i <;> simp only [f] <;> omega
  refine ⟨Grading.Flag.ofFun f hf he,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rfl
  · rfl

theorem flags_eq : g.flags = 8 * (band g).card := by
  have h := sum_card_fiberwise_eq_card_filter univ (band g) (entry g)
  rw [filter_true_of_mem (fun C _ => entry_in g C),card_univ,sum_const_nat (fiber_count g)] at h
  exact h.symm.trans (Nat.mul_comm _ _)
end Barany
