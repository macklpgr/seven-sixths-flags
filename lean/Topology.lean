import Borsuk
import TauCeti.Topology.BorsukUlam

/-! The odd-map form on a finite product, from the Tau Ceti contributors'
antipodal coincidence theorem. See TauCeti/README.md for provenance. -/
namespace Seven

theorem borsuk : Borsuk := by
  intro I J _ _ dim F cont odd
  have h : Module.finrank ℝ (J → ℝ) < Module.finrank ℝ (I → ℝ) := by simpa using dim
  obtain ⟨x,hx⟩ := TauCeti.borsuk_ulam (fun _ => h) zero_le_one cont.domRestrict
  refine ⟨x.val,x.property,?_⟩
  change F (-x.val) = F x.val at hx
  rw [odd x.val x.property] at hx
  funext j
  have e : -(F x.val j) = F x.val j := congrFun hx j
  change F x.val j = 0
  linarith

end Seven
