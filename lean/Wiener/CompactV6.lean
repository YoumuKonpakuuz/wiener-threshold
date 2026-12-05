import Wiener.Status
import Wiener.Ties

/-! Candidate source for V6. NOT yet elaborated or kernel-checked.
The old tree model and the ordered-pair distance sum are unchanged. -/
namespace Wiener.CompactV6
open Wiener.Trees Wiener.Trees.Tree Wiener.Paper Wiener.Ties Wiener.Ends

/-- The eligible-end split representative, with the larger end on the right. -/
def allSplit (g k : Nat) : Tree :=
  form g ((k-1)/2) (k/2) (if k%2=1 then true else false) true

theorem allSplit_order (g k : Nat) (hk : 1≤k) :
    (allSplit g k).order=(g:Int)+k+5 := by
  unfold allSplit
  rw [form_order]
  omega

theorem allSplit_diameter (g k : Nat) (hk : 16≤k) :
    (allSplit g k).diameter=(g:Int)+5 := by
  unfold allSplit
  exact form_diameter _ _ _ _ _ (by intro h; omega) (by intro h; omega)

/-- Exact gain of splitting all eligible ends. This proves the value of the
candidate, NOT its global optimality. The factor is doubled for twiceW. -/
theorem allSplit_gain (g k : Nat) :
    (allSplit g k).twiceW-(form g ((k-1)/2) (k/2) false false).twiceW =
    (if k%2=1 then (4:Int) else 2) *
      (Wiener.Fork.boundary ((k/2:Nat):Int) -
        (form g ((k-1)/2) (k/2) false false).order) := by
  by_cases odd : k%2=1
  · have same : (k-1)/2=k/2 := by omega
    have h := toggle_left g ((k-1)/2) (k/2) true
    have h' := toggle_right g ((k-1)/2) (k/2) false
    have b : Wiener.Fork.boundary (((k-1)/2:Nat):Int) =
        Wiener.Fork.boundary ((k/2:Nat):Int) := by rw [same]
    rw [b] at h
    simp only [form_order] at h h'
    simp only [allSplit, if_pos odd, form_order]
    omega
  · have h := toggle_right g ((k-1)/2) (k/2) false
    simp only [allSplit, if_neg odd]
    omega

/-- Three arms with root-to-support lengths 2,2,3 and two leaves per support. -/
def reentryThreeWitness : Tree :=
  ((point.join (stemStar 1 2)).join (stemStar 1 2)).join (stemStar 2 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reentryThree_data :
    reentryThreeWitness.order=14 ∧ reentryThreeWitness.diameter=7 ∧
    reentryThreeWitness.twiceW=684 ∧ (balancedTree 7 7).twiceW=678 := by decide

theorem reentryThree_failure : StrictlyBeaten (balancedTree 7 7) := by
  obtain ⟨o,d,w,b⟩ := reentryThree_data
  obtain ⟨ob,db⟩ := balanced_data 7 7 (by decide) (by decide)
  exact ⟨reentryThreeWitness,by omega,by omega,by omega⟩

end Wiener.CompactV6
