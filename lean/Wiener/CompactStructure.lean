import Wiener.CompactArithmetic
import Wiener.Centre

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends
open Wiener.Fork (boundary)

theorem central_join_diameter (h j : Nat) (e : End h) (f : End j)
    (hj : h ≤ j+1) (hh : j ≤ h+1) :
    ((toTree h e).join (toTree j f)).diameter=(h:Int)+1+j := by
  have h₁ := diameter_height (toTree h e)
  have h₂ := diameter_height (toTree j f)
  simp only [diameter, height_toTree] at *
  omega

/-- The local-budget lemma applied to an actual uniform central side.
The two heights may differ by one, as at even diameter. -/
theorem local_budget_of_fork {h j u a b : Nat} {e : End h} {f : End j}
    (hj : h ≤ j+1) (hh : j ≤ h+1) (fork : HasFork u a b h e)
    (hm : ((toTree h e).join (toTree j f)).Maximises) :
    let n := ((toTree h e).join (toTree j f)).order
    let x := (a:Int)+1
    let y := (b:Int)+1
    let p := (u:Int)+2
    let c := x+y+p-2
    3*p*n ≤ budgetNumerator (x+y) p ∧ n ≤ boundary c ∧
      c ≤ (size h e:Int)-(h+1) ∧
      (n=boundary c → p=2 ∧ x≤y+1 ∧ y≤x+1) := by
  dsimp only
  obtain ⟨merged,change⟩ := fork.merge
  have chg := change.join_left (toTree j f)
  have hdiam : ((toTree h merged).join (toTree j f)).diameter = ((toTree h e).join (toTree j f)).diameter := by
    rw [central_join_diameter h j merged f hj hh,central_join_diameter h j e f hj hh]
  have hb := chg.nonpositive (hm _ chg.count hdiam)
  obtain ⟨lo,hi,eq⟩ := local_budget _ _ _ _ (by omega) (by omega) (by omega) hb
  have cost := fork.budget
  exact ⟨lo,hi,by omega,eq⟩

end Wiener.CompactV6
