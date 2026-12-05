import Wiener.CompactReentry

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Paper
open Wiener.Fork (boundary)

private theorem beaten_not_unique {T : Tree} (h : StrictlyBeaten T) : ¬T.UniquelyMaximises := by
  intro opt
  obtain ⟨U,order,diam,score⟩ := h
  have upper := opt.1 U order diam
  omega

private theorem split_boundary_not_unique (k d : Nat) (hk : 4≤k) (hd : 5≤d)
    (hn : (k:Int)+d=boundary (halfDeficit k)) : ¬(balancedTree k d).UniquelyMaximises := by
  let j := d-4
  have hj : 0<j := by dsimp [j]; omega
  have hs : j+1=d-3 := by dsimp [j]; omega
  have iso : Iso (paperBroom k j) (balancedTree k d) := by
    simpa only [balancedTree,hs] using (toPaperBroom k j)
  intro win
  have h := boundary_not_uniquely_maximising k j hk hj (by dsimp [j]; change _=boundary (halfDeficit k); omega)
  exact h ((unique_iff iso).mpr win)

theorem small_failure_analytic (k d : Nat) (hk : k=6 ∨ k=7 ∨ k=8) (hd : 3≤d) :
    (balancedTree k d).UniquelyMaximises ↔ d=3 ∨ (if k=6 then 7 else if k=7 then 8 else 11)<d := by
  let bound : Nat := if k=6 then 7 else if k=7 then 8 else 11
  change _ ↔ d=3 ∨ bound<d
  have last : lastDiameter k=(bound:Int) := by
    rcases hk with rfl | rfl | rfl <;> decide
  have hk3 : 3≤k := by omega
  have hd' : (d:Int)≤lastDiameter k → d≠3 → ¬(balancedTree k d).UniquelyMaximises := by
    intro h hm
    have hC := threshold_cast k
    change (claimedThreshold k:Int)=boundary (halfDeficit k)+1 at hC
    by_cases below : (k:Int)+d<boundary (halfDeficit k)
    · exact beaten_not_unique (below_transition k d (by omega) (by omega) (by omega))
    by_cases atBoundary : (k:Int)+d=boundary (halfDeficit k)
    · have enough : 5≤d := by
        rcases hk with rfl | rfl | rfl
        · have e : boundary (halfDeficit 6)=13 := by decide
          omega
        · have e : boundary (halfDeficit 7)=13 := by decide
          omega
        · have e : boundary (halfDeficit 8)=19 := by decide
          omega
      exact split_boundary_not_unique k d (by omega) enough atBoundary
    have cases : k=7 ∧ (d=7 ∨ d=8) := by
      rcases hk with rfl | rfl | rfl
      · have e : boundary (halfDeficit 6)=13 := by decide
        have f : lastDiameter 6=7 := by decide
        omega
      · have e : boundary (halfDeficit 7)=13 := by decide
        have f : lastDiameter 7=8 := by decide
        omega
      · have e : boundary (halfDeficit 8)=19 := by decide
        have f : lastDiameter 8=11 := by decide
        omega
    obtain ⟨rfl,rfl | rfl⟩ := cases
    · exact beaten_not_unique reentryThree_failure
    · apply beaten_not_unique
      exact ⟨initialWitness 7,by decide,by decide,by decide⟩
  refine ⟨?_,?_⟩
  · intro win
    by_cases h : d=3
    · exact Or.inl h
    · exact Or.inr (by
        apply Classical.byContradiction
        intro hn
        exact hd' (by omega) h win)
  · rintro (rfl | h)
    · exact diameter_three_analytic k (by omega)
    · exact above_last_diameter k d hk3 (by omega)

theorem broom_polynomial_analytic (k d : Nat) (hk : k=6 ∨ k=7 ∨ k=8) (hd : 3≤d) :
    let n := (k:Int)+d
    6*(balancedTree k d).wienerIndex =
      if k=6 then n^3-55*n+222 else if k=7 then n^3-73*n+312 else n^3-97*n+456 := by
  have scaled : 6*(balancedTree k d).wienerIndex=3*(balancedTree k d).twiceW := by rw [twiceW_eq]; omega
  rw [scaled]
  obtain ⟨j,rfl⟩ : ∃ j, d=j+3 := ⟨d-3,by omega⟩
  rcases hk with rfl | rfl | rfl <;>
    simp only [balancedTree,doubleBroom,Nat.add_sub_cancel,three_twiceW_join,stem_twiceW,
      stem_transmission,stem_order,star_order,star_twiceW,star_transmission,Int.natCast_add] <;> grind

end Wiener.CompactV6
