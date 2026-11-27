import Wiener.Merge
import Wiener.Diameter
import Wiener.Fork

namespace Wiener.Trees.Tree

/-- Optimisation over the full inductive tree universe at the same order
and diameter. Rooting and join order are unrestricted. -/
def Maximises (T : Wiener.Trees.Tree) : Prop :=
  ∀ U : Wiener.Trees.Tree, U.order = T.order → U.diameter = T.diameter →
    U.twiceW ≤ T.twiceW

theorem stem_height (h t : Nat) (ht : 0 < t) :
    (stemStar h t).height = (h:Int)+1 := by
  induction h with
  | zero =>
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1, by omega⟩
    simp [stemStar]
  | succ h ih =>
    simp only [stemStar, height, ih, Int.natCast_succ]
    omega

theorem stem_diameter_le (h t : Nat) (ht : 0 < t) :
    (stemStar h t).diameter ≤ (h:Int)+2 := by
  induction h with
  | zero => exact star_diameter_le t
  | succ h ih =>
    simp only [stemStar, diameter, height, stem_height h t ht, Int.natCast_succ]
    omega

/-- The opposite side has at least as long a route from the fork as each
fork arm. Both arms have nonempty leaf sets. Under these geometric
hypotheses the actual largest vertex distance is conserved. -/
theorem merge_preserves_diameter (X : Wiener.Trees.Tree) (h x y : Nat)
    (hx : 0 < x) (hy : 0 < y) (hX : (h:Int)+2 ≤ X.height) :
    (merged X h x y).diameter = (forked X h x y).diameter := by
  have hplus : 0 < x+y+(h+1) := by omega
  have h₁ := stem_diameter_le h x hx
  have h₂ := stem_diameter_le h y hy
  have h₃ := stem_diameter_le h (x+y+(h+1)) hplus
  simp only [merged, forked, diameter, height, stem_height h x hx,
    stem_height h y hy, stem_height h (x+y+(h+1)) hplus]
  omega

/-- An extremal tree that exhibits this terminal fork, with the stated
geometric height and vertex budget, must have many terminal leaves. Equality
forces the transition order, the shortest possible arms, and balanced leaf
counts. The competing tree and its exact score are constructed here. -/
theorem extremal_fork_budget (X : Wiener.Trees.Tree) (h x y : Nat) (m : Int)
    (hm : 12 ≤ m) (hn : Wiener.Fork.boundary m ≤ (forked X h x y).order)
    (hx : 0 < x) (hy : 0 < y) (hX : (h:Int)+2 ≤ X.height)
    (budget : (x:Int)+(y:Int)+(h:Int) ≤ 2*m)
    (opt : (forked X h x y).Maximises) :
    m ≤ (x:Int)+(y:Int) ∧ ((x:Int)+(y:Int) = m →
      (forked X h x y).order = Wiener.Fork.boundary m ∧ h = 0 ∧ x ≤ y+1 ∧ y ≤ x+1) := by
  let n := (forked X h x y).order
  let c := (h:Int)+1
  let P := 3*n*(c+1) - 5 - 12*(x:Int)*(y:Int) - 12*((x:Int)+(y:Int))*c -
    10*c^2 - 3*c
  have gain := merge_wiener X h x y
  change 3*((merged X h x y).twiceW - (forked X h x y).twiceW) = c*P at gain
  have h₁ := opt (merged X h x y) (merge_preserves_order X h x y)
      (merge_preserves_diameter X h x y hx hy hX)
  have hc : 0 < c := by dsimp [c]; omega
  have hP : P ≤ 0 := by
    by_cases za : 0 < P
    · have z := Int.mul_pos hc za
      omega
    · omega
  have hineq : 3*n*((h:Int)+2) ≤ 5+12*(x:Int)*(y:Int)+
      12*((x:Int)+(y:Int))*(((h:Int)+2)-1)+10*(((h:Int)+2)-1)^2+3*(((h:Int)+2)-1) := by
    dsimp [P,c] at hP
    grind
  have facts := Wiener.Fork.fork_budget m n x y ((h:Int)+2) hm hn
    (by omega) (by omega) (by omega) (by omega) hineq
  refine ⟨facts.1, fun heq => ?_⟩
  obtain ⟨hord,hshort,hxy,hyx⟩ := facts.2 heq
  exact ⟨hord, by omega, by omega, by omega⟩

end Wiener.Trees.Tree
