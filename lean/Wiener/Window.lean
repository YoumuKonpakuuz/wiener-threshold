import Wiener.Initial

namespace Wiener.Paper
open Wiener.Trees.Tree

/-- A finite window of actual uniqueness certificates plus the affine
tail closes *all subsequent orders*. -/
theorem threshold_of_window (k N D : Nat) (hk : 2≤k) (domain : k+3≤N)
    (endOk : N-k≤D) (sep : 2*k-1≤D)
    (window : ∀ d : Nat, N-k≤d → d≤D → (balancedTree k d).UniquelyMaximises)
    (lower : ∀ n : Nat, Eventual k n → N≤n) : LeastThreshold k N := by
  refine ⟨⟨domain,?_⟩,lower⟩
  intro n start
  by_cases near : n-k≤D
  · exact window (n-k) (by omega) near
  · exact tail_after_maximum k D (n-k) hk sep (by omega) (window D endOk (Nat.le_refl _)).1

end Wiener.Paper
