import Wiener.VerifiedWindows
import Wiener.SmallGlobal

namespace Wiener.Paper
open Wiener.Trees.Tree

/-- Order convention d≥3. The k=0 value is unused. -/
def thresholdValue (k : Nat) : Nat :=
  if k=1 then 4 else if k=2 then 5 else if k≤7 then 2*k+2 else claimedThreshold k

/-- The threshold theorem as stated in the manuscript, with the minimum
taken over natural orders and unrooted uniqueness over all finite trees. -/
theorem exact_threshold (k : Nat) (positive : 1≤k) :
    LeastThreshold k (thresholdValue k) := by
  by_cases large : 24≤k
  · simpa [thresholdValue,show k≠1 by omega,show k≠2 by omega,show ¬k≤7 by omega] using exact_threshold_large k large
  · have small : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exact_threshold_one
    · exact exact_threshold_two
    · exact threshold_k3
    · exact threshold_k4
    · exact threshold_k5
    · exact threshold_k6
    · exact threshold_k7
    · exact threshold_k8
    · exact threshold_k9
    · exact threshold_k10
    · exact threshold_k11
    · exact threshold_k12
    · exact threshold_k13
    · exact threshold_k14
    · exact threshold_k15
    · exact Wiener.SmallFork.least_threshold 16 (by unfold Wiener.SmallFork.allowed; decide)
    · exact threshold_k17
    · exact Wiener.SmallFork.least_threshold 18 (by unfold Wiener.SmallFork.allowed; decide)
    · exact Wiener.SmallFork.least_threshold 19 (by unfold Wiener.SmallFork.allowed; decide)
    · exact Wiener.SmallFork.least_threshold 20 (by unfold Wiener.SmallFork.allowed; decide)
    · exact Wiener.SmallFork.least_threshold 21 (by unfold Wiener.SmallFork.allowed; decide)
    · exact Wiener.SmallFork.least_threshold 22 (by unfold Wiener.SmallFork.allowed; decide)
    · exact Wiener.SmallFork.least_threshold 23 (by unfold Wiener.SmallFork.allowed; decide)

end Wiener.Paper

