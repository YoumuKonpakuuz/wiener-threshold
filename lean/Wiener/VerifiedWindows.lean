import Wiener.EndCases.K3
import Wiener.EndCases.K4
import Wiener.EndCases.K5
import Wiener.EndCases.K6
import Wiener.EndCases.K7
import Wiener.EndCases.K8
import Wiener.EndCases.K9
import Wiener.EndCases.K10
import Wiener.EndCases.K11
import Wiener.EndCases.K12
import Wiener.EndCases.K13
import Wiener.EndCases.K14
import Wiener.EndCases.K15
import Wiener.EndCases.K17
import Wiener.Window

namespace Wiener.Paper

theorem threshold_k3 : LeastThreshold 3 8 := by
  apply threshold_of_window 3 8 5 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=5 := by omega
    rcases cells with rfl
    exact Wiener.EndBounds.K3.D5.unique
  · intro n h
    exact initial_lower 3 n (by decide) h

theorem threshold_k4 : LeastThreshold 4 10 := by
  apply threshold_of_window 4 10 7 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=6 ∨ d=7 := by omega
    rcases cells with rfl | rfl
    · exact Wiener.EndBounds.K4.D6.unique
    · exact Wiener.EndBounds.K4.D7.unique
  · intro n h
    exact initial_lower 4 n (by decide) h

theorem threshold_k5 : LeastThreshold 5 12 := by
  apply threshold_of_window 5 12 9 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=7 ∨ d=8 ∨ d=9 := by omega
    rcases cells with rfl | rfl | rfl
    · exact Wiener.EndBounds.K5.D7.unique
    · exact Wiener.EndBounds.K5.D8.unique
    · exact Wiener.EndBounds.K5.D9.unique
  · intro n h
    exact initial_lower 5 n (by decide) h

theorem threshold_k6 : LeastThreshold 6 14 := by
  apply threshold_of_window 6 14 11 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=8 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
    rcases cells with rfl | rfl | rfl | rfl
    · exact Wiener.EndBounds.K6.D8.unique
    · exact Wiener.EndBounds.K6.D9.unique
    · exact Wiener.EndBounds.K6.D10.unique
    · exact Wiener.EndBounds.K6.D11.unique
  · intro n h
    exact initial_lower 6 n (by decide) h

theorem threshold_k7 : LeastThreshold 7 16 := by
  apply threshold_of_window 7 16 13 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 := by omega
    rcases cells with rfl | rfl | rfl | rfl | rfl
    · exact Wiener.EndBounds.K7.D9.unique
    · exact Wiener.EndBounds.K7.D10.unique
    · exact Wiener.EndBounds.K7.D11.unique
    · exact Wiener.EndBounds.K7.D12.unique
    · exact Wiener.EndBounds.K7.D13.unique
  · intro n h
    exact initial_lower 7 n (by decide) h

theorem threshold_k8 : LeastThreshold 8 20 := by
  apply threshold_of_window 8 20 15 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=12 ∨ d=13 ∨ d=14 ∨ d=15 := by omega
    rcases cells with rfl | rfl | rfl | rfl
    · exact Wiener.EndBounds.K8.D12.unique
    · exact Wiener.EndBounds.K8.D13.unique
    · exact Wiener.EndBounds.K8.D14.unique
    · exact Wiener.EndBounds.K8.D15.unique
  · intro n h
    exact eventual_lower 8 n (by decide) h

theorem threshold_k9 : LeastThreshold 9 20 := by
  apply threshold_of_window 9 20 17 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 := by omega
    rcases cells with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Wiener.EndBounds.K9.D11.unique
    · exact Wiener.EndBounds.K9.D12.unique
    · exact Wiener.EndBounds.K9.D13.unique
    · exact Wiener.EndBounds.K9.D14.unique
    · exact Wiener.EndBounds.K9.D15.unique
    · exact Wiener.EndBounds.K9.D16.unique
    · exact Wiener.EndBounds.K9.D17.unique
  · intro n h
    exact eventual_lower 9 n (by decide) h

theorem threshold_k10 : LeastThreshold 10 26 := by
  apply threshold_of_window 10 26 19 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=16 ∨ d=17 ∨ d=18 ∨ d=19 := by omega
    rcases cells with rfl | rfl | rfl | rfl
    · exact Wiener.EndBounds.K10.D16.unique
    · exact Wiener.EndBounds.K10.D17.unique
    · exact Wiener.EndBounds.K10.D18.unique
    · exact Wiener.EndBounds.K10.D19.unique
  · intro n h
    exact eventual_lower 10 n (by decide) h

theorem threshold_k11 : LeastThreshold 11 26 := by
  apply threshold_of_window 11 26 21 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=15 ∨ d=16 ∨ d=17 ∨ d=18 ∨ d=19 ∨ d=20 ∨ d=21 := by omega
    rcases cells with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Wiener.EndBounds.K11.D15.unique
    · exact Wiener.EndBounds.K11.D16.unique
    · exact Wiener.EndBounds.K11.D17.unique
    · exact Wiener.EndBounds.K11.D18.unique
    · exact Wiener.EndBounds.K11.D19.unique
    · exact Wiener.EndBounds.K11.D20.unique
    · exact Wiener.EndBounds.K11.D21.unique
  · intro n h
    exact eventual_lower 11 n (by decide) h

theorem threshold_k12 : LeastThreshold 12 34 := by
  apply threshold_of_window 12 34 23 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=22 ∨ d=23 := by omega
    rcases cells with rfl | rfl
    · exact Wiener.EndBounds.K12.D22.unique
    · exact Wiener.EndBounds.K12.D23.unique
  · intro n h
    exact eventual_lower 12 n (by decide) h

theorem threshold_k13 : LeastThreshold 13 34 := by
  apply threshold_of_window 13 34 25 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=21 ∨ d=22 ∨ d=23 ∨ d=24 ∨ d=25 := by omega
    rcases cells with rfl | rfl | rfl | rfl | rfl
    · exact Wiener.EndBounds.K13.D21.unique
    · exact Wiener.EndBounds.K13.D22.unique
    · exact Wiener.EndBounds.K13.D23.unique
    · exact Wiener.EndBounds.K13.D24.unique
    · exact Wiener.EndBounds.K13.D25.unique
  · intro n h
    exact eventual_lower 13 n (by decide) h

theorem threshold_k14 : LeastThreshold 14 42 := by
  apply threshold_of_window 14 42 28 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=28 := by omega
    rcases cells with rfl
    exact Wiener.EndBounds.K14.D28.unique
  · intro n h
    exact eventual_lower 14 n (by decide) h

theorem threshold_k15 : LeastThreshold 15 42 := by
  apply threshold_of_window 15 42 29 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=27 ∨ d=28 ∨ d=29 := by omega
    rcases cells with rfl | rfl | rfl
    · exact Wiener.EndBounds.K15.D27.unique
    · exact Wiener.EndBounds.K15.D28.unique
    · exact Wiener.EndBounds.K15.D29.unique
  · intro n h
    exact eventual_lower 15 n (by decide) h

theorem threshold_k17 : LeastThreshold 17 52 := by
  apply threshold_of_window 17 52 35 (by decide) (by decide) (by decide) (by decide)
  · intro d low high
    have cells : d=35 := by omega
    rcases cells with rfl
    exact Wiener.EndBounds.K17.D35.unique
  · intro n h
    exact eventual_lower 17 n (by decide) h

end Wiener.Paper

