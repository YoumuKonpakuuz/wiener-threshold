import Wiener.CompactThreshold

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Paper
open Wiener.Fork (boundary)

private theorem reentry_steps (j : Nat) (hj : 4≤j) :
    let d := 2*(j^2/4)+3
    claimedThreshold (2*j)=d+2*j+1 ∧
    claimedThreshold (2*j+1)=d+2*j+1 ∧ d+2*j+3<claimedThreshold (2*j+2) := by
  dsimp only
  have a : (2*j)/2=j := by omega
  have b : (2*j+1)/2=j := by omega
  have c : (2*j+2)/2=j+1 := by omega
  have sq : (j+2)^2=j^2+4*(j+1) := by grind
  have sq' : (j+1+2)^2=j^2+6*j+9 := by grind
  unfold claimedThreshold
  rw [a,b,c,sq',sq]
  omega

/-- Corollary 2 via the compact threshold and boundary proofs. -/
theorem fixed_diameter_reentry_analytic (j : Nat) (hj : 4≤j) :
    let d := 2*(j^2/4)+3
    let A := balancedTree (2*j) d
    let B := balancedTree (2*j+1) d
    let C := balancedTree (2*j+2) d
    A.Maximises ∧
      (∃ U : Tree, U.order=A.order ∧ U.diameter=A.diameter ∧ U.twiceW=A.twiceW ∧ ¬Nonempty (Iso A U)) ∧
      B.UniquelyMaximises ∧ StrictlyBeaten C := by
  dsimp only
  let d := 2*(j^2/4)+3
  obtain ⟨hA,hB,hC⟩ := reentry_steps j hj
  have large := Nat.mul_le_mul hj hj
  have hd : 4≤d := by dsimp [d]; rw [Nat.pow_two]; omega
  obtain ⟨hmax,tie⟩ := regular_boundary_tied (2*j) d (by omega) (by change claimedThreshold (2*j)=d+2*j+1 at hA; omega)
  refine ⟨hmax,tie,?_,below_transition _ d (by omega) hd hC⟩
  have h := (exact_threshold_analytic (2*j+1) (by omega)).1.2 (d+2*j+1)
  simp only [if_neg (show ¬2*j+1≤2 by omega), if_neg (show ¬2*j+1≤7 by omega)] at h
  have opt := h (by change claimedThreshold (2*j+1)=d+2*j+1 at hB; omega)
  simpa only [show d+2*j+1-(2*j+1)=d by omega] using opt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem order99_analytic :
    ∃ T : Tree, T.order=99 ∧ T.diameter=75 ∧ T.Maximises ∧ T.wienerIndex=148888 := by
  refine ⟨balancedTree 24 75,by decide,by decide,(regular_boundary_tied 24 75 (by omega) (by decide)).1,?_⟩
  have h : (balancedTree 24 75).twiceW=297776 := by decide
  rw [twiceW_eq] at h
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem order100_analytic :
    ∃ T : Tree, T.order=100 ∧ T.diameter=75 ∧ T.UniquelyMaximises ∧ T.wienerIndex=152662 := by
  refine ⟨balancedTree 25 75,by decide,by decide,above_last_diameter 25 75 (by omega) (by decide),?_⟩
  have h : (balancedTree 25 75).twiceW=305324 := by decide
  rw [twiceW_eq] at h
  omega

theorem all_diameters_analytic (k d : Nat) (hk : 8≤k) (hd : 3≤d) :
    let b := balancedTree k d
    (d=3 → b.UniquelyMaximises) ∧
    (4≤d → k+d+1<claimedThreshold k → StrictlyBeaten b) ∧
    (k+d+1=claimedThreshold k →
      if k=9 ∨ k=11 then StrictlyBeaten b else b.Maximises ∧ ¬b.UniquelyMaximises) ∧
    (claimedThreshold k≤k+d → b.UniquelyMaximises) := by
  dsimp only
  refine ⟨fun eq => eq ▸ diameter_three_analytic k (by omega),?_,?_,?_⟩
  · intro h before
    exact below_transition k d (by omega) h (by omega)
  · intro critical
    split
    · next h => exact exceptional_boundary k d h critical
    · next h =>
      obtain ⟨win,U,ho,hd,hw,hn⟩ := regular_boundary_tied k d (by omega) (by omega)
      exact ⟨win,fun unique => hn (unique.2 U ho hd hw)⟩
  · intro above
    have h2 : ¬k≤2 := by omega
    have h7 : ¬k≤7 := by omega
    have opt := (exact_threshold_analytic k (by omega)).1.2 (k+d) (by simpa [h2,h7] using above)
    simpa only [show k+d-k=d by omega] using opt

end Wiener.CompactV6
