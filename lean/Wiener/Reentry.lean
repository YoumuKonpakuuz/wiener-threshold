import Wiener.PublishedBoundary
import Wiener.AllThresholds

namespace Wiener.Paper
open Wiener.Trees Wiener.Trees.Tree Wiener.Ties

def reentryDiameter (j : Nat) := 2*(j^2/4)+3

private theorem threshold_steps (j : Nat) (hj : 4≤j) :
    claimedThreshold (2*j)=reentryDiameter j+2*j+1 ∧
    claimedThreshold (2*j+1)=claimedThreshold (2*j) ∧
    reentryDiameter j+2*j+3<claimedThreshold (2*j+2) := by
  have a : (2*j)/2=j := by omega
  have b : (2*j+1)/2=j := by omega
  have c : (2*j+2)/2=j+1 := by omega
  have sq : (j+2)^2=j^2+4*(j+1) := by grind
  have sq' : (j+1+2)^2=j^2+6*j+9 := by grind
  unfold claimedThreshold reentryDiameter
  rw [a,b,c,sq',sq]
  omega

private noncomputable def paperVsBalanced (k d : Nat) (hd : 4≤d) :
    Iso (paperBroom k (d-4)) (balancedTree k d) := by
  have eq : d-4+1=d-3 := by omega
  simpa only [eq,balancedTree] using toPaperBroom k (d-4)

private theorem balanced_at_boundary (k d : Nat) (hk : k=8 ∨ k=10 ∨ 12≤k) (hd : 5≤d)
    (ho : d+k+1=claimedThreshold k) : (balancedTree k d).Maximises := by
  have info := PublishedBoundary.complete_boundary k hk
  let G := atBoundaryGap k
  let b := form G ((k-1)/2) (k/2) false false
  have mem : b∈representatives k := by
    by_cases h : k%2=1 <;> simp [b,G,representatives,h]
  have wb := (info.winners b mem).2.2
  have gap : G+5=d := by dsimp [G,atBoundaryGap]; omega
  have bridge : Iso b (balancedTree k d) := by
    have e := (unsplit_is_paper_broom k G (by omega)).trans (toPaperBroom k (G+1))
    have z : G+1+1=d-3 := by omega
    simpa only [b,z,balancedTree] using e
  exact bridge.maximises_iff.mp wb

/-- Equality in the first cell includes an explicitly nonisomorphic
co-winner; in the third cell the split tree strictly increases the sum
of distances at the same order and diameter. -/
theorem fixed_diameter_reentry_v6 (j : Nat) (hj : 4≤j) :
    let d := reentryDiameter j
    let A := balancedTree (2*j) d
    let B := balancedTree (2*j+1) d
    let C := balancedTree (2*j+2) d
    A.Maximises ∧
    (∃ U : Tree, U.order=A.order ∧ U.diameter=A.diameter ∧ U.twiceW=A.twiceW ∧
      ¬Nonempty (Iso A U)) ∧
    B.UniquelyMaximises ∧
      ∃ V : Tree, V.order=C.order ∧ V.diameter=C.diameter ∧ C.twiceW<V.twiceW := by
  let d := reentryDiameter j
  have sq := Nat.mul_le_mul hj hj
  have hd : 5≤d := by dsimp [d,reentryDiameter]; rw [Nat.pow_two]; omega
  obtain ⟨a,b,c⟩ := threshold_steps j hj
  change claimedThreshold (2*j)=d+2*j+1 at a
  change d+2*j+3<claimedThreshold (2*j+2) at c
  have win := balanced_at_boundary (2*j) d (by omega) hd a.symm
  refine ⟨win,?_,?_,?_⟩
  · let eq := paperVsBalanced (2*j) d (by omega)
    have n := threshold_cast (2*j)
    have hb : ((d-4:Nat):Int)+4+(2*j:Nat)=Wiener.Fork.boundary (((2*j)/2:Nat):Int) := by
      omega
    obtain ⟨o,v,w,dist⟩ := boundary_witness (2*j) (d-4) (by omega) (by omega) hb
    exact ⟨paperSplit (2*j) (d-4),o.trans eq.order_eq,v.trans eq.diameter_eq,
      w.trans eq.twiceW_eq,fun ⟨f⟩=>dist ⟨eq.trans f⟩⟩
  · have th := exact_threshold (2*j+1) (by omega)
    have value : thresholdValue (2*j+1)=claimedThreshold (2*j+1) := by
      simp only [thresholdValue,if_neg (show 2*j+1≠1 by omega),
        if_neg (show 2*j+1≠2 by omega),if_neg (show ¬2*j+1≤7 by omega)]
    have h := th.1.2 (d+2*j+1) (by rw [value,b,a]; omega)
    rwa [show d+2*j+1-(2*j+1)=d by omega] at h
  · let eq := paperVsBalanced (2*j+2) d (by omega)
    have n := threshold_cast (2*j+2)
    have before : ((d-4:Nat):Int)+4+(2*j+2:Nat)<Wiener.Fork.boundary (((2*j+2)/2:Nat):Int) := by
      omega
    obtain ⟨ob,os,db,ds,w⟩ := split_data (2*j+2) (d-4) (by omega)
    refine ⟨paperSplit (2*j+2) (d-4),(os.trans ob.symm).trans eq.order_eq,
      (ds.trans db.symm).trans eq.diameter_eq,?_⟩
    rw [←eq.twiceW_eq]
    omega

/-- Compatibility with the original audited declaration. -/
theorem fixed_diameter_reentry (j : Nat) (hj : 6≤j) :
    let d := reentryDiameter j
    let A := balancedTree (2*j) d
    let B := balancedTree (2*j+1) d
    let C := balancedTree (2*j+2) d
    A.Maximises ∧
    (∃ U : Tree, U.order=A.order ∧ U.diameter=A.diameter ∧ U.twiceW=A.twiceW ∧
      ¬Nonempty (Iso A U)) ∧
    B.UniquelyMaximises ∧
      ∃ V : Tree, V.order=C.order ∧ V.diameter=C.diameter ∧ C.twiceW<V.twiceW :=
  fixed_diameter_reentry_v6 j (by omega)

end Wiener.Paper
