import Wiener.Reentry

namespace Wiener.Paper
open Wiener.Trees Wiener.Trees.Tree Wiener.Ties Wiener.Ends

def StrictlyBeaten (t : Tree) : Prop :=
  ∃ u : Tree, u.order=t.order ∧ u.diameter=t.diameter ∧ t.twiceW<u.twiceW

def ThreeArms (h : Nat) : Tree :=
  let a := stemStar h 2
  ((point.join a).join a).join a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exceptional_comparisons :
    (ThreeArms 3).order=19 ∧ (ThreeArms 3).diameter=10 ∧ (ThreeArms 3).twiceW=1752 ∧
    (balancedTree 9 10).twiceW=1720 ∧
    (ThreeArms 5).order=25 ∧ (ThreeArms 5).diameter=14 ∧ (ThreeArms 5).twiceW=4044 ∧
    (balancedTree 11 14).twiceW=4040 := by decide

theorem diameter_three_unique (k : Nat) (hk : 1≤k) : (balancedTree k 3).UniquelyMaximises := by
  apply unique_of_simple_ends k 3 hk (by decide)
  intro t ot dt opt
  obtain ⟨⟨a,as⟩,⟨b,bs⟩,⟨iso⟩⟩ := Wiener.Centre.central_ends t 1 1
    (by decide) (by decide) (by omega) opt
  have units (xs : List Unit) : xs=List.replicate xs.length () := by
    induction xs with
    | nil=>rfl
    | cons u xs ih=>cases u; simp [List.replicate_succ,←ih]
  have A : (a,as)=arm 0 as.length := by cases a; exact Prod.ext rfl (units as)
  have B : (b,bs)=arm 0 bs.length := by cases b; exact Prod.ext rfl (units bs)
  rw [A,B] at iso
  exact ⟨0,as.length,bs.length,⟨iso.trans (Wiener.EndCheck.joinArms 0 0 as.length bs.length)⟩⟩

private noncomputable def toBalanced (k d : Nat) (hd : 4≤d) :
    Iso (paperBroom k (d-4)) (balancedTree k d) := by
  have eq : d-4+1=d-3 := by omega
  simpa only [eq,balancedTree] using toPaperBroom k (d-4)

theorem below_transition (k d : Nat) (hk : 4≤k) (hd : 4≤d)
    (below : d+k+1<claimedThreshold k) : StrictlyBeaten (balancedTree k d) := by
  let iso := toBalanced k d hd
  have n := threshold_cast k
  obtain ⟨ob,os,db,ds,w⟩ := split_data k (d-4) hk
  exact ⟨paperSplit k (d-4),(os.trans ob.symm).trans iso.order_eq,
    (ds.trans db.symm).trans iso.diameter_eq,by rw [←iso.twiceW_eq]; omega⟩

theorem exceptional_boundary (k d : Nat) (hk : k=9 ∨ k=11)
    (boundary : k+d+1=claimedThreshold k) : StrictlyBeaten (balancedTree k d) := by
  obtain ⟨o₁,d₁,w₁,b₁,o₂,d₂,w₂,b₂⟩ := exceptional_comparisons
  rcases hk with rfl|rfl
  · have cut : claimedThreshold 9=20 := by decide
    have hd : d=10 := by omega
    subst d
    obtain ⟨o,dd⟩ := balanced_data 9 10 (by decide) (by decide)
    exact ⟨ThreeArms 3,by omega,by omega,by omega⟩
  · have cut : claimedThreshold 11=26 := by decide
    have hd : d=14 := by omega
    subst d
    obtain ⟨o,dd⟩ := balanced_data 11 14 (by decide) (by decide)
    exact ⟨ThreeArms 5,by omega,by omega,by omega⟩

theorem tied_boundary (k d : Nat) (hk : k=8 ∨ k=10 ∨ 12≤k)
    (boundary : k+d+1=claimedThreshold k) :
    (balancedTree k d).Maximises ∧ ¬(balancedTree k d).UniquelyMaximises := by
  let G := atBoundaryGap k
  have cast := threshold_cast k
  have gap := gap_formula k (by omega)
  change (G:Int)+k+5=_ at gap
  have hd : d=G+5 := by omega
  have info := PublishedBoundary.complete_boundary k hk
  let b := form G ((k-1)/2) (k/2) false false
  have mem : b∈representatives k := by
    by_cases h:k%2=1 <;> simp [b,G,representatives,h]
  have wb := (info.winners b mem).2.2
  have iso := unsplit_is_paper_broom k G (by omega)
  have paperB : Iso (paperBroom k (G+1)) (balancedTree k d) := by
    have su : G+1+1=d-3 := by omega
    simpa only [balancedTree,su] using toPaperBroom k (G+1)
  have fail := boundary_not_uniquely_maximising k (G+1) (by omega) (by omega) (by omega)
  exact ⟨(iso.trans paperB).maximises_iff.mp wb,fun unico=>fail ((unique_iff paperB).mpr unico)⟩

/-- The balanced broom's status at every diameter in the main formula's
domain. The boundary statement enumerates both exceptional parameters. -/
theorem all_diameters_status (k d : Nat) (hk : 8≤k) (hd : 3≤d) :
    let b := balancedTree k d
    (d=3 → b.UniquelyMaximises) ∧
    (4≤d → k+d+1<claimedThreshold k → StrictlyBeaten b) ∧
    (k+d+1=claimedThreshold k →
      if k=9 ∨ k=11 then StrictlyBeaten b else b.Maximises ∧ ¬b.UniquelyMaximises) ∧
    (claimedThreshold k≤k+d → b.UniquelyMaximises) := by
  dsimp only
  refine ⟨fun dd=>dd ▸ diameter_three_unique k (by omega),?_,?_,?_⟩
  · intro h before
    exact below_transition k d (by omega) h (by omega)
  · intro critical
    split
    · next h => exact exceptional_boundary k d h critical
    · next h => exact tied_boundary k d (by omega) critical
  · intro above
    have opt := (exact_threshold k (by omega)).1.2 (k+d) (by
      simpa [thresholdValue,show k≠1 by omega,show k≠2 by omega,show ¬k≤7 by omega] using above)
    rwa [show k+d-k=d by omega] at opt

end Wiener.Paper
