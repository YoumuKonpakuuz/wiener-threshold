import Wiener.CompactLevelTrees
import Wiener.Centre
import Wiener.Optimum

namespace Wiener.CompactV6.Levels

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

def rawEvenCells : List (Nat × Nat × Nat) :=
  (evenWinners.filter fun (_,d,_,_) => d != 10).map fun (k,d,w,_) => (k,d,w)

def rawOddCells : List (Nat × Nat × Nat) := oddWinners.map fun (k,d,w,_) => (k,d,w)

private def evenBounds (k d w : Nat) : Bool :=
  decide (1≤k ∧ 4≤d ∧ d%2=0) && (evenProfiles k d).all fun L => decide (profileUpperInt (k+d) L≤w)

private def oddBounds (k d w : Nat) : Bool :=
  decide (1≤k ∧ 5≤d ∧ d%2=1) && (List.range k).all (fun a =>
    let b := k-1-a
    (oddProfiles d a).all fun L => (oddProfiles d b).all fun R =>
      decide (profileUpperInt (k+d) L + profileUpperInt (k+d) R +
        ((d/2+1+a:Nat):Int)*((d/2+1+b:Nat):Int)≤w))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem raw_cells_check :
    rawEvenCells.all (fun (k,d,w) => evenBounds k d w)=true ∧
    rawOddCells.all (fun (k,d,w) => oddBounds k d w)=true := by decide

theorem early_even_upper (k d w : Nat) (cell : (k,d,w) ∈ rawEvenCells)
    (T : Tree) (order : T.order=(k:Int)+d) (diameter : T.diameter=(d:Int)) (opt : T.Maximises) :
    T.wienerIndex≤w := by
  have chk := List.all_eq_true.mp raw_cells_check.1 _ cell
  change evenBounds k d w=true at chk
  unfold evenBounds at chk
  obtain ⟨dim,finite⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨hk,hd,parity⟩ := of_decide_eq_true dim
  let j := d/2-1
  have hD : T.diameter=((j+1:Nat):Int)+1+(j:Int) := by dsimp [j]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (j+1) j (by omega) (by omega) hD opt
  let E : End (j+1) := (f,e.1::e.2)
  have hex : toTree (j+1) E=(toTree (j+1) e).join (toTree j f) := rfl
  have hsize := iso.order_eq
  rw [←hex,order_toTree,order] at hsize
  have n : size (j+1) E-1-2*(j+1)=k-1 := by dsimp [j] at *; omega
  obtain ⟨inc,hi,repr⟩ := side_profile j E 2 (by simp [E,children])
  rw [n] at hi
  have hP : profile (sideLayers (j+1) E) ∈ evenProfiles k d := by
    unfold evenProfiles
    refine List.mem_map.mpr ⟨inc,?_,repr.symm⟩
    have h : j+1=d/2 := by dsimp [j]; omega
    rw [←h]
    exact hi
  have hcert := of_decide_eq_true (List.all_eq_true.mp finite _ hP)
  have hCut := side_layer_scalar_bound ((k:Int)+d) j E
  have hW := iso.twiceW_eq
  rw [←hex,twiceW_eq,twiceW_eq,wienerIndex_eq_edgeCutSum (toTree _ E),order_toTree,←hsize] at hW
  omega

theorem early_odd_upper (k d w : Nat) (cell : (k,d,w) ∈ rawOddCells)
    (T : Tree) (order : T.order=(k:Int)+d) (diameter : T.diameter=(d:Int)) (opt : T.Maximises) :
    T.wienerIndex≤w := by
  have chk := List.all_eq_true.mp raw_cells_check.2 _ cell
  change oddBounds k d w=true at chk
  unfold oddBounds at chk
  obtain ⟨dim,finite⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨hk,hd,parity⟩ := of_decide_eq_true dim
  let j := d/2-1
  have hD : T.diameter=((j+1:Nat):Int)+1+(j+1:Nat) := by dsimp [j]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (j+1) (j+1) (by omega) (by omega) hD opt
  let a := size (j+1) e-(j+2)
  let b := size (j+1) f-(j+2)
  have hpa := path_fits (j+1) e
  have hpb := path_fits (j+1) f
  have ho := iso.order_eq
  rw [order,order_join,order_toTree,order_toTree] at ho
  have hcounts : a+b=k-1 := by dsimp [a,b]; omega
  have hj : j+1=d/2 := by dsimp [j]; omega
  obtain ⟨le,hle,reprL⟩ := side_profile j e 1 (by simp [children])
  obtain ⟨ri,hri,reprR⟩ := side_profile j f 1 (by simp [children])
  have ea : size (j+1) e-1-1*(j+1)=a := by dsimp [a]; omega
  have eb : size (j+1) f-1-1*(j+1)=b := by dsimp [b]; omega
  rw [ea,hj] at hle
  rw [eb,hj] at hri
  have al : a∈List.range k := List.mem_range.mpr (by omega)
  have bl : k-1-a=b := by omega
  have checked := List.all_eq_true.mp finite a al
  rw [bl] at checked
  have left : profile (sideLayers (j+1) e) ∈ oddProfiles d a := List.mem_map.mpr ⟨le,hle,reprL.symm⟩
  have right : profile (sideLayers (j+1) f) ∈ oddProfiles d b := List.mem_map.mpr ⟨ri,hri,reprR.symm⟩
  have hb := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked _ left) _ right)
  have eA : d/2+1+a=size (j+1) e := by dsimp [a]; omega
  have eB : d/2+1+b=size (j+1) f := by dsimp [b]; omega
  rw [eA,eB] at hb
  have hL := side_layer_scalar_bound ((k:Int)+d) j e
  have hR := side_layer_scalar_bound ((k:Int)+d) j f
  have hW := iso.twiceW_eq
  rw [twiceW_eq,twiceW_eq,wienerIndex_eq_edgeCutSum (Tree.join ..),order_join,order_toTree,order_toTree,
    ←ho,edgeCutSum_join,order_toTree] at hW
  have hterm : (size (j+1) f:Int)*((k:Int)+d-(size (j+1) f:Int))=
      (size (j+1) e:Int)*(size (j+1) f:Int) := by rw [ho]; grind
  rw [hterm] at hW
  omega

/-- A centre or central side with unary chains and the specified terminal leaf counts. -/
def chainSupports (height : Nat) (counts : List Nat) : Tree :=
  plant (stemStar (height-2)) counts

def earlyWitness (k d : Nat) : Tree :=
  let C := chainSupports (d/2)
  match k,d with
  | 6,4 => C [2,2,2]
  | 6,5 => (C [2]).join (C [2,2])
  | 6,6 => C [1,2,2]
  | 7,4 => C [2,2,3]
  | 7,5 => (C [3]).join (C [2,2])
  | 7,6 => C [2,2,2]
  | 7,7 => (C [2]).join (C [2,2])
  | 8,4 => C [2,3,3]
  | 8,5 => (C [3]).join (C [2,3])
  | 8,6 => C [2,2,3]
  | 8,7 => (C [3]).join (C [2,2])
  | 8,8 => C [2,2,2]
  | 8,9 => (C [2]).join (C [2,2])
  | _,_ => point

private abbrev witnessData (k d w : Nat) : Prop :=
  let T := earlyWitness k d
  T.order=(k:Int)+d ∧ T.diameter=(d:Int) ∧ T.twiceW=2*(w:Int)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem witness_checks :
    (rawEvenCells++rawOddCells).all (fun (k,d,w) => decide (witnessData k d w))=true := by decide

/-- Exact maxima in the thirteen cells whose upper bounds are attained
without the extra adjacent-level corrections of `(8,10)`. -/
theorem early_exact_scores (k d w : Nat) (cell : (k,d,w) ∈ rawEvenCells ∨ (k,d,w) ∈ rawOddCells) :
    let T := earlyWitness k d
    T.order=(k:Int)+d ∧ T.diameter=(d:Int) ∧ T.wienerIndex=(w:Int) ∧ T.Maximises := by
  have member := List.mem_append.mpr cell
  have chk := List.all_eq_true.mp witness_checks (k,d,w) member
  obtain ⟨order,diameter,score⟩ := of_decide_eq_true chk
  dsimp only at order diameter score ⊢
  have h := score
  rw [twiceW_eq] at h
  have hw : (earlyWitness k d).wienerIndex=(w:Int) := by omega
  refine ⟨order,diameter,hw,?_⟩
  obtain ⟨T,ot,dt,mx⟩ := maximiser_exists (earlyWitness k d)
  have hBound : T.wienerIndex≤w :=
    cell.elim (fun c => early_even_upper k d w c T (ot.trans order) (dt.trans diameter) mx)
      (fun c => early_odd_upper k d w c T (ot.trans order) (dt.trans diameter) mx)
  have lower := mx _ ot.symm dt.symm
  have twiceT := twiceW_eq T
  have he : T.twiceW=(earlyWitness k d).twiceW := by omega
  exact transfer_maximises ot dt he mx

end Wiener.CompactV6.Levels
