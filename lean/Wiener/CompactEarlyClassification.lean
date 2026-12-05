import Wiener.CompactEvenCompatibility
import Wiener.CompactEquality
import Wiener.ExceptionShapes

namespace Wiener.CompactV6.Levels

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends
open Wiener.Exceptions (winners score normalized normalized_iso shapeMatch matches_iso)
open Wiener.EndCheck (stats stats_eq)

private def supports (L : List Nat) := L.headD 0
private def leaves (L : List Nat) := L.getLastD 0

private def countsFor (L : List Nat) : List Nat :=
  let q := supports L
  let t := leaves L
  List.replicate (q-t%q) (t/q) ++ List.replicate (t%q) (t/q+1)

private def profileTree (h : Nat) (L : List Nat) := chainSupports h (countsFor L)

private def supportOK (h : Nat) (L : List Nat) : Bool :=
  let q := supports L
  let t := leaves L
  let cs := countsFor L
  (decide (L=List.replicate (h-1) q ++ [t] ∧ cs.length=q ∧ cs.sum=t)) &&
    cs.all (fun c => decide (c+1=(q+t)/q ∨ c+1=(q+t)/q+1))

private theorem profile_chain (j : Nat) (e : End (j+2)) (n : Int) (L : List Nat)
    (p : profile (sideLayers (j+2) e)=L) (ok : supportOK (j+2) L=true)
    (eqn : edgeCutSum n (toTree (j+2) e)=profileUpperInt n L) :
    Nonempty (RootIso (toTree (j+2) e) (profileTree (j+2) L)) := by
  obtain ⟨hr,hcounts⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨shape,nl,sm⟩ := of_decide_eq_true hr
  have wh : j+2-1=j+1 := by omega
  rw [wh] at shape
  have z : SupportCounts (supports L) (leaves L) (countsFor L) :=
    ⟨nl,sm,fun c hc => of_decide_eq_true (List.all_eq_true.mp hcounts c hc)⟩
  have iso := side_eq_chainSupports_aux j e (supports L) (leaves L) n (countsFor L)
    (p.trans shape) (by rw [p]; exact eqn) z
  simpa [profileTree,chainSupports] using iso

def appendixCells : List (Nat × Nat) :=
  [(6,4),(6,5),(6,6),(6,7),(7,4),(7,5),(7,6),(7,7),(7,8),
   (8,4),(8,5),(8,6),(8,7),(8,8),(8,9),(8,10),(8,11)]

theorem appendix_cells_iff {k d : Nat} : (k,d)∈appendixCells ↔ Wiener.Exceptions.exceptional k d := by
  constructor
  · intro cell
    simp only [appendixCells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cell
    rcases cell with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [Wiener.Exceptions.exceptional]
  · rintro (⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩) <;> simp [appendixCells] <;> omega

private def appendixDataOK (k d : Nat) : Bool :=
    !((winners k d).isEmpty) && (winners k d).all (fun t =>
      decide ((stats t).order=(k:Int)+d ∧ t.diameter=(d:Int) ∧ (stats t).w2=2*score k d))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem appendix_data_check {k d : Nat} (cell : (k,d)∈appendixCells) : appendixDataOK k d=true := by
  simp only [appendixCells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cell
  rcases cell with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide

set_option maxHeartbeats 2000000 in
theorem appendix_winner_data {k d : Nat} (cell : (k,d)∈appendixCells) {t : Tree}
    (mem : t∈winners k d) : t.order=(k:Int)+d ∧ t.diameter=(d:Int) ∧ t.twiceW=2*score k d := by
  have h := appendix_data_check cell
  unfold appendixDataOK at h
  have hd := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t mem)
  simpa only [stats_eq] using hd

theorem appendix_winner_exists {k d : Nat} (cell : (k,d)∈appendixCells) : ∃ t, t∈winners k d := by
  have h := appendix_data_check cell
  unfold appendixDataOK at h
  have h := (Bool.and_eq_true_iff.mp h).1
  cases hL : winners k d with
  | nil => simp [hL] at h
  | cons t ts => exact ⟨t,by simp⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem appendix_distinct_check : appendixCells.all (fun z =>
    decide (((winners z.1 z.2).map (fun t => t.pairCount 2)).Nodup))=true := by decide

/-- The listed representatives are pairwise distinct by an isomorphism invariant. -/
theorem appendix_distinct {k d : Nat} (cell : (k,d)∈appendixCells) :
    (winners k d).Pairwise (fun t u => ¬Nonempty (Iso t u)) := by
  have h := of_decide_eq_true (List.all_eq_true.mp appendix_distinct_check _ cell)
  change ((winners k d).map (fun t => t.pairCount 2)).Pairwise (fun a b => a≠b) at h
  rw [List.pairwise_map] at h
  exact h.imp (fun ne ⟨iso⟩ => ne (iso.pairCount_eq 2))

private def evenRowOK (k d w : Nat) (ps : List (List Nat)) : Bool :=
  decide ((k,d)∈appendixCells ∧ 1≤k ∧ 4≤d ∧ d%2=0 ∧ score k d=w) &&
  (evenProfiles k d).all (fun L => decide (evenUpperInt k d L≤w ∧
    ((w:Int)≤evenUpperInt k d L → L∈ps ∧ profileUpperInt (k+d) L≤w))) &&
  ps.all (fun L => supportOK (d/2) L && (winners k d).any
    (fun t => decide (normalized (profileTree (d/2) L)=normalized t)))

private def oddRowOK (k d w : Nat) (ps : List (List Nat × List Nat)) : Bool :=
  decide ((k,d)∈appendixCells ∧ 1≤k ∧ 5≤d ∧ d%2=1 ∧ score k d=w) &&
  (List.range k).all (fun a => let b := k-1-a
    (oddProfiles d a).all (fun L => (oddProfiles d b).all (fun R =>
      let u := profileUpperInt (k+d) L + profileUpperInt (k+d) R +
        ((d/2+1+a:Nat):Int)*((d/2+1+b:Nat):Int)
      decide (u≤w ∧ ((w:Int)≤u → (L,R)∈ps ∨ (R,L)∈ps))))) &&
  ps.all (fun (L,R) => supportOK (d/2) L && supportOK (d/2) R &&
    (winners k d).any (shapeMatch (profileTree (d/2) L) (profileTree (d/2) R)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem row_check :
    evenWinners.all (fun (k,d,w,ps) => evenRowOK k d w ps)=true ∧
    oddWinners.all (fun (k,d,w,ps) => oddRowOK k d w ps)=true := by decide

private noncomputable def exactness_of_normalized {a b : Tree} (same : normalized a=normalized b) : Iso a b :=
  (normalized_iso a).toIso.trans (same ▸ (normalized_iso b).toIso.symm : Iso (normalized a) b)

private theorem reaches_score {k d w : Nat} (cell : (k,d)∈appendixCells) (ref : score k d=w)
    (T : Tree) (ho : T.order=(k:Int)+d) (hd : T.diameter=(d:Int)) (win : T.Maximises) :
    (w:Int)≤T.wienerIndex := by
  obtain ⟨s,mem⟩ := appendix_winner_exists cell
  obtain ⟨so,sd,sw⟩ := appendix_winner_data cell mem
  have h := win s (so.trans ho.symm) (sd.trans hd.symm)
  have wt := twiceW_eq T
  omega

theorem early_even_necessity {k d w : Nat} {ps : List (List Nat)}
    (row : (k,d,w,ps)∈evenWinners) (T : Tree) (ho : T.order=(k:Int)+d)
    (hd : T.diameter=(d:Int)) (win : T.Maximises) :
    ∃ s∈winners k d, Nonempty (Iso T s) := by
  have checked := List.all_eq_true.mp row_check.1 _ row
  change evenRowOK k d w ps=true at checked
  unfold evenRowOK at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨dom,data⟩,shapes⟩ := checked
  obtain ⟨cell,hk,dh,parity,ref⟩ := of_decide_eq_true dom
  have lower := reaches_score cell ref T ho hd win
  let j := d/2-2
  have hj : j+2=d/2 := by dsimp [j]; omega
  have hc : T.diameter=((j+2:Nat):Int)+1+(j+1:Nat) := by omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (j+2) (j+1) (by omega) (by omega) hc win
  let E : End (j+2) := (f,e.1::e.2)
  have hex : toTree (j+2) E=(toTree (j+2) e).join (toTree (j+1) f) := rfl
  have iso' : Iso T (toTree (j+2) E) := hex ▸ iso
  have hsize := iso'.order_eq
  rw [order_toTree,ho] at hsize
  have budget : size (j+2) E-1-2*(j+2)=k-1 := by omega
  obtain ⟨inc,hi,repr⟩ := side_profile (j+1) E 2 (by simp [E,children])
  rw [budget,hj] at hi
  let L := profile (sideLayers (j+2) E)
  have allowed : L∈evenProfiles k d := List.mem_map.mpr ⟨inc,hi,repr.symm⟩
  have nums := of_decide_eq_true (List.all_eq_true.mp data _ allowed)
  have cut_bound : edgeCutSum ((k:Int)+d) (toTree (j+2) E)≤evenUpperInt k d L := by
    by_cases special : k=8 ∧ d=10
    · obtain ⟨rfl,rfl⟩ := special
      have cor := corrected_profile_bound_810 (sideLayers 5 E)
        (forest_mass_matches 4 (children 4 E)) (forest_consecutive_fits 4 (children 4 E)) allowed
      rw [←side_layer_cut_score] at cor
      exact cor
    · have hh : edgeCutSum ((k:Int)+d) (toTree (j+2) E)≤profileUpperInt (↑k+d) L :=
        side_layer_scalar_bound _ (j+1) E
      unfold evenUpperInt
      split
      · rename_i x; exact False.elim (special ⟨x.1,x.2.1⟩)
      · split
        · rename_i x; exact False.elim (special ⟨x.1,x.2.1⟩)
        · exact hh
  have cut_eq : edgeCutSum ((k:Int)+d) (toTree (j+2) E)=T.wienerIndex := by
    rw [hsize,←order_toTree,←wienerIndex_eq_edgeCutSum]
    have h := iso'.twiceW_eq
    rw [twiceW_eq,twiceW_eq] at h
    omega
  rw [cut_eq] at cut_bound
  obtain ⟨mem,raw⟩ := nums.2 (Int.le_trans lower cut_bound)
  have hraw := side_layer_scalar_bound ((k:Int)+d) (j+1) E
  have tight : edgeCutSum ((k:Int)+d) (toTree (j+2) E)=profileUpperInt ((k:Int)+d) L := by
    change edgeCutSum ((k:Int)+d) (toTree (j+2) E)≤profileUpperInt ((k:Int)+d) L at hraw
    omega
  obtain ⟨phys,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shapes _ mem)
  obtain ⟨rooted⟩ := profile_chain j E ((k:Int)+d) L rfl (by rwa [hj]) tight
  obtain ⟨s,sm,norm⟩ := List.any_eq_true.mp check
  have eqn := of_decide_eq_true norm
  rw [←hj] at eqn
  exact ⟨s,sm,⟨iso'.trans (rooted.toIso.trans (exactness_of_normalized eqn))⟩⟩

theorem early_odd_necessity {k d w : Nat} {ps : List (List Nat × List Nat)}
    (row : (k,d,w,ps)∈oddWinners) (T : Tree) (ho : T.order=(k:Int)+d)
    (hd : T.diameter=(d:Int)) (win : T.Maximises) :
    ∃ s∈winners k d, Nonempty (Iso T s) := by
  have checked := List.all_eq_true.mp row_check.2 _ row
  change oddRowOK k d w ps=true at checked
  unfold oddRowOK at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨dom,data⟩,shapes⟩ := checked
  obtain ⟨cell,hk,dh,parity,ref⟩ := of_decide_eq_true dom
  have lower := reaches_score cell ref T ho hd win
  let j := d/2-2
  have hj : j+2=d/2 := by dsimp [j]; omega
  have hc : T.diameter=((j+2:Nat):Int)+1+(j+2:Nat) := by omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (j+2) (j+2) (by omega) (by omega) hc win
  let a := size (j+2) e-(j+3)
  let b := size (j+2) f-(j+3)
  have hpa := path_fits (j+2) e
  have hpb := path_fits (j+2) f
  have cnt := iso.order_eq
  rw [ho,order_join,order_toTree,order_toTree] at cnt
  have count : a+b=k-1 := by dsimp [a,b]; omega
  obtain ⟨le,hle,reprL⟩ := side_profile (j+1) e 1 (by simp [children])
  obtain ⟨ri,hri,reprR⟩ := side_profile (j+1) f 1 (by simp [children])
  have ea : size (j+2) e-1-1*(j+2)=a := by dsimp [a]; omega
  have eb : size (j+2) f-1-1*(j+2)=b := by dsimp [b]; omega
  rw [ea,hj] at hle
  rw [eb,hj] at hri
  let L := profile (sideLayers (j+2) e)
  let R := profile (sideLayers (j+2) f)
  have left : L∈oddProfiles d a := List.mem_map.mpr ⟨le,hle,reprL.symm⟩
  have right : R∈oddProfiles d b := List.mem_map.mpr ⟨ri,hri,reprR.symm⟩
  have chk := List.all_eq_true.mp data a (List.mem_range.mpr (by omega))
  rw [show k-1-a=b by omega] at chk
  have hb := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chk _ left) _ right)
  have eA : d/2+1+a=size (j+2) e := by dsimp [a]; omega
  have eB : d/2+1+b=size (j+2) f := by dsimp [b]; omega
  rw [eA,eB] at hb
  let n := (k:Int)+d
  have hL : edgeCutSum n (toTree (j+2) e)≤profileUpperInt n L := side_layer_scalar_bound _ (j+1) e
  have hR : edgeCutSum n (toTree (j+2) f)≤profileUpperInt n R := side_layer_scalar_bound _ (j+1) f
  have hW := iso.twiceW_eq
  rw [twiceW_eq,twiceW_eq,wienerIndex_eq_edgeCutSum (Tree.join ..),order_join,order_toTree,order_toTree,
    ←cnt,edgeCutSum_join,order_toTree] at hW
  have hterm : (size (j+2) f:Int)*(n-(size (j+2) f:Int))=
      (size (j+2) e:Int)*(size (j+2) f:Int) := by dsimp [n]; rw [cnt]; grind
  change 2*T.wienerIndex = 2*((size (j+2) f:Int)*(n-(size (j+2) f:Int))+
    edgeCutSum n (toTree (j+2) e)+edgeCutSum n (toTree (j+2) f)) at hW
  rw [hterm] at hW
  let bound := profileUpperInt n L+profileUpperInt n R+(size (j+2) e:Int)*(size (j+2) f:Int)
  change bound≤(w:Int) ∧ ((w:Int)≤bound → (L,R)∈ps ∨ (R,L)∈ps) at hb
  have raw := hb.1
  dsimp only [bound] at raw
  have hExactL : edgeCutSum n (toTree (j+2) e)=profileUpperInt n L := by omega
  have hExactR : edgeCutSum n (toTree (j+2) f)=profileUpperInt n R := by omega
  have shape (U V : List Nat) (mem : (U,V) ∈ ps) :
      supportOK (j+2) U=true ∧ supportOK (j+2) V=true ∧
      ∃ s∈winners k d, Nonempty (Iso ((profileTree (j+2) U).join (profileTree (j+2) V)) s) := by
    have checked := List.all_eq_true.mp shapes _ mem
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨u,v⟩,check⟩ := checked
    rw [←hj] at u v check
    obtain ⟨s,sm,hs⟩ := List.any_eq_true.mp check
    exact ⟨u,v,s,sm,matches_iso _ _ _ hs⟩
  have upper : (w:Int)≤bound := by dsimp only [bound]; omega
  rcases hb.2 upper with first | second
  · obtain ⟨l,r,s,sm,⟨target⟩⟩ := shape L R first
    obtain ⟨ol⟩ := profile_chain j e n L rfl l hExactL
    obtain ⟨orr⟩ := profile_chain j f n R rfl r hExactR
    exact ⟨s,sm,⟨iso.trans ((ol.join orr).toIso.trans target)⟩⟩
  · obtain ⟨r,l,s,sm,⟨target⟩⟩ := shape R L second
    obtain ⟨ol⟩ := profile_chain j e n L rfl l hExactL
    obtain ⟨orr⟩ := profile_chain j f n R rfl r hExactR
    exact ⟨s,sm,⟨iso.trans ((ol.join orr).toIso.trans ((edgeSwap _ _).trans target))⟩⟩

end Wiener.CompactV6.Levels
