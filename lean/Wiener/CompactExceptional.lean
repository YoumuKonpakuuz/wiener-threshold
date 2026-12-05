import Wiener.CompactThreshold

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Ties Wiener.Paper
open Wiener.Fork (boundary)

def forkCandidate (h j u a b s : Nat) : Tree :=
  (extendStem (h+1-(u+2)) (forked point u (b+1) (a+1))).join (stemStar j (s+1))

theorem exact_fork_shape {u a b h : Nat} {e : End h} (fork : ExactFork u a b h e) :
    u+2≤h ∧ toTree h e=extendStem (h-(u+2)) (forked point u (b+1) (a+1)) := by
  induction fork with
  | here => simp [rootFork_metric,plant,extendStem]
  | @up h e fork ih =>
    have hs : h+1-(u+2)=h-(u+2)+1 := by have := ih.1; omega
    refine ⟨by have := ih.1; omega,?_⟩
    rw [hs,extendStem]
    exact congrArg (point.join ·) ih.2

private def exceptionalK (eleven : Bool) : Nat := if eleven then 11 else 9
private def exceptionalD (eleven : Bool) : Nat := if eleven then 14 else 10
private def exceptionalU (eleven : Bool) : Nat := if eleven then 5 else 3
private def exceptionalScore (eleven : Bool) : Int := if eleven then 4044 else 1752
private def firstHeight (eleven tall : Bool) : Nat :=
  if tall then exceptionalD eleven/2-1 else exceptionalD eleven/2-2
private abbrev leafRemainder (k u a b : Nat) : Nat := k-1-(u+a+b+2)

private abbrev candidateRow (k d u a b : Nat) : Prop :=
  let v := (u:Int)+a+b+2-halfDeficit k
  (k,(u:Int)+2,v,gapAt k ((u:Int)+2) v d) ∈ nonpositiveRows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem exceptional_table : ∀ (eleven tall : Bool) (u : Fin 6) (a b : Fin 5),
    let k := exceptionalK eleven
    let d := exceptionalD eleven
    let h := firstHeight eleven tall
    let j := firstHeight eleven (!tall)
    let s := leafRemainder k (u:Nat) (a:Nat) (b:Nat)
    (u:Nat)+2≤h+1 → candidateRow k d u a b →
    let score := (forkCandidate h j u a b s).twiceW
    score≤exceptionalScore eleven ∧ (exceptionalScore eleven≤score →
      tall=true ∧ (u:Nat)=exceptionalU eleven ∧ (a:Nat)=1 ∧ (b:Nat)=1 ∧ s=1) := by
  decide

private theorem exceptional_data (eleven : Bool) :
    let k := exceptionalK eleven
    let d := exceptionalD eleven
    let W := ThreeArms (exceptionalU eleven)
    W.order=(k:Int)+d ∧ W.diameter=(d:Int) ∧ W.twiceW=exceptionalScore eleven ∧
      (balancedTree k d).twiceW<exceptionalScore eleven ∧
      (d:Int)=lastDiameter k ∧ (k:Int)+d=boundary (halfDeficit k) := by
  cases eleven <;> decide

private theorem heights_orientation (eleven : Bool) (h j : Nat)
    (len : exceptionalD eleven=h+j+3) (hj : h≤j+1) (hh : j≤h+1) :
    ∃ tall : Bool, h=firstHeight eleven tall ∧ j=firstHeight eleven (!tall) := by
  cases eleven <;> simp [exceptionalD] at len
  all_goals
    by_cases ht : j≤h
    · exact ⟨true,by simp [firstHeight,exceptionalD]; omega,by simp [firstHeight,exceptionalD]; omega⟩
    · exact ⟨false,by simp [firstHeight,exceptionalD]; omega,by simp [firstHeight,exceptionalD]; omega⟩

private theorem exceptional_candidate (eleven : Bool) {h j : Nat} {e : End (h+1)} {f : End (j+1)}
    (len : exceptionalD eleven=h+j+3) (hj : h≤j+1) (hh : j≤h+1)
    (order : ((toTree (h+1) e).join (toTree (j+1) f)).order=(exceptionalK eleven:Int)+exceptionalD eleven)
    (hscore : exceptionalScore eleven≤((toTree (h+1) e).join (toTree (j+1) f)).twiceW)
    (shape : ExceptionalSide (exceptionalK eleven) (exceptionalD eleven) e f) :
    ((toTree (h+1) e).join (toTree (j+1) f))=ThreeArms (exceptionalU eleven) := by
  obtain ⟨u,a,b,s,ef,exactFork,_,row⟩ := shape
  subst f
  obtain ⟨fit,hshape⟩ := exact_fork_shape exactFork
  have repr : ((toTree (h+1) e).join (toTree (j+1) (arm j s)))=forkCandidate h j u a b s := by
    rw [hshape,arm_is_stemStar,forkCandidate]
  rw [repr] at order hscore ⊢
  have mass := order
  simp only [forkCandidate,extendOrder,order_join,forked,stem_order,order_point,Int.natCast_succ] at mass
  have cast : ((h+1-(u+2):Nat):Int)=(h:Int)+1-((u:Int)+2) := by omega
  rw [cast] at mass
  have sExact : s=leafRemainder (exceptionalK eleven) u a b := by unfold leafRemainder; omega
  have bounds : u<6 ∧ a<5 ∧ b<5 := by
    cases eleven <;> simp only [exceptionalK,exceptionalD,Bool.false_eq_true,if_false,if_true] at row len
    all_goals
      simp [nonpositiveRows,halfDeficit] at row
      omega
  obtain ⟨tall,he,je⟩ := heights_orientation eleven h j len hj hh
  subst h j
  rw [sExact] at hscore ⊢
  obtain ⟨_,unique⟩ := exceptional_table eleven tall ⟨u,bounds.1⟩ ⟨a,bounds.2.1⟩ ⟨b,bounds.2.2⟩ fit row
  obtain ⟨ht,hu,ha,hb,hs⟩ := unique hscore
  change u=exceptionalU eleven at hu
  change a=1 at ha
  change b=1 at hb
  change leafRemainder (exceptionalK eleven) u a b=1 at hs
  rw [ht,hu,ha,hb]
  rw [hu,ha,hb] at hs
  rw [hs]
  cases eleven <;> rfl

private theorem exceptional_necessity (eleven : Bool) (T : Tree)
    (order : T.order=(exceptionalK eleven:Int)+exceptionalD eleven)
    (diameter : T.diameter=(exceptionalD eleven:Int)) (maximal : T.Maximises) :
    Nonempty (Iso T (ThreeArms (exceptionalU eleven))) := by
  let k := exceptionalK eleven
  let d := exceptionalD eleven
  let h := d/2-2
  let j := (d-1)/2-2
  have hd : 5≤d := by cases eleven <;> decide
  have hk : 8≤k := by cases eleven <;> decide
  obtain ⟨ow,dw,sw,loss,atLast,n⟩ := exceptional_data eleven
  have hLen : d=h+j+5 := by dsimp [h,j]; omega
  have hj : h+2≤j+2+1 := by dsimp [h,j]; omega
  have hh : j+2≤h+2+1 := by dsimp [h,j]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (h+2) (j+2) hj hh (by omega) maximal
  let P := toTree (h+2) e
  let Q := toTree (j+2) f
  let flipped := edgeSwap P Q
  have hO : (P.join Q).order=(k:Int)+d := iso.order_eq.symm.trans order
  have hO' : (Q.join P).order=(k:Int)+d := flipped.order_eq.symm.trans hO
  have mx := iso.maximises_iff.mp maximal
  have mx' := flipped.maximises_iff.mp mx
  have hscore : exceptionalScore eleven≤T.twiceW := by
    have ht := maximal _ (ow.trans order.symm) (dw.trans diameter.symm)
    omega
  have hs : exceptionalScore eleven≤(P.join Q).twiceW := by rw [←iso.twiceW_eq]; exact hscore
  have hs' : exceptionalScore eleven≤(Q.join P).twiceW := by rw [←flipped.twiceW_eq]; exact hs
  have ld : lastDiameter k≤d := by change (d:Int)=lastDiameter k at atLast; omega
  rcases threshold_side_cases (h:=h+1) (j:=j+1) (k:=k) (d:=d) e f (by omega) (by omega)
      (by omega) ld (by omega) hO mx with he | exceptional
  · rcases threshold_side_cases (h:=j+1) (j:=h+1) (k:=k) (d:=d) f e (by omega) (by omega)
        (by omega) ld (by omega) hO' mx' with hf | exceptional
    · obtain ⟨l,s,_,hl,⟨el⟩⟩ := identified h (k/2) e he
      obtain ⟨r,t,_,hr,⟨er⟩⟩ := identified j (k/2) f hf
      let G := h+j
      let et : Iso T (form G l r s t) := iso.trans ((el.join er).toIso.trans (Wiener.Centre.collect_stems _ _ h j))
      have hG : (G:Int)+k+5=(k:Int)+d := by dsimp [G]; omega
      have hn : (G:Int)+k+5=boundary (halfDeficit k) := hG.trans n
      have family := family_of_tip_representation k G T (by omega) hn (order.trans hG.symm) maximal l r s t et hl hr
      have hbase : (form G ((k-1)/2) (k/2) false false).twiceW = (balancedTree k d).twiceW := by
        have iso := (unsplit_is_paper_broom k G (by omega)).trans (toPaperBroom k (G+1))
        have diameter : G+1+1=d-3 := by dsimp [G]; omega
        simpa only [balancedTree,diameter] using iso.twiceW_eq
      have hscore_eq : T.twiceW=(balancedTree k d).twiceW := by
        let l := (k-1)/2
        let m := k/2
        have hmass : (G:Int)+l+m+6=boundary (m:Int) := by dsimp [l,m]; change _=boundary (↑(k/2:Nat):Int) at hn ⊢; omega
        rcases family with elem | elem | ⟨same,⟨iso⟩⟩
        · obtain ⟨iso⟩ := elem
          exact iso.twiceW_eq.trans hbase
        · obtain ⟨iso⟩ := elem
          have rt := toggle_right G l m false
          rw [form_order,hmass] at rt
          have heq : (form G l m false true).twiceW=(form G l m false false).twiceW := by omega
          exact iso.twiceW_eq.trans (heq.trans hbase)
        · have rt := toggle_right G l m false
          have lt := toggle_left G l m true
          change l=m at same
          have hboundary : boundary (l:Int)=boundary (m:Int) := by rw [same]
          rw [form_order,hmass] at rt
          rw [form_order,hmass,hboundary] at lt
          have heq : (form G l m true true).twiceW=(form G l m false false).twiceW := by omega
          exact iso.twiceW_eq.trans (heq.trans hbase)
      exfalso
      change (balancedTree k d).twiceW<exceptionalScore eleven at loss
      omega
    · have shape := exceptional_candidate eleven (h:=j+1) (j:=h+1) (by omega) (by omega) (by omega) hO' hs' exceptional
      exact ⟨shape ▸ iso.trans flipped⟩
  · have shape := exceptional_candidate eleven (h:=h+1) (j:=j+1) (by omega) (by omega) (by omega) hO hs exceptional
    exact ⟨shape ▸ iso⟩

theorem exceptional_nine_analytic :
    (ThreeArms 3).order=19 ∧ (ThreeArms 3).diameter=10 ∧ (ThreeArms 3).wienerIndex=876 ∧
      (ThreeArms 3).UniquelyMaximises := by
  obtain ⟨ho,hd,hs,_,_,_⟩ := exceptional_data false
  change (ThreeArms 3).twiceW=1752 at hs
  rw [twiceW_eq] at hs
  refine ⟨ho,hd,by omega,?_⟩
  apply unique_of_classification
  intro T hO hD mx
  obtain ⟨iso⟩ := exceptional_necessity false T (hO.trans ho) (hD.trans hd) mx
  exact ⟨iso.symm⟩

theorem exceptional_eleven_analytic :
    (ThreeArms 5).order=25 ∧ (ThreeArms 5).diameter=14 ∧ (ThreeArms 5).wienerIndex=2022 ∧
      (ThreeArms 5).UniquelyMaximises := by
  obtain ⟨ho,hd,hs,_,_,_⟩ := exceptional_data true
  change (ThreeArms 5).twiceW=4044 at hs
  rw [twiceW_eq] at hs
  refine ⟨ho,hd,by omega,?_⟩
  apply unique_of_classification
  intro T hO hD mx
  obtain ⟨iso⟩ := exceptional_necessity true T (hO.trans ho) (hD.trans hd) mx
  exact ⟨iso.symm⟩

end Wiener.CompactV6
