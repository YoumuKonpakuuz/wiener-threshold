import Wiener.CompactExceptional
import Wiener.CompactEarlyClassification

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Ties
open Wiener.Exceptions (winners shapeMatch matches_iso)
open Wiener.EndCheck (stats stats_eq)
open Wiener.Fork (boundary)

def smallBoundaryCells : List (Nat × Nat) := [(3,4),(4,5),(5,6),(6,7),(7,8),(8,11),(10,15)]

def smallBoundaryTrees (k d : Nat) : List Tree :=
  match k with
  | 3 => [Levels.chainSupports 2 [2,2], Levels.chainSupports 2 [1,1,1]]
  | 4 => [(tip 1 false).join (tip 2 false), (tip 1 false).join (tip 2 true)]
  | 5 => [Levels.chainSupports 3 [3,3], Levels.chainSupports 3 [1,1,2]]
  | 10 => [(extendStem 5 (tip 4 false)).join (extendStem 5 (tip 5 false)),
      (extendStem 5 (tip 4 false)).join (extendStem 5 (tip 5 true))]
  | _ => winners k d

def smallBoundaryScore : Nat → Int
  | 3 => 48 | 4 => 98 | 5 => 176 | 6 => 284 | 7 => 436 | 8 => 912 | 10 => 2110 | _ => 0

private def accepted (k d : Nat) (l r : Tree) : Bool :=
  let S := stats (l.join r)
  decide (S.order≠(k:Int)+d ∨ S.w2<2*smallBoundaryScore k) ||
    (smallBoundaryTrees k d).any (shapeMatch l r)

private theorem accepted_iso {k d : Nat} {l r : Tree} (h : accepted k d l r=true)
    (ho : (l.join r).order=(k:Int)+d) (hw : 2*smallBoundaryScore k≤(l.join r).twiceW) :
    ∃ s∈smallBoundaryTrees k d, Nonempty (Iso (l.join r) s) := by
  simp only [accepted,Bool.or_eq_true,decide_eq_true_eq,stats_eq,List.any_eq_true] at h
  rcases h with bad | ⟨s,sm,check⟩
  · omega
  · exact ⟨s,sm,matches_iso _ _ _ check⟩

/-- Simple or balanced-split ends given by the analytic threshold argument. -/
private def compactTips (k d h : Nat) : List Tree :=
  (List.range k).map (fun a => stemStar h (a+1)) ++
  if (k:Int)+d=boundary (halfDeficit k) then
    (List.range (k/2)).filterMap (fun a => if a+2≤k/2 ∧ a≤k/2-a-2+1 ∧ k/2-a-2≤a+1 then
      some (extendStem (h-1) (forked point 0 (k/2-a-2+1) (a+1))) else none)
  else []

private theorem classified_mem {k d h : Nat} {e : End (h+1)} (hsize : size (h+1) e≤h+1+k)
    (c : Classified h ((k:Int)+d) (halfDeficit k) e) : toTree (h+1) e ∈ compactTips k d h := by
  rcases c with ⟨l,rfl⟩ | ⟨atBoundary,_,a,b,fork,cnt,b₁,b₂⟩
  · rw [arm_size] at hsize
    rw [arm_is_stemStar]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨l,List.mem_range.mpr (by omega),rfl⟩)
  · change (a:Int)+b+2=((k/2:Nat):Int) at cnt
    have mass : a+b+2=k/2 := by exact_mod_cast cnt
    have hb : k/2-a-2=b := by omega
    obtain ⟨fit,shape⟩ := exact_fork_shape fork
    have hsub : h+1-(0+2)=h-1 := by omega
    rw [shape,hsub]
    apply List.mem_append_right
    rw [if_pos atBoundary]
    apply List.mem_filterMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    rw [hb,if_pos ⟨by omega,b₁,b₂⟩]

def boundaryFirst (d : Nat) (tall : Bool) : Nat := if tall then d/2-1 else (d-1)/2-1

/-- The exceptional check ranges over Table 1 and the partitions of the
displayed pair of terminal supports. -/
private def forkRowsOK (k d h j : Nat) : Bool :=
  nonpositiveRows.all fun (rowK,p,v,_) =>
    let u := (p-2).toNat
    let c := (halfDeficit k+v).toNat
    if rowK=k ∧ u+2≤h+1 then
      (List.range (c+1)).all fun a =>
        if a+u+2≤c then
          let b := c-a-u-2
          accepted k d (extendStem (h+1-(u+2)) (forked point u (b+1) (a+1)))
            (stemStar j (k-1-c+1))
        else true
    else true

private abbrev BoundaryData (k d : Nat) (s : Tree) : Prop :=
  (stats s).order=(k:Int)+d ∧ s.diameter=(d:Int) ∧ (stats s).w2=2*smallBoundaryScore k

private def boundaryDataOK (k d : Nat) : Bool :=
  decide (3≤k ∧ 4≤d ∧ (d:Int)=lastDiameter k) &&
    !((smallBoundaryTrees k d).isEmpty) &&
    (smallBoundaryTrees k d).all (fun s => decide (BoundaryData k d s))

private def boundaryCheck (k d : Nat) (tall : Bool) : Bool :=
  let h := boundaryFirst d tall
  let j := boundaryFirst d (!tall)
  ((compactTips k d h).all fun l => (compactTips k d j).all (accepted k d l)) &&
    forkRowsOK k d h j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem boundary_certificate : smallBoundaryCells.all (fun (k,d) =>
    boundaryDataOK k d && boundaryCheck k d true && boundaryCheck k d false)=true := by decide

private theorem boundaryFacts {k d : Nat} (cell : (k,d)∈smallBoundaryCells) :
    (3≤k ∧ 4≤d ∧ (d:Int)=lastDiameter k) ∧
      (!((smallBoundaryTrees k d).isEmpty))=true ∧
      (smallBoundaryTrees k d).all (fun s => decide (BoundaryData k d s))=true := by
  have h := List.all_eq_true.mp boundary_certificate _ cell
  change (boundaryDataOK k d && boundaryCheck k d true && boundaryCheck k d false)=true at h
  simp only [boundaryDataOK,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩

theorem small_boundary_data {k d : Nat} (cell : (k,d)∈smallBoundaryCells) {s : Tree}
    (mem : s∈smallBoundaryTrees k d) : s.order=(k:Int)+d ∧ s.diameter=(d:Int) ∧ s.twiceW=2*smallBoundaryScore k := by
  have value := of_decide_eq_true (List.all_eq_true.mp (boundaryFacts cell).2.2 s mem)
  simpa only [BoundaryData,stats_eq] using value

private theorem boundary_nonempty {k d : Nat} (cell : (k,d)∈smallBoundaryCells) :
    ∃ s, s∈smallBoundaryTrees k d := by
  have h := (boundaryFacts cell).2.1
  cases hm : smallBoundaryTrees k d with
  | nil => simp [hm] at h
  | cons s ss => exact ⟨s,by simp⟩

private theorem checked_boundary {k d : Nat} (cell : (k,d)∈smallBoundaryCells) (tall : Bool) :
    boundaryCheck k d tall=true := by
  have w := List.all_eq_true.mp boundary_certificate _ cell
  change (boundaryDataOK k d && boundaryCheck k d true && boundaryCheck k d false)=true at w
  simp only [Bool.and_eq_true] at w
  cases tall
  · exact w.2
  · exact w.1.2

private theorem exceptional_boundary_shape {k d : Nat} (cell : (k,d)∈smallBoundaryCells) (tall : Bool)
    {e : End (boundaryFirst d tall+1)} {f : End (boundaryFirst d (!tall)+1)}
    (len : d=boundaryFirst d tall+boundaryFirst d (!tall)+3)
    (ho : ((toTree _ e).join (toTree _ f)).order=(k:Int)+d)
    (hw : 2*smallBoundaryScore k≤((toTree _ e).join (toTree _ f)).twiceW)
    (ex : ExceptionalSide k d e f) :
    ∃ s∈smallBoundaryTrees k d, Nonempty (Iso ((toTree _ e).join (toTree _ f)) s) := by
  obtain ⟨u,a,b,s,rfl,fork,_,row⟩ := ex
  obtain ⟨fit,repr⟩ := exact_fork_shape fork
  let h := boundaryFirst d tall
  let j := boundaryFirst d (!tall)
  let c := u+a+b+2
  change u+2≤h+1 at fit
  rw [repr,arm_is_stemStar] at ho hw ⊢
  simp only [extendOrder,order_join,forked,stem_order,order_point,Int.natCast_succ] at ho
  have ss : s=k-1-c := by dsimp [c] at *; omega
  rw [ss] at hw ⊢
  have ok := checked_boundary cell tall
  change ((compactTips k d h).all (fun l => (compactTips k d j).all (accepted k d l)) && forkRowsOK k d h j)=true at ok
  have chk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ row
  have uu : ((u:Int)+2-2).toNat=u := by omega
  have cc : (halfDeficit k+((u:Int)+a+b+2-halfDeficit k)).toNat=c := by dsimp [c]; omega
  simp only [uu,cc,true_and,if_pos fit] at chk
  have aok : a∈List.range (c+1) := List.mem_range.mpr (by dsimp [c]; omega)
  have result := List.all_eq_true.mp chk a aok
  have cb : c-a-u-2=b := by dsimp [c]; omega
  have ass : a+u+2≤c := by dsimp [c]; omega
  rw [if_pos ass,cb] at result
  exact accepted_iso result (by
    simp only [extendOrder,order_join,forked,stem_order,order_point,Int.natCast_succ]
    rw [←ss]; exact ho) hw

theorem small_boundary_necessity {k d : Nat} (cell : (k,d)∈smallBoundaryCells) (T : Tree)
    (order : T.order=(k:Int)+d) (diam : T.diameter=(d:Int)) (opt : T.Maximises) :
    ∃ s∈smallBoundaryTrees k d, Nonempty (Iso T s) := by
  obtain ⟨⟨hk,hd,atLast⟩,_,_⟩ := boundaryFacts cell
  obtain ⟨W,wW⟩ := boundary_nonempty cell
  obtain ⟨wo,wd,ws⟩ := small_boundary_data cell wW
  have lower : 2*smallBoundaryScore k≤T.twiceW := ws ▸ opt W (wo.trans order.symm) (wd.trans diam.symm)
  let h := boundaryFirst d true
  let j := boundaryFirst d false
  have hj : h≤j+1 := by dsimp [h,j,boundaryFirst]; omega
  have jh : j≤h+1 := by dsimp [h,j,boundaryFirst]; omega
  have len : d=h+j+3 := by dsimp [h,j,boundaryFirst]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (h+1) (j+1) (by omega) (by omega) (by omega) opt
  let P := toTree (h+1) e
  let Q := toTree (j+1) f
  let swap := edgeSwap P Q
  have ho : (P.join Q).order=(k:Int)+d := iso.order_eq.symm.trans order
  have so : (Q.join P).order=(k:Int)+d := swap.order_eq.symm.trans ho
  have mx := iso.maximises_iff.mp opt
  have wl : 2*smallBoundaryScore k≤(P.join Q).twiceW := by rw [←iso.twiceW_eq]; exact lower
  have wr : 2*smallBoundaryScore k≤(Q.join P).twiceW := by rw [←swap.twiceW_eq]; exact wl
  rcases threshold_side_cases e f hj jh hk (by omega) len ho mx with l | ex
  · rcases threshold_side_cases f e jh hj hk (by omega) (by omega) so (swap.maximises_iff.mp mx) with r | ex
    · have cnt := ho
      simp only [P,Q,order_join,order_toTree] at cnt
      have eMin := path_fits (h+1) e
      have fMin := path_fits (j+1) f
      have Pmem : P∈compactTips k d h := classified_mem (by omega) l
      have Qmem : Q∈compactTips k d j := classified_mem (by omega) r
      have ok := checked_boundary cell true
      change ((compactTips k d h).all (fun t => (compactTips k d j).all (accepted k d t)) && forkRowsOK k d h j)=true at ok
      obtain ⟨s,sm,⟨is⟩⟩ := accepted_iso
        (List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ Pmem) _ Qmem) ho wl
      exact ⟨s,sm,⟨iso.trans is⟩⟩
    · obtain ⟨s,sm,⟨is⟩⟩ := exceptional_boundary_shape cell false (by change d=j+h+3; omega) so wr ex
      exact ⟨s,sm,⟨iso.trans (swap.trans is)⟩⟩
  · obtain ⟨s,sm,⟨is⟩⟩ := exceptional_boundary_shape cell true len ho wl ex
    exact ⟨s,sm,⟨iso.trans is⟩⟩

theorem small_boundary_iff {k d : Nat} (cell : (k,d)∈smallBoundaryCells) (T : Tree)
    (order : T.order=(k:Int)+d) (diam : T.diameter=(d:Int)) :
    T.Maximises ↔ ∃ s∈smallBoundaryTrees k d, Nonempty (Iso T s) := by
  refine ⟨small_boundary_necessity cell T order diam,?_⟩
  rintro ⟨s,sm,⟨iso⟩⟩
  obtain ⟨V,vo,vd,vmax⟩ := maximiser_exists T
  obtain ⟨u,um,⟨iu⟩⟩ := small_boundary_necessity cell V (vo.trans order) (vd.trans diam) vmax
  have same : V.twiceW=T.twiceW := by
    rw [iu.twiceW_eq,iso.twiceW_eq,(small_boundary_data cell um).2.2,(small_boundary_data cell sm).2.2]
  exact transfer_maximises vo vd same vmax

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem small_boundary_distinct_check : smallBoundaryCells.all (fun (k,d) =>
    decide (((smallBoundaryTrees k d).map (fun t => t.pairCount 2)).Nodup))=true := by decide

theorem small_boundary_distinct {k d : Nat} (cell : (k,d)∈smallBoundaryCells) :
    (smallBoundaryTrees k d).Pairwise (fun t u => ¬Nonempty (Iso t u)) := by
  have check := of_decide_eq_true (List.all_eq_true.mp small_boundary_distinct_check _ cell)
  change ((smallBoundaryTrees k d).map (fun t => t.pairCount 2)).Pairwise (fun a b => a≠b) at check
  rw [List.pairwise_map] at check
  exact check.imp (fun neq ⟨is⟩ => neq (is.pairCount_eq 2))

open Levels (appendixCells evenWinners oddWinners)
open Wiener.Exceptions (score)

private def appendixCoverage (k d : Nat) : Bool :=
  decide ((k,d)∈smallBoundaryCells ∧ (k=6 ∨ k=7 ∨ k=8)) ||
  evenWinners.any (fun (a,b,_,_) => decide (a=k ∧ b=d)) ||
  oddWinners.any (fun (a,b,_,_) => decide (a=k ∧ b=d))

private theorem appendix_coverage_check :
    appendixCells.all (fun (k,d) => appendixCoverage k d)=true := by decide

theorem appendix_necessity_analytic {k d : Nat} (cell : (k,d)∈appendixCells) (T : Tree)
    (order : T.order=(k:Int)+d) (diam : T.diameter=(d:Int)) (opt : T.Maximises) :
    ∃ s∈winners k d, Nonempty (Iso T s) := by
  have h := List.all_eq_true.mp appendix_coverage_check _ cell
  change appendixCoverage k d=true at h
  simp only [appendixCoverage,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  rcases h with (⟨small,hk⟩ | ⟨⟨a,b,w,ps⟩,row,keys⟩) | ⟨⟨a,b,w,ps⟩,row,keys⟩
  · have cls := small_boundary_necessity small T order diam opt
    rcases hk with rfl|rfl|rfl <;> exact cls
  · change a=k ∧ b=d at keys
    obtain ⟨rfl,rfl⟩ := keys
    exact Levels.early_even_necessity row T order diam opt
  · change a=k ∧ b=d at keys
    obtain ⟨rfl,rfl⟩ := keys
    exact Levels.early_odd_necessity row T order diam opt

theorem appendix_winners_analytic {k d : Nat} (cell : (k,d)∈appendixCells) (T : Tree)
    (order : T.order=(k:Int)+d) (diam : T.diameter=(d:Int)) :
    T.Maximises ↔ ∃ s∈winners k d, Nonempty (Iso T s) := by
  refine ⟨appendix_necessity_analytic cell T order diam,?_⟩
  rintro ⟨s,sm,⟨iso⟩⟩
  obtain ⟨V,vo,vd,vmax⟩ := maximiser_exists T
  obtain ⟨u,um,⟨iu⟩⟩ := appendix_necessity_analytic cell V (vo.trans order) (vd.trans diam) vmax
  have same : V.twiceW=T.twiceW := by
    rw [iu.twiceW_eq,iso.twiceW_eq,(Levels.appendix_winner_data cell um).2.2,
      (Levels.appendix_winner_data cell sm).2.2]
  exact transfer_maximises vo vd same vmax

theorem appendix_optimum_analytic {k d : Nat} (cell : (k,d)∈appendixCells) (T : Tree)
    (order : T.order=(k:Int)+d) (diam : T.diameter=(d:Int)) (opt : T.Maximises) :
    T.wienerIndex=score k d := by
  obtain ⟨s,mem,⟨iso⟩⟩ := appendix_necessity_analytic cell T order diam opt
  have h := iso.twiceW_eq.trans (Levels.appendix_winner_data cell mem).2.2
  rw [twiceW_eq] at h
  omega

theorem appendix_representative_count :
    (appendixCells.map (fun (k,d) => (winners k d).length)).sum=23 := by decide

end Wiener.CompactV6
