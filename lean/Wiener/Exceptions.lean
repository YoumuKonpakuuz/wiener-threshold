import Wiener.ExceptionShapes
import Wiener.Window
import Wiener.VerifiedWindows

namespace Wiener.Exceptions
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.EndCheck Wiener.Paper

def rowCheck (k d : Nat) : Bool :=
  let h := d/2; let j := (d-1)/2; let r := k-1; let ws := winners k d
  !ws.isEmpty && (ws.all fun t => decide ((stats t).order=(k:Int)+d ∧ t.diameter=d ∧ (stats t).w2=2*score k d)) &&
    (List.range k).all fun a => (ends h a).all fun l => (ends j (r-a)).all fun v =>
      decide (pairScore h j l v < 2*score k d) || ws.any (shapeMatch (toTree h l) (toTree j v))

def rows : List (Nat × Nat) :=
  [(6,4),(6,5),(6,6),(6,7),(7,4),(7,5),(7,6),(7,7),(7,8),
   (8,4),(8,5),(8,6),(8,7),(8,8),(8,9),(8,10),(8,11)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem audited : rows.all (fun z => rowCheck z.1 z.2) = true := by decide

private theorem row_mem {k d : Nat} (c : exceptional k d) : (k,d) ∈ rows := by
  rcases c with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ <;> simp [rows] <;> omega

private theorem condition {k d : Nat} (c : exceptional k d) : rowCheck k d = true :=
  List.all_eq_true.mp audited (k,d) (row_mem c)

theorem winner_data {k d : Nat} (c : exceptional k d) {t : Tree} (hw : t ∈ winners k d) :
    t.order=(k:Int)+d ∧ t.diameter=d ∧ t.twiceW=2*score k d := by
  have ok := condition c
  simp only [rowCheck,Bool.and_eq_true] at ok
  have values := List.all_eq_true.mp ok.1.2 t hw
  simpa only [decide_eq_true_eq,stats_eq] using values

theorem exceptional_winners {k d : Nat} (c : exceptional k d) {t : Tree}
    (n : t.order=(k:Int)+d) (D : t.diameter=d) :
    t.Maximises ↔ ∃ s ∈ winners k d, Nonempty (Iso t s) := by
  have ok := condition c
  simp only [rowCheck,Bool.and_eq_true] at ok
  have nonempty : ∃ x, x ∈ winners k d := by
    cases wh : winners k d with
    | nil => simp [wh] at ok
    | cons x xs => exact ⟨x,by simp⟩
  obtain ⟨w,hw⟩ := nonempty
  have wd := winner_data c hw
  have covers (u : Tree) (ho : u.order=(k:Int)+d) (hd : u.diameter=d) (win : u.Maximises) :
      ∃ s ∈ winners k d, Nonempty (Iso u s) := by
    let h := d/2; let j := (d-1)/2
    have bounds := c
    unfold exceptional at bounds
    have path : h+j+1=d := by dsimp [h,j]; omega
    obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends u h j (by dsimp [h,j]; omega)
      (by dsimp [h,j]; omega) (by omega) win
    have cnt := iso.order_eq; rw [order_join,order_toTree,order_toTree] at cnt
    let a := size h e-(h+1)
    have left := path_fits h e; have right := path_fits j f
    have ar : a<k := by dsimp [a]; omega
    have rf : f ∈ ends j (k-1-a) := by
      rw [show k-1-a=size j f-(j+1) by dsimp [a]; omega]
      exact ends_cover _ _
    have accepted := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok.2 a
      (List.mem_range.mpr ar)) e (ends_cover _ _)) f rf
    have comp := win w (by omega) (by omega)
    have trueScore := iso.twiceW_eq
    have ge : 2*score k d ≤ pairScore h j e f := by rw [pairScore_eq]; omega
    change (decide (pairScore h j e f < 2*score k d) || (winners k d).any _) = true at accepted
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at accepted
    rcases accepted with less | ⟨s,mem,matchOk⟩
    · omega
    · obtain ⟨id'⟩ := matches_iso _ _ _ matchOk
      exact ⟨s,mem,⟨iso.trans id'⟩⟩
  constructor
  · exact covers t n D
  · rintro ⟨s,mem,⟨iso⟩⟩
    obtain ⟨u,uo,ud,um⟩ := maximiser_exists w
    obtain ⟨v,vm,⟨uv⟩⟩ := covers u (by omega) (by omega) um
    have ds := winner_data c mem; have dv := winner_data c vm
    have uw := uv.twiceW_eq; have tw := iso.twiceW_eq
    exact transfer_maximises (by omega) (by omega) (by omega) um

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fingerprints : rows.all (fun z => decide (((winners z.1 z.2).map (fun t => t.pairCount 2)).Nodup)) = true := by decide

/-- The number of ordered pairs at distance two distinguishes every pair of
different entries in each Appendix row. -/
theorem distinct_winners {k d : Nat} (c : exceptional k d) :
    (winners k d).Pairwise (fun t u => ¬ Nonempty (Iso t u)) := by
  have ok := List.all_eq_true.mp fingerprints (k,d) (row_mem c)
  have diff := of_decide_eq_true ok
  change ((winners k d).map (fun t => t.pairCount 2)).Pairwise (fun a b => a≠b) at diff
  rw [List.pairwise_map] at diff
  exact diff.imp (fun distinct ⟨iso⟩ => distinct (iso.pairCount_eq 2))

theorem optimal_score {k d : Nat} (c : exceptional k d) {t : Tree} (n : t.order=(k:Int)+d)
    (D : t.diameter=d) (win : t.Maximises) : t.twiceW=2*score k d := by
  obtain ⟨s,hs,⟨iso⟩⟩ := (exceptional_winners c n D).mp win
  exact iso.twiceW_eq.trans (winner_data c hs).2.2

/-- The polynomial in Theorem 2 is six times the ordinary (unordered) Wiener
index; `twiceW` already represents ordered pairs. -/
theorem broom_polynomial (k d : Nat) (hk : k=6 ∨ k=7 ∨ k=8) (hd : 3≤d) :
    let n := (k:Int)+d
    3*(balancedTree k d).twiceW = if k=6 then n^3-55*n+222 else if k=7 then n^3-73*n+312 else n^3-97*n+456 := by
  obtain ⟨j,rfl⟩ : ∃j,d=j+3 := ⟨d-3,by omega⟩
  rcases hk with rfl | rfl | rfl <;>
    simp only [balancedTree,doubleBroom,Nat.add_sub_cancel,Tree.three_twiceW_join,Tree.stem_twiceW,
      Tree.stem_transmission,Tree.stem_order,Tree.star_order,Tree.star_twiceW,Tree.star_transmission,
      Int.natCast_add] <;> grind

private theorem simple_three (k : Nat) (pos : 1≤k) : (balancedTree k 3).UniquelyMaximises := by
  apply unique_of_simple_ends k 3 pos (by decide)
  intro T o d opt
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T 1 1 (by decide) (by decide) (by omega) opt
  have starEnd (e : End 1) : ∃ a,e=arm 0 a := by
    rcases arm_or_fork 0 e with arm | ⟨u,a,b,c⟩
    · exact arm
    · cases c with
      | down _ sub => cases sub
  obtain ⟨a,rfl⟩ := starEnd e; obtain ⟨b,rfl⟩ := starEnd f
  exact ⟨0,a,b,⟨iso.trans (joinArms 0 0 a b)⟩⟩

/-- Every admissible diameter outside the Appendix is uniquely maximised
by the balanced broom. -/
theorem all_other_diameters (k d : Nat) (hk : k=6 ∨ k=7 ∨ k=8) (hd : 3≤d) (other : ¬ exceptional k d) :
    (balancedTree k d).UniquelyMaximises := by
  by_cases h : d=3
  · subst d; exact simple_three k (by omega)
  unfold exceptional at other
  rcases hk with rfl | rfl | rfl
  · have win := threshold_k6.1.2 (6+d) (by omega); simpa using win
  · have win := threshold_k7.1.2 (7+d) (by omega); simpa using win
  · have win := threshold_k8.1.2 (8+d) (by omega); simpa using win

def broomScore : Nat → Nat → Int
  | 6,4 => 112 | 6,5 => 158 | 6,6 => 215 | 6,7 => 284
  | 7,4 => 140 | 7,5 => 194 | 7,6 => 260 | 7,7 => 339 | 7,8 => 432
  | 8,4 => 170 | 8,5 => 232 | 8,6 => 307 | 8,7 => 396 | 8,8 => 500
  | 8,9 => 620 | 8,10 => 757 | 8,11 => 912 | _,_ => 0

set_option maxHeartbeats 0 in
private theorem broomRows : rows.all (fun z => decide (
    (stats (balancedTree z.1 z.2)).w2 = 2*broomScore z.1 z.2 ∧
    (broomScore z.1 z.2 < score z.1 z.2 ∨ 2 ≤ (winners z.1 z.2).length))) = true := by decide

theorem broom_value {k d : Nat} (c : exceptional k d) : (balancedTree k d).twiceW=2*broomScore k d := by
  have v := of_decide_eq_true (List.all_eq_true.mp broomRows (k,d) (row_mem c))
  simpa only [stats_eq] using v.1

/-- All and only the tabulated diameters are failures of unique optimality.
The two equal-score broom rows have genuinely different isomorphism classes. -/
theorem uniqueness_iff (k d : Nat) (hk : k=6 ∨ k=7 ∨ k=8) (hd : 3≤d) :
    (balancedTree k d).UniquelyMaximises ↔ ¬ exceptional k d := by
  refine ⟨?_,all_other_diameters k d hk hd⟩
  intro win ex
  let T := balancedTree k d
  have ⟨n,D⟩ := balanced_data k d (by omega) hd
  have best := optimal_score ex n D win.1
  have written := broom_value ex
  have event := (of_decide_eq_true (List.all_eq_true.mp broomRows (k,d) (row_mem ex))).2
  change (broomScore k d < score k d ∨ 2 ≤ (winners k d).length) at event
  rcases event with loss | many
  · omega
  · obtain ⟨u,v,rest,seq⟩ : ∃ u v rest, winners k d = u::v::rest := by
      cases h : winners k d with
      | nil => simp [h] at many
      | cons u xs =>
        cases xs with
        | nil => simp [h] at many
        | cons v rs => exact ⟨_,_,_,rfl⟩
    have distinct := distinct_winners ex
    rw [seq] at distinct
    have neq := (List.pairwise_cons.mp distinct).1 v (by simp)
    have udata := winner_data ex (show u∈winners k d by simp [seq])
    have vdata := winner_data ex (show v∈winners k d by simp [seq])
    obtain ⟨iu⟩ := win.2 u (by omega) (by omega) (by omega)
    obtain ⟨iv⟩ := win.2 v (by omega) (by omega) (by omega)
    exact neq ⟨iu.symm.trans iv⟩

end Wiener.Exceptions
