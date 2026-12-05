import Wiener.CompactAffine
import Wiener.CompactTailShape
import Wiener.CompactBoundaryClassification
import Wiener.CompactSmall

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Paper

def patternInitial (h : Nat) (p : End (h+1) × End (h+1)) : Int :=
  (tailBroom h 0).twiceW-(tailCompetitor h 0 p).twiceW

def scoredPatterns (h : Nat) : List AffineGap :=
  (tailPatterns (h+1)).filterMap fun p =>
    if admissiblePattern h p then
      if positive : 0<tailSlope h p then some ⟨patternInitial h p,tailSlope h p,positive⟩ else none
    else none

def tailCutoff (h : Nat) : Nat := patternCutoff (scoredPatterns h)

theorem tail_gap (h g : Nat) (p : End (h+1) × End (h+1)) (good : admissiblePattern h p) :
    (tailBroom h g).twiceW-(tailCompetitor h g p).twiceW =
      patternInitial h p+(g:Int)*tailSlope h p := by
  let L := toTree (h+1) (arm h (firstExtras h))
  let R := toTree (h+1) (arm h (secondExtras h))
  let A := toTree (h+1) p.1
  let B := toTree (h+1) p.2
  have same : L.order+R.order=A.order+B.order := by
    have alloc := (tail_extra_allocation h).1
    simp only [L,R,A,B,order_toTree,arm_size]
    unfold admissiblePattern at good
    omega
  have law := affine_gap L R A B g same
  simp only [tailBroom,tailCompetitor,tailSlope,patternInitial,doubleEnd,extend_same]
  change (separated L R g).twiceW-(separated A B g).twiceW =
    (separated L R 0).twiceW-(separated A B 0).twiceW + (g:Int)*(2*(coefficient L R-coefficient A B))
  grind

theorem tail_competitor_data (h g : Nat) (p : End (h+1) × End (h+1)) (good : admissiblePattern h p) :
    (tailCompetitor h g p).order=3*((h+1:Nat):Int)+g+2 ∧
      (tailCompetitor h g p).diameter=2*((h+1:Nat):Int)+g+1 := by
  unfold tailCompetitor
  refine ⟨?_,doubleEnd_diameter _ _ _ _⟩
  simp only [doubleEnd,order_join,order_toTree,extendOrder]
  unfold admissiblePattern at good
  omega

theorem tail_broom_data (h g : Nat) :
    (tailBroom h g).order=3*((h+1:Nat):Int)+g+2 ∧
      (tailBroom h g).diameter=2*((h+1:Nat):Int)+g+1 := by
  have iso := tail_broom_iso h g
  have ⟨ho,hd⟩ := balanced_data (h+2) (2*h+g+3) (by omega) (by omega)
  have ord := iso.order_eq.trans ho
  have dia := iso.diameter_eq.trans hd
  exact ⟨by omega,by omega⟩

private theorem score_of_pattern {h : Nat} {p : End (h+1) × End (h+1)}
    (mem : p∈tailPatterns (h+1)) (good : admissiblePattern h p) (pos : 0<tailSlope h p) :
    (⟨patternInitial h p,tailSlope h p,pos⟩ : AffineGap)∈scoredPatterns h := by
  apply List.mem_filterMap.mpr
  exact ⟨p,mem,by simp only [if_pos good,dif_pos pos]⟩

theorem tail_cutoff_iff (h g : Nat) :
    tailCutoff h≤g ↔ (balancedTree (h+2) (2*h+g+3)).UniquelyMaximises := by
  rw [←unique_iff (tail_broom_iso h g)]
  unfold tailCutoff
  rw [fixed_deficit_scalar_cutoff]
  obtain ⟨bo,bd⟩ := tail_broom_data h g
  constructor
  · intro positive
    apply unique_of_classification
    intro T order diam opt
    obtain ⟨p,mem,⟨iso⟩⟩ := finite_patterns_cover T (h+1) g (order.trans bo) (diam.trans bd) opt
    have cnt := iso.order_eq.symm.trans (order.trans bo)
    simp only [doubleEnd,order_join,order_toTree,extendOrder] at cnt
    have good : admissiblePattern h p := by unfold admissiblePattern; omega
    have nonneg := tail_slope_nonneg h p good
    have zero : tailSlope h p=0 := by
      apply Classical.byContradiction
      intro hn
      have pos : 0<tailSlope h p := by omega
      have gt := positive _ (score_of_pattern mem good pos)
      change 0<patternInitial h p+(g:Int)*tailSlope h p at gt
      have gap := tail_gap h g p good
      have max := opt (tailBroom h g) order.symm diam.symm
      have eq := iso.twiceW_eq
      change T.twiceW=(tailCompetitor h g p).twiceW at eq
      omega
    obtain ⟨s⟩ := tail_slope_zero_iso h g p good zero
    exact ⟨(iso.trans s).symm⟩
  · intro unique x mem
    obtain ⟨p,_,eq⟩ := List.mem_filterMap.mp mem
    by_cases good : admissiblePattern h p
    · by_cases pos : 0<tailSlope h p
      · simp only [if_pos good,dif_pos pos,Option.some.injEq] at eq
        subst x
        change 0<patternInitial h p+(g:Int)*tailSlope h p
        rw [←tail_gap h g p good]
        have ⟨oi,di⟩ := tail_competitor_data h g p good
        have ho := oi.trans bo.symm
        have hd := di.trans bd.symm
        have le := unique.1 _ ho hd
        apply Classical.byContradiction
        intro hn
        obtain ⟨iso⟩ := unique.2 _ ho hd (by omega)
        exact (Int.ne_of_gt pos) (tail_iso_slope_zero h g p good iso.symm)
      · simp [good,pos] at eq
    · simp [good] at eq

/-- First diameter after every failure in the supplied finite prefix. -/
def prefixCutoff (test : Nat → Bool) : List Nat → Nat
  | [] => 3
  | d::ds => max (if test d then d+1 else 3) (prefixCutoff test ds)

theorem prefix_cutoff_iff (test : Nat → Bool) (ds : List Nat) (D : Nat) :
    prefixCutoff test ds≤D ↔ 3≤D ∧ ∀ d∈ds, test d=true → d<D := by
  induction ds with
  | nil => simp [prefixCutoff]
  | cons d ds ih =>
    cases ht : test d
    · simp only [prefixCutoff,ht,Bool.false_eq_true, ↓reduceIte,Nat.max_le,ih,
        List.mem_cons,forall_eq_or_imp]
      simp
    · rw [prefixCutoff,ht,if_pos rfl,Nat.max_le,ih]
      simp only [List.mem_cons,forall_eq_or_imp,ht,true_implies]
      exact ⟨fun ⟨a,b,c⟩ => ⟨b,by omega,c⟩,fun ⟨a,b,c⟩ => ⟨by omega,a,c⟩⟩

/-- The finite prefix and the affine tail give the least order threshold. -/
def fixedDeficitWith (h : Nat) (test : Nat → Bool) : Nat :=
  let g := tailCutoff h
  let d0 := 2*h+3
  h+2+max (prefixCutoff test ((List.range d0).filter (fun d => 3≤d)))
    (if g=0 then 3 else d0+g)

theorem fixed_deficit_with_correct (h : Nat) (test : Nat → Bool)
    (valid : ∀ d, 3≤d → d<2*h+3 → (test d=true ↔ ¬(balancedTree (h+2) d).UniquelyMaximises)) :
    LeastThreshold (h+2) (fixedDeficitWith h test) := by
  classical
  let d0 := 2*h+3
  let g := tailCutoff h
  let ds := (List.range d0).filter (fun d => 3≤d)
  let p := prefixCutoff test ds
  let t := if g=0 then 3 else d0+g
  let D := max p t
  change LeastThreshold (h+2) (h+2+D)
  have hp : p≤D := Nat.le_max_left _ _
  have ht : t≤D := Nat.le_max_right _ _
  have ⟨d3,hp'⟩ := (prefix_cutoff_iff test ds D).mp hp
  have usesMem (d : Nat) : d∈ds ↔ 3≤d ∧ d<d0 := by simp [ds,and_comm]
  refine ⟨⟨by omega,?_⟩,?_⟩
  · intro n hn
    let d := n-(h+2)
    change (balancedTree (h+2) d).UniquelyMaximises
    have dD : D≤d := by dsimp [d]; omega
    by_cases small : d<d0
    · apply Classical.byContradiction
      intro failure
      have f := (valid d (by omega) small).mpr failure
      have ex := hp' d ((usesMem d).mpr ⟨by omega,small⟩) f
      omega
    · let offset := d-d0
      have ident : d=2*h+offset+3 := by dsimp [d0,offset] at *; omega
      rw [ident]
      apply (tail_cutoff_iff h offset).mp
      change g≤offset
      by_cases nz : g=0
      · omega
      · have bound : d0+g≤D := by simpa only [t,if_neg nz] using ht
        dsimp only [offset]
        omega
  · intro N ev
    let a := N-(h+2)
    have nmin := ev.1
    have dmin : 3≤a := by dsimp [a]; omega
    have opt (d : Nat) (after : a≤d) : (balancedTree (h+2) d).UniquelyMaximises := by
      have hh : N≤h+2+d := by dsimp [a] at after; omega
      simpa only [Nat.add_sub_cancel_left] using ev.2 (h+2+d) hh
    have pa : p≤a := (prefix_cutoff_iff test ds a).mpr ⟨dmin,by
      intro d mem fail
      obtain ⟨lo,hi⟩ := (usesMem d).mp mem
      apply Classical.byContradiction
      intro hn
      exact ((valid d lo hi).mp fail) (opt d (by omega))⟩
    have ta : t≤a := by
      by_cases zero : g=0
      · simpa only [t,if_pos zero] using dmin
      · rw [show t=d0+g by simp [t,zero]]
        apply Classical.byContradiction
        intro hn
        have fail := (tail_cutoff_iff h (g-1)).mpr
        have good := opt (d0+(g-1)) (by omega)
        have shift : d0+(g-1)=2*h+(g-1)+3 := by dsimp [d0]; omega
        rw [shift] at good
        have enough := fail good
        change g≤g-1 at enough
        omega
    have da : D≤a := Nat.max_le.mpr ⟨pa,ta⟩
    dsimp [a] at da
    omega

private theorem strict_incompatible {T : Tree} (loss : StrictlyBeaten T) : ¬T.Maximises := by
  rintro opt
  obtain ⟨U,ho,hd,better⟩ := loss
  have := opt U ho hd
  omega

private theorem different_incompatible {T U : Tree} (ho : U.order=T.order) (hd : U.diameter=T.diameter)
    (dominates : T.twiceW≤U.twiceW) (diff : U.pairCount 2≠T.pairCount 2) : ¬T.UniquelyMaximises := by
  intro win
  have un := win.1 U ho hd
  obtain ⟨iso⟩ := win.2 U ho hd (by omega)
  exact diff (iso.pairCount_eq 2).symm

private def witness54 : Tree := Levels.chainSupports 2 [1,2,2]

private theorem obstruction54 : StrictlyBeaten (balancedTree 5 4) :=
  ⟨witness54,by decide,by decide,by decide⟩

private def witness55 : Tree := (stemStar 1 2).join ((point.join (star 1)).join (star 2))

private theorem obstruction55 : ¬(balancedTree 5 5).UniquelyMaximises :=
  different_incompatible (U:=witness55) (by decide) (by decide) (by decide) (by decide)

theorem failure_diameter_iff (k d : Nat) (hk : 1≤k) (hd : 3≤d) :
    ¬(balancedTree k d).UniquelyMaximises ↔ 3≤k ∧ 4≤d ∧ (d:Int)≤lastDiameter k := by
  by_cases small : k≤2
  · have yes := (exact_threshold_analytic k hk).1.2 (k+d)
    rw [if_pos small] at yes
    have unique : (balancedTree k d).UniquelyMaximises := by
      simpa only [Nat.add_sub_cancel_left] using yes (by omega)
    exact ⟨fun no => False.elim (no unique),fun h => False.elim (by omega)⟩
  have h3 : 3≤k := by omega
  constructor
  · intro failure
    refine ⟨h3,?_,?_⟩
    · apply Classical.byContradiction
      intro lt
      have eq : d=3 := by omega
      exact failure (eq ▸ diameter_three_analytic k hk)
    · apply Classical.byContradiction
      intro lt
      exact failure (above_last_diameter k d h3 (by omega))
  · rintro ⟨_,h4,last⟩
    by_cases many : 8≤k
    · have cases := all_diameters_analytic k d many hd
      have hc := threshold_cast k
      change (claimedThreshold k:Int)=Wiener.Fork.boundary (halfDeficit k)+1 at hc
      rw [lastDiameter,if_neg (show ¬k≤7 by omega)] at last
      change (d:Int)≤Wiener.Fork.boundary (halfDeficit k)-k at last
      by_cases atLast : k+d+1=claimedThreshold k
      · have crit := cases.2.2.1 atLast
        split at crit
        · exact fun unique => strict_incompatible crit unique.1
        · exact crit.2
      · exact fun unique => strict_incompatible (cases.2.1 h4 (by omega)) unique.1
    by_cases mid : k=6 ∨ k=7
    · have rule := small_failure_analytic k d (mid.imp_right Or.inl) hd
      intro u
      have r := rule.mp u
      rcases mid with rfl|rfl <;> simp only [lastDiameter,show (6:Nat)≤7 by decide,
        show (7:Nat)≤7 by decide,show (6:Nat)≠7 by decide,show (7:Nat)≠6 by decide,
        if_true,if_false] at last r <;> omega
    rw [lastDiameter,if_pos (show k≤7 by omega)] at last
    by_cases atLast : d=k+1
    · subst d
      obtain ⟨ho,hd,hw,diff⟩ := initial_data k ⟨h3,by omega⟩
      exact different_incompatible ho hd hw diff
    · have cell : (k=4 ∧ d=4) ∨ (k=5 ∧ d=4) ∨ (k=5 ∧ d=5) := by omega
      rcases cell with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact fun unique => strict_incompatible (below_transition 4 4 (by decide) (by decide) (by decide)) unique.1
      · exact fun unique => strict_incompatible obstruction54 unique.1
      · exact obstruction55

/-- The short prefix is checked by the analytic status theorem. -/
def earlierFailure (k d : Nat) : Bool := decide (3≤k ∧ 4≤d ∧ (d:Int)≤lastDiameter k)

def fixedDeficitThreshold (k : Nat) : Nat :=
  if k≤1 then k+3 else fixedDeficitWith (k-2) (earlierFailure k)

theorem fixed_deficit_algorithm_correct (k : Nat) (hk : 1≤k) :
    LeastThreshold k (fixedDeficitThreshold k) := by
  unfold fixedDeficitThreshold
  split
  · rename_i h
    simpa only [if_pos (show k≤2 by omega)] using exact_threshold_analytic k hk
  · rename_i h
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    rw [Nat.add_sub_cancel]
    apply fixed_deficit_with_correct
    intro d lo _
    unfold earlierFailure
    rw [decide_eq_true_eq]
    exact (failure_diameter_iff _ _ (by omega) lo).symm

private def initialContractionWitness (k d : Nat) : Tree :=
  if k=5 then witness54 else (Wiener.Exceptions.winners k d).headD point

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem small_predecessor_strict (k d : Nat)
    (cells : (k=4 ∧ d=4) ∨ (k=5 ∧ d=4) ∨ (k=6 ∧ (d=4 ∨ d=6)) ∨ (k=7 ∧ (d=4 ∨ d=6))) :
    StrictlyBeaten (balancedTree k d) := by
  rcases cells with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact below_transition 4 4 (by decide) (by decide) (by decide)
  · exact obstruction54
  · exact ⟨initialContractionWitness 6 4,by decide,by decide,by decide⟩
  · exact ⟨initialContractionWitness 6 6,by decide,by decide,by decide⟩
  · exact ⟨initialContractionWitness 7 4,by decide,by decide,by decide⟩
  · exact ⟨initialContractionWitness 7 6,by decide,by decide,by decide⟩

/-- The centre-contraction propagation statement, established here from the
analytic classification and explicit strict predecessor witnesses. -/
theorem centre_contraction_consequence (k d : Nat) (hk : 1≤k) (hd : 4≤d)
    (separate : d%2=1 ∨ 2*(k-1)<d) (previous : (balancedTree k (d-1)).Maximises) :
    (balancedTree k d).UniquelyMaximises := by
  apply Classical.byContradiction
  intro failure
  have ⟨h3,_,last⟩ := (failure_diameter_iff k d hk (by omega)).mp failure
  apply strict_incompatible _ previous
  by_cases many : 8≤k
  · have hc := threshold_cast k
    change (claimedThreshold k:Int)=Wiener.Fork.boundary (halfDeficit k)+1 at hc
    rw [lastDiameter,if_neg (show ¬k≤7 by omega)] at last
    change (d:Int)≤Wiener.Fork.boundary (halfDeficit k)-k at last
    apply below_transition k (d-1) (by omega) (by omega) (by omega)
  · apply small_predecessor_strict
    rw [lastDiameter,if_pos (show k≤7 by omega)] at last
    omega

end Wiener.CompactV6
