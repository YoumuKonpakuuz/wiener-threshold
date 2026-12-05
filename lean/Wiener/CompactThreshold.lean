import Wiener.CompactThresholdArithmetic
import Wiener.CompactInterval
import Wiener.Initial

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Ties Wiener.Paper
open Wiener.Fork (boundary)

abbrev ExceptionalSide {h j : Nat} (k d : Nat) (e : End (h+1)) (f : End (j+1)) : Prop :=
  ∃ u a b s : Nat, f=arm j s ∧ ExactFork u a b (h+1) e ∧
    let v := (u:Int)+a+b+2-halfDeficit k
    (d:Int)=lastDiameter k ∧ (k,(u:Int)+2,v,gapAt k ((u:Int)+2) v d) ∈ nonpositiveRows

theorem threshold_side_cases {h j k d : Nat} (e : End (h+1)) (f : End (j+1))
    (hj : h≤j+1) (hh : j≤h+1) (hk : 3≤k) (hd : lastDiameter k≤d)
    (len : d=h+j+3)
    (order : ((toTree (h+1) e).join (toTree (j+1) f)).order=(k:Int)+d)
    (maximal : ((toTree (h+1) e).join (toTree (j+1) f)).Maximises) :
    Classified h ((k:Int)+d) (k/2:Nat) e ∨ ExceptionalSide k d e f := by
  let m := halfDeficit k
  let L := toTree (h+1) e
  let U := toTree (j+1) f
  have hrootL : h+1≤j+1+1 := by omega
  have hrootR : j+1≤h+1+1 := by omega
  have hm : 1≤m := by dsimp [m,halfDeficit]; omega
  have hb := (threshold_bounds k d hk hd).2.1
  change boundary m≤(k:Int)+d at hb
  have hi := boundary_strict_mono (m-1) m (by omega) (by omega)
  have interval : boundary (m-1)<(L.join U).order := by rw [order]; omega
  rcases arm_or_fork h e with ⟨l,he⟩ | ⟨u,a,b,fork⟩
  · exact Or.inl (Or.inl ⟨l,he⟩)
  obtain ⟨cmin,amin⟩ := side_budget_lower hrootL hrootR fork maximal m interval
  obtain ⟨_,loc,fit,atEquality⟩ := local_budget_of_fork hrootL hrootR fork maximal
  let A : Int := (size (h+1) e:Int)-(h+2)
  by_cases exceptional : ExceptionalSide k d e f
  · exact Or.inr exceptional
  have noExcess : A≤m := by
    apply Classical.byContradiction
    intro hn
    rcases arm_or_fork j f with ⟨s,harm⟩ | ⟨u',a',b',fork'⟩
    · subst f
      rw [arm_is_stemStar] at order maximal
      have ho : ((toTree (h+1) e).join (stemStar j (s+1))).order=(k:Int)+(h+1:Nat)+j+2 := by omega
      have hresult := excess_merge_bound fork j s k (by omega) (by omega) ho maximal cmin
        (by dsimp [A,m] at *; omega)
      let c : Int := (u:Int)+a+b+2
      let R := A-c
      let v := c-m
      let eps := deficitParity k
      obtain ⟨hR,gain⟩ := hresult
      change 0≤R at hR
      rw [order] at gain
      have hD : ((h+1:Nat):Int)+j=(d:Int)-2 := by omega
      rw [hD] at gain
      have hg : mergedGap m v ((u:Int)+2) (k+d) (d-2) eps R≤0 := gain
      have htot := order
      simp only [order_join,order_toTree,stem_order,Int.natCast_succ] at htot
      have alloc : A+(s:Int)=k-1 := by dsimp [A]; omega
      have heps : eps=2*m+1-k := rfl
      have hfit := fork_fits fork
      have hv : 0≤v := by dsimp [v,c]; omega
      have he : 1≤v+R ∧ v+R≤m-eps := by dsimp [v,R]; omega
      have hp : 2≤(u:Int)+2 ∧ (u:Int)+2≤m+v := by dsimp [v,c]; omega
      obtain ⟨empty,_,eq,mem⟩ := threshold_excess_rows k ((u:Int)+2) v d R hk hd
        hv hR he hp (by omega) hg
      have exactFork := fork.exhaustion (by dsimp [R,A,c] at empty; omega)
      exact exceptional ⟨u,a,b,s,rfl,exactFork,eq,mem⟩
    · have swap := edgeSwap L U
      have hmax := swap.maximises_iff.mp maximal
      have hInt : boundary (m-1)<(U.join L).order := by rw [←swap.order_eq]; exact interval
      have ⟨_,hb⟩ := side_budget_lower hrootR hrootL fork' hmax m hInt
      simp only [order_join,order_toTree,Int.natCast_succ] at order fit amin hb
      dsimp [A,m,halfDeficit] at *
      omega
  have hsize : A=m := by simp only [Int.natCast_succ] at amin; dsimp [A] at *; omega
  have hc : (a:Int)+1+((b:Int)+1)+((u:Int)+2)-2=m := by
    simp only [Int.natCast_succ] at fit
    dsimp [A] at hsize
    omega
  rw [hc,order] at loc
  have hn : (k:Int)+d=boundary m := by omega
  have hl := atEquality (by rw [hc,order]; exact hn)
  have hu : u=0 := by omega
  subst u
  have hc' : (a:Int)+b+2=m := by omega
  have hs : (size (h+1) e:Int)-((h:Int)+1+1)=m := by dsimp [A] at hsize; omega
  have he := fork.exhaustion (by omega)
  exact Or.inl (Or.inr ⟨hn,by simpa only [Int.natCast_succ] using hs,a,b,he,hc',by omega,by omega⟩)

private theorem threshold_side {h j k d : Nat} (e : End (h+1)) (f : End (j+1))
    (hj : h≤j+1) (hh : j≤h+1) (hk : 3≤k) (hd : lastDiameter k≤d)
    (len : d=h+j+3) (reg : lastDiameter k<d ∨ k=8 ∨ k=10 ∨ 12≤k)
    (order : ((toTree (h+1) e).join (toTree (j+1) f)).order=(k:Int)+d)
    (maximal : ((toTree (h+1) e).join (toTree (j+1) f)).Maximises) :
    Classified h ((k:Int)+d) (k/2:Nat) e := by
  rcases threshold_side_cases e f hj hh hk hd len order maximal with simple | ⟨u,a,b,s,_,_,eq,mem⟩
  · exact simple
  rcases reg with above | good
  · omega
  · exact False.elim (regular_rows_excluded _ _ _ _ good mem)

theorem above_last_diameter (k d : Nat) (hk : 3≤k) (hd : lastDiameter k<d) :
    (balancedTree k d).UniquelyMaximises := by
  have hb := (threshold_bounds k (lastDiameter k) hk (by omega)).1
  have hd' : 5≤d := by omega
  apply unique_of_simple_ends k d (by omega) (by omega)
  intro T order diam maximal
  let h := d/2-1
  let j := (d-1)/2-1
  have hlen : d=h+j+3 := by dsimp [h,j]; omega
  have hj : h+1≤j+1+1 := by dsimp [h,j]; omega
  have hh : j+1≤h+1+1 := by dsimp [h,j]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (h+1) (j+1) hj hh (by omega) maximal
  let L := toTree (h+1) e
  let U := toTree (j+1) f
  let swap := edgeSwap L U
  have ho := iso.order_eq.symm.trans order
  have ho' := swap.order_eq.symm.trans ho
  have mx := iso.maximises_iff.mp maximal
  have ae := threshold_side e f (by omega) (by omega) hk (by omega) hlen (Or.inl hd) ho mx
  have af := threshold_side f e (by omega) (by omega) hk (by omega) (by omega) (Or.inl hd) ho'
    (swap.maximises_iff.mp mx)
  have hstrict : boundary (halfDeficit k)<(k:Int)+d := by
    have := (threshold_bounds k (lastDiameter k) hk (by omega)).2.1
    omega
  rcases ae with ⟨a,rfl⟩ | ⟨absurd,_⟩
  · rcases af with ⟨b,rfl⟩ | ⟨absurd,_⟩
    · refine ⟨h+j,a,b,⟨iso.trans ?_⟩⟩
      rw [arm_is_stemStar,arm_is_stemStar,←extend_star,←extend_star,←extend_same,←extend_same]
      simpa only [doubleBroom, extend_same, extend_star] using Wiener.Centre.collect_stems (star (a+1)) (star (b+1)) h j
    · change (k:Int)+d=boundary (halfDeficit k) at absurd
      omega
  · change (k:Int)+d=boundary (halfDeficit k) at absurd
    omega

private theorem height_one_arm (e : End 1) : ∃ a, e=arm 0 a := by
  rcases arm_or_fork 0 e with h | ⟨u,a,b,fork⟩
  · exact h
  · have h := fork_fits fork
    omega

theorem diameter_three_analytic (k : Nat) (hk : 1≤k) : (balancedTree k 3).UniquelyMaximises := by
  apply unique_of_simple_ends k 3 hk (by decide)
  intro t order diameter opt
  obtain ⟨a,b,⟨iso⟩⟩ := Wiener.Centre.central_ends t 1 1 (by decide) (by decide) (by omega) opt
  obtain ⟨l,rfl⟩ := height_one_arm a
  obtain ⟨r,rfl⟩ := height_one_arm b
  rw [arm_is_stemStar,arm_is_stemStar] at iso
  exact ⟨0,l,r,⟨iso⟩⟩

private theorem deficit_one : LeastThreshold 1 4 := by
  refine ⟨⟨by decide,?_⟩,fun _ h => h.1⟩
  intro n hn
  let d := n-1
  let g := d-1
  obtain ⟨ob,db⟩ := balanced_data 1 d (by decide) (by omega)
  apply unique_of_classification
  intro T ho hd mx
  obtain ⟨a,b,⟨i⟩⟩ := Wiener.Centre.maximal_canonical T 0 g
    (by have := ho.trans ob; dsimp [g,d] at *; omega)
    (by have := hd.trans db; dsimp [g,d] at *; omega) mx
  cases a
  cases b
  have path : Iso (balancedTree 1 d) (doubleEnd 0 g () ()) := by
    change Iso ((star 1).join (stemStar (d-3) 1)) (point.join (extendStem g point))
    have one : star 1=extend 1 point := rfl
    have move := shiftIso 1 point (extend (d-3) (extend 1 point))
    have len : 1+(d-3)+1=g := by dsimp [g,d]; omega
    simp only [extend_add] at move
    simp only [←extend_star,one,extend_add,extend_same]
    rw [←len]
    simpa [Nat.add_assoc] using move
  exact ⟨path.trans i.symm⟩

private theorem deficit_two : LeastThreshold 2 5 := by
  refine ⟨⟨by decide,?_⟩,fun _ h => h.1⟩
  intro n hn
  let d := n-2
  let g := d-3
  apply unique_of_simple_ends 2 d (by decide) (by omega)
  intro T ho hd mx
  obtain ⟨a,b,⟨iso⟩⟩ := Wiener.Centre.maximal_canonical T 1 g
    (by dsimp [g,d] at *; omega) (by dsimp [g,d] at *; omega) mx
  obtain ⟨l,rfl⟩ := height_one_arm a
  obtain ⟨r,rfl⟩ := height_one_arm b
  exact ⟨_,_,_,⟨iso.trans (simpleEndsIso 0 g l r)⟩⟩

theorem exact_threshold_analytic (k : Nat) (hk : 1≤k) :
    LeastThreshold k (if k≤2 then k+3 else if k≤7 then 2*k+2 else claimedThreshold k) := by
  by_cases small : k≤2
  · have h : k=1 ∨ k=2 := by omega
    rcases h with rfl | rfl
    · exact deficit_one
    · exact deficit_two
  have hk' : 3≤k := by omega
  simp only [if_neg small]
  by_cases middle : k≤7
  · rw [if_pos middle]
    refine ⟨⟨by omega,?_⟩,fun N ev => initial_lower k N ⟨hk',middle⟩ ev⟩
    intro n hn
    apply above_last_diameter k (n-k) hk'
    rw [lastDiameter,if_pos middle]
    omega
  · rw [if_neg middle]
    have hk8 : 8≤k := by omega
    have hc := threshold_cast k
    change (claimedThreshold k:Int)=boundary (halfDeficit k)+1 at hc
    have hl : lastDiameter k=boundary (halfDeficit k)-k := by simp [lastDiameter,middle]
    have hb := threshold_bounds k (lastDiameter k) hk' (by omega)
    refine ⟨⟨by omega,?_⟩,fun N ev => eventual_lower k N hk8 ev⟩
    intro n hn
    apply above_last_diameter k (n-k) hk'
    omega

theorem regular_boundary_iff (k : Nat) (hk : k=8 ∨ k=10 ∨ 12≤k) (T : Tree)
    (order : T.order=(claimedThreshold k:Int)-1) (diam : T.diameter=T.order-k) :
    T.Maximises ↔ Family (atBoundaryGap k) ((k-1)/2) (k/2) T := by
  let G := atBoundaryGap k
  let d := G+5
  have hk8 : 8≤k := by omega
  have hc := threshold_cast k
  change (claimedThreshold k:Int)=boundary (halfDeficit k)+1 at hc
  have hg := gap_formula k hk8
  change ((G:Int)+k+5)=boundary (halfDeficit k) at hg
  have ho' : T.order=(G:Int)+k+5 := by omega
  have hd' : T.diameter=(G:Int)+5 := by omega
  have hd : (d:Int)=lastDiameter k := by
    have hl : lastDiameter k=boundary (halfDeficit k)-(k:Int) := by
      rw [lastDiameter,if_neg (show ¬k≤7 by omega)]
    rw [hl]
    change ((G+5:Nat):Int)=boundary (halfDeficit k)-(k:Int)
    rw [Int.natCast_add]
    omega
  apply iff_of_boundary_necessity k G T (by omega) ?_ hg ho' hd'
  intro X ho hdiam maxX
  let h := d/2-2
  let j := (d-1)/2-2
  have hlen : d=(h+1)+(j+1)+3 := by dsimp [h,j,d]; omega
  have hj : h+2≤j+2+1 := by dsimp [h,j,d]; omega
  have hh : j+2≤h+2+1 := by dsimp [h,j,d]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends X (h+2) (j+2) hj hh (by dsimp [d] at *; omega) maxX
  let P := toTree (h+2) e
  let Q := toTree (j+2) f
  let swap := edgeSwap P Q
  have hs : (P.join Q).order=X.order := iso.order_eq.symm
  have hs' : (Q.join P).order=X.order := swap.order_eq.symm.trans hs
  have mx := iso.maximises_iff.mp maxX
  have left := threshold_side (h:=h+1) (j:=j+1) (k:=k) (d:=d) e f (by omega) (by omega)
    (by omega) (by omega) hlen (Or.inr hk) (by rw [hs,ho]; dsimp [d]; omega) mx
  have right := threshold_side (h:=j+1) (j:=h+1) (k:=k) (d:=d) f e (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inr hk) (by rw [hs',ho]; dsimp [d]; omega) (swap.maximises_iff.mp mx)
  obtain ⟨a,s,_,ha,⟨ea⟩⟩ := identified h (k/2) e left
  obtain ⟨b,t,_,hb,⟨eb⟩⟩ := identified j (k/2) f right
  have hm : h+j=G := by dsimp [d] at hlen; omega
  have et : Iso X (form (h+j) a b s t) := iso.trans ((ea.join eb).toIso.trans (Wiener.Centre.collect_stems _ _ h j))
  rw [hm] at et
  exact family_of_tip_representation k G X (by omega) hg ho maxX a b s t et ha hb

theorem regular_boundary_complete (k : Nat) (hk : k=8 ∨ k=10 ∨ 12≤k) : CompleteBoundary k :=
  complete_of_classes k (by omega) (regular_boundary_iff k hk)

private noncomputable def broom_boundary_form (k d : Nat) (hk : 1≤k) (hd : 5≤d) :
    Iso (form (d-5) ((k-1)/2) (k/2) false false) (balancedTree k d) := by
  let G := d-5
  have iso := (unsplit_is_paper_broom k G hk).trans (toPaperBroom k (G+1))
  have hg : G+1+1=d-3 := by dsimp [G]; omega
  simpa only [balancedTree,hg] using iso

theorem regular_boundary_tied (k d : Nat) (hk : k=8 ∨ k=10 ∨ 12≤k)
    (order : d+k+1=claimedThreshold k) :
    (balancedTree k d).Maximises ∧ ∃ U : Tree, U.order=(balancedTree k d).order ∧
      U.diameter=(balancedTree k d).diameter ∧ U.twiceW=(balancedTree k d).twiceW ∧
      ¬Nonempty (Iso (balancedTree k d) U) := by
  let G := atBoundaryGap k
  have gap := gap_formula k (by omega)
  have cast := threshold_cast k
  have hd : d=G+5 := by change (G:Int)+k+5=_ at gap; omega
  have hg : d-5=G := by omega
  let iso := broom_boundary_form k d (by omega) (by omega)
  have rel : Iso (form G ((k-1)/2) (k/2) false false) (balancedTree k d) := hg ▸ iso
  have ⟨o,di⟩ := balanced_data k d (by omega) (by omega)
  have opt := (regular_boundary_iff k hk (balancedTree k d) (by omega) (by omega)).2
    (Or.inl ⟨rel.symm⟩)
  let U := form G ((k-1)/2) (k/2) false true
  have hUd := form_diameter G ((k-1)/2) (k/2) false true (by simp) (by omega)
  have hscore := toggle_right G ((k-1)/2) (k/2) false
  have hbase := rel.order_eq
  have hs := rel.twiceW_eq
  have hdist := (boundary_forms_distinct G ((k-1)/2) (k/2) (by omega)).1
  refine ⟨opt,U,?_,?_,?_,?_⟩
  · dsimp [U]; rw [form_order]; omega
  · dsimp [U]; rw [hUd,di]; omega
  · dsimp [U]; omega
  · rintro ⟨e⟩
    exact hdist ⟨rel.trans e⟩

end Wiener.CompactV6
