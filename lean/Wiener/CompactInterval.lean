import Wiener.CompactIntervalArithmetic
import Wiener.CompactTransfer
import Wiener.CompactV6
import Wiener.WienerIndex

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Ties Wiener.Paper
open Wiener.Fork (boundary)

theorem fork_fits {u a b h : Nat} {e : End h} (fork : HasFork u a b h e) : u+2≤h := by
  induction fork with
  | here => omega
  | down _ _ ih => omega

theorem excess_merge_bound {u a b h : Nat} {e : End h}
    (fork : HasFork u a b h e) (j s k : Nat) (hj : h≤j+2) (hh : j≤h)
    (order : ((toTree h e).join (stemStar j (s+1))).order=(k:Int)+h+j+2)
    (maximal : ((toTree h e).join (stemStar j (s+1))).Maximises)
    (budget : ((k/2:Nat):Int)≤(u:Int)+a+b+2)
    (excess : ((k/2:Nat):Int)<(size h e:Int)-(h+1)) :
    let m : Int := ((k/2:Nat):Int)
    let c : Int := (u:Int)+a+b+2
    let n := ((toTree h e).join (stemStar j (s+1))).order
    let R := (size h e:Int)-(h+1)-c
    0≤R ∧ mergedGap m (c-m) ((u:Int)+2) n ((h:Int)+j) (2*m+1-k) R≤0 := by
  dsimp only
  let m : Int := ((k/2:Nat):Int)
  let eps : Int := 2*m+1-k
  let T := (toTree h e).join (stemStar j (s+1))
  let c : Int := (u:Int)+a+b+2
  let n := T.order
  let p : Int := (u:Int)+2
  let D : Int := (h:Int)+j
  let A : Int := (size h e:Int)-(h+1)
  let v := c-m
  have ho : n=(k:Int)+h+j+2 := order
  have ha : A+s=k-1 := by
    simp only [n,T,order_join,order_toTree,stem_order,Int.natCast_succ] at ho
    dsimp [A]; omega
  have hcm : m≤c := budget
  have hA : m<A := excess
  obtain ⟨f⟩ := merged_arm_of_fork fork
  let R := f.residual
  have hR : 0≤R := f.residual_nonneg
  have hc : (↑(u+a+b+2:Nat):Int)=c := by dsimp [c]
  have hr : A=c+R := by
    have hf := f.merge_change.count
    rw [f.order_eq,order_toTree,hc] at hf
    dsimp [A,R]; omega
  have hmove : 1≤v+R ∧ v+R≤m-eps := by dsimp [v,eps]; omega
  let moved := (A-m).toNat
  let left := u+a+b+2-moved
  have hcast : (moved:Int)=v+R := by dsimp [moved,v]; omega
  have hsum : left+moved=u+a+b+2 := by dsimp [left]; omega
  have harg : m+v-p+2=(a:Int)+1+((b:Int)+1) := by dsimp [v,p,c]; omega
  obtain ⟨ord,diam,score⟩ := merge_balance_comparison f j left s moved hsum hj hh (height_toTree h e)
  have hMax := maximal _ ord diam
  have hprod := (balanced_leaf_product ((a:Int)+1) ((b:Int)+1)).1
  have hbal := Int.mul_nonneg (show 0≤3*(p-1) by dsimp [p]; omega)
    (show 0≤((a:Int)+1+((b:Int)+1))^2-((a:Int)+1+((b:Int)+1))%2-4*((a:Int)+1)*((b:Int)+1) by omega)
  have hpenalty := Int.mul_nonneg (show 0≤12*(moved:Int) by omega)
    (show 0≤R*(R-1)-f.moment by have := f.moment_bound; dsimp [R]; omega)
  have hlinear : (left:Int)+R-(s:Int)=v+R+eps := by omega
  change 3*(_-_)=(p-1)*(3*p*n-budgetNumerator ((a:Int)+1+((b:Int)+1)) p)+_
      +6*(moved:Int)*((left:Int)+R-s)*D-12*(moved:Int)*f.moment at score
  rw [hcast,hlinear,← harg] at score
  rw [hcast] at hpenalty
  change 0≤A-c ∧ mergedGap m v p n D eps (A-c)≤0
  have hnorm : A-c=R := by omega
  rw [hnorm]
  refine ⟨hR,?_⟩
  unfold mergedGap
  grind

private theorem excess_contradicts_interval {u a b h : Nat} {e : End h}
    (fork : HasFork u a b h e) (j s k : Nat) (hj : h≤j+2) (hh : j≤h)
    (order : ((toTree h e).join (stemStar j (s+1))).order=(k:Int)+h+j+2)
    (hm : 16≤k) (interval : boundary (((k/2:Nat):Int)-1) < ((toTree h e).join (stemStar j (s+1))).order)
    (maximal : ((toTree h e).join (stemStar j (s+1))).Maximises)
    (localBound : 3*((u:Int)+2)*((toTree h e).join (stemStar j (s+1))).order ≤
      budgetNumerator ((a:Int)+1+((b:Int)+1)) ((u:Int)+2))
    (budget : ((k/2:Nat):Int)≤(u:Int)+a+b+2)
    (excess : ((k/2:Nat):Int)<(size h e:Int)-(h+1)) : False := by
  let m : Int := ((k/2:Nat):Int)
  let eps : Int := 2*m+1-k
  let n := ((toTree h e).join (stemStar j (s+1))).order
  let A : Int := (size h e:Int)-(h+1)
  let c : Int := (u:Int)+a+b+2
  let R := A-c
  let v := c-m
  let p := (u:Int)+2
  let D := (h:Int)+j
  have ho : n=(k:Int)+h+j+2 := order
  have ha : A+s=k-1 := by
    simp only [n,order_join,order_toTree,stem_order,Int.natCast_succ] at ho
    dsimp [A]; omega
  have hD : D=n-2*m-3+eps := by dsimp [D,eps]; omega
  obtain ⟨hR,gain⟩ := excess_merge_bound fork j s k hj hh order maximal budget excess
  change 0≤R at hR
  change mergedGap m v p n D eps R≤0 at gain
  have harg : m+v-p+2=(a:Int)+1+((b:Int)+1) := by dsimp [v,p,c]; omega
  have hloc : 3*p*n≤budgetNumerator (m+v-p+2) p := by rw [harg]; exact localBound
  have hfit := fork_fits fork
  have he : 1≤v+R ∧ v+R≤m-eps := by dsimp [v,R,eps]; omega
  have heps : 0≤eps ∧ eps≤1 := by dsimp [eps,m]; omega
  have hpositive := interval_merged_positive m v p n eps R (by dsimp [m]; omega) interval heps
    (by dsimp [v]; omega) hR he (by dsimp [p,v,c]; omega) (by dsimp [p,eps]; omega) hloc
  rw [← hD] at hpositive
  omega

theorem side_budget_lower {h j u a b : Nat} {e : End h} {f : End j}
    (hj : h≤j+1) (hh : j≤h+1) (fork : HasFork u a b h e)
    (maximal : ((toTree h e).join (toTree j f)).Maximises) (m : Int)
    (interval : boundary (m-1)<((toTree h e).join (toTree j f)).order) :
    m≤(u:Int)+a+b+2 ∧ m≤(size h e:Int)-(h+1) := by
  obtain ⟨_,hi,fit,_⟩ := local_budget_of_fork hj hh fork maximal
  have hc : m≤(u:Int)+a+b+2 := by
    apply Classical.byContradiction
    intro hn
    have h : boundary ((a:Int)+1+((b:Int)+1)+((u:Int)+2)-2) ≤ boundary (m-1) := by
      by_cases he : (a:Int)+1+((b:Int)+1)+((u:Int)+2)-2 = m-1
      · simp [he]
      · exact Int.le_of_lt (boundary_strict_mono _ _ (by omega) (by omega))
    omega
  exact ⟨hc,by omega⟩

private theorem replace_exact_fork {h a b : Nat} {e : End h} (fork : ExactFork 0 a b h e)
    (i j : Nat) (count : i+j=a+b) :
    ∃ f : End h, (toTree h f).order=(toTree h e).order ∧
      (toTree h f).transmission=(toTree h e).transmission ∧
      (toTree h f).twiceW-(toTree h e).twiceW =
        4*(((i:Int)+1)*((j:Int)+1)-((a:Int)+1)*((b:Int)+1)) := by
  induction fork with
  | here =>
    refine ⟨(arm 0 i,[arm 0 j]),?_⟩
    let tip (x y : Nat) := (point.join (toTree 1 (arm 0 y))).join (toTree 1 (arm 0 x))
    change (tip i j).order=(tip a b).order ∧ (tip i j).transmission=(tip a b).transmission ∧
      (tip i j).twiceW-(tip a b).twiceW=4*(((i:Int)+1)*((j:Int)+1)-((a:Int)+1)*((b:Int)+1))
    have hc : (i:Int)+j=(a:Int)+b := by omega
    simp only [tip,arm_is_stemStar,stemStar,order_join,order_point,star_order,
      transmission_join,transmission_point,star_transmission,twiceW_join,twiceW_point,star_twiceW,
      Int.natCast_succ]
    grind
  | up fork ih =>
    obtain ⟨f,ho,ht,hs⟩ := ih
    refine ⟨(f,[]),?_⟩
    simp only [toTree,plant,order_join,order_point,transmission_join,transmission_point,
      twiceW_join,twiceW_point,ho,ht]
    grind

theorem exact_fork_balanced {h j a b : Nat} {e : End h} {f : End j}
    (hj : h≤j+1) (hh : j≤h+1) (fork : ExactFork 0 a b h e)
    (maximal : ((toTree h e).join (toTree j f)).Maximises) : a≤b+1 ∧ b≤a+1 := by
  have scores (i j' : Nat) (hs : i+j'=a+b) :
      ((i:Int)+1)*((j':Int)+1)≤((a:Int)+1)*((b:Int)+1) := by
    obtain ⟨E,ord,trans,hs⟩ := replace_exact_fork fork i j' hs
    have hOrder : ((toTree h E).join (toTree j f)).order=((toTree h e).join (toTree j f)).order := by simp [ord]
    have hDiameter : ((toTree h E).join (toTree j f)).diameter=((toTree h e).join (toTree j f)).diameter := by
      rw [central_join_diameter h j E f hj hh,central_join_diameter h j e f hj hh]
    have ht := maximal _ hOrder hDiameter
    simp only [twiceW_join,ord,trans] at ht
    omega
  constructor
  · apply Classical.byContradiction
    intro hgt
    have h := scores (a-1) (b+1) (by omega)
    have ha : (↑(a-1:Nat):Int)=(a:Int)-1 := by omega
    rw [ha] at h
    simp only [Int.natCast_succ] at h
    grind
  · apply Classical.byContradiction
    intro hgt
    have h := scores (a+1) (b-1) (by omega)
    have hb : (↑(b-1:Nat):Int)=(b:Int)-1 := by omega
    rw [hb] at h
    simp only [Int.natCast_succ] at h
    grind

private theorem interval_side {h j k : Nat} (e : End (h+1)) (f : End (j+1))
    (hj : h≤j+1) (hh : j≤h+1) (hk : 16≤k)
    (order : ((toTree (h+1) e).join (toTree (j+1) f)).order=(k:Int)+h+j+3)
    (interval : boundary (((k/2:Nat):Int)-1)<((toTree (h+1) e).join (toTree (j+1) f)).order)
    (maximal : ((toTree (h+1) e).join (toTree (j+1) f)).Maximises) :
    Classified h (boundary ((k/2:Nat):Int)) (k/2:Nat) e := by
  let m : Int := ((k/2:Nat):Int)
  let L := toTree (h+1) e
  let U := toTree (j+1) f
  have hunif : h+1≤j+1+1 := by omega
  have hv : j+1≤h+1+1 := by omega
  have hm : 8≤m := by dsimp [m]; omega
  rcases arm_or_fork h e with ⟨l,he⟩ | ⟨u,a,b,fork⟩
  · exact Or.inl ⟨l,he⟩
  obtain ⟨cmin,amin⟩ := side_budget_lower hunif hv fork maximal m interval
  obtain ⟨lo,_,fit,_⟩ := local_budget_of_fork hunif hv fork maximal
  let A : Int := (size (h+1) e:Int)-(h+2)
  have noExcess : A≤m := by
    apply Classical.byContradiction
    intro hn
    rcases arm_or_fork j f with ⟨s,equ⟩ | ⟨u',a',b',fork'⟩
    · subst f
      rw [arm_is_stemStar] at order interval maximal lo
      apply excess_contradicts_interval fork j s k (by omega) (by omega) (by omega)
        hk interval maximal lo cmin
      dsimp [A,m] at *
      omega
    · have swap := edgeSwap L U
      have hmax := transfer_maximises swap.order_eq swap.diameter_eq swap.twiceW_eq maximal
      have hInterval : boundary (m-1)<(U.join L).order := by rw [← swap.order_eq]; exact interval
      have ⟨_,hb⟩ := side_budget_lower hv hunif fork' hmax m hInterval
      simp only [order_join,order_toTree,Int.natCast_succ] at order fit amin hb
      dsimp [A] at hn
      omega
  have hsize : (size (h+1) e:Int)-(h+2)=m := by simp only [Int.natCast_succ] at amin; dsimp [A] at noExcess; omega
  have hc : (u:Int)+a+b+2=m := by simp only [Int.natCast_succ] at fit; omega
  have hp : (u:Int)+2=2 := by
    have harg : m-((u:Int)+2)+2=(a:Int)+1+((b:Int)+1) := by omega
    have hn := (interval_bounds m ((L.join U).order) hm interval).1
    exact interval_fork_length _ _ _ hm (by omega) hn (by rw [harg]; exact lo)
  have hu : u=0 := by omega
  subst u
  have he := fork.exhaustion (by omega)
  have hbal := exact_fork_balanced hunif hv he maximal
  exact Or.inr ⟨rfl,hsize,a,b,he,by omega,hbal.1,hbal.2⟩

private theorem interval_sorted_tips (g k l r : Nat) (s t : Bool) (hk : 16≤k)
    (counts : l+r=k-1) (sorted : l≤r) (hs : s=true → l=k/2) (ht : t=true → r=k/2)
    (interval : (g:Int)+k+5<boundary ((k/2:Nat):Int)) (maximal : (form g l r s t).Maximises) :
    form g l r s t=allSplit g k := by
  let lo := (k-1)/2
  let m := k/2
  have hm : 8≤m := by dsimp [m]; omega
  have hlo : 7≤lo := by dsimp [lo]; omega
  have hn : (form g l r s t).order=(g:Int)+k+5 := by rw [form_order]; omega
  have hd : (form g l r s t).diameter=(g:Int)+5 :=
    form_diameter _ _ _ _ _ (fun z => by have := hs z; omega) (fun z => by have := ht z; omega)
  have split_gain := allSplit_gain g k
  have hform := form_order g lo m false false
  change (allSplit g k).twiceW-(form g lo m false false).twiceW = _ at split_gain
  have hpos : (form g lo m false false).twiceW < (allSplit g k).twiceW := by
    rw [hform] at split_gain
    have he : (g:Int)+lo+m+6=(g:Int)+k+5 := by dsimp [lo,m]; omega
    rw [he] at split_gain
    by_cases h : k%2=1 <;> simp only [h,if_true,if_false] at split_gain <;> omega
  have someSplit : s=true ∨ t=true := by
    cases h₁ : s <;> cases h₂ : t <;> try simp
    rw [h₁,h₂] at maximal
    have hc : (l+1)+(r+1)=(lo+1)+(m+1) := by dsimp [lo,m]; omega
    have compare := (balanced_among_brooms (g+2) (l+1) (r+1) (lo+1) (m+1)
      (by omega) (by dsimp [lo,m]; omega) (by dsimp [lo,m]; omega) hc).1
    rw [← (unflaggedIso g l r).twiceW_eq,← (unflaggedIso g lo m).twiceW_eq] at compare
    have hw := maximal (allSplit g k) (by rw [allSplit_order _ _ (by omega), form_order]; omega)
      (by rw [allSplit_diameter _ _ hk, form_diameter _ _ _ _ _ (by simp) (by simp)])
    omega
  have hr : r=m := by
    rcases someSplit with h | h
    · have hmass := hs h
      dsimp [m]
      omega
    · exact ht h
  have hl : l=lo := by dsimp [lo,m] at *; omega
  subst r l
  have interval' : (g:Int)+k+5<boundary (m:Int) := interval
  have hright : t=true := by
    cases h : t
    · rw [h] at maximal hn hd
      have ht' := toggle_right g lo m s
      rw [hn] at ht'
      have hwin := maximal (form g lo m s true) (by rw [form_order,form_order])
        ((form_diameter _ _ _ _ _ (fun _ => by omega) (fun _ => by omega)).trans hd.symm)
      omega
    · rfl
  have hleft : s=(if k%2=1 then true else false) := by
    by_cases odd : k%2=1
    · simp only [if_pos odd]
      cases h : s
      · rw [h,hright] at maximal hn hd
        have same : lo=m := by dsimp [lo,m]; omega
        have ht' := toggle_left g lo m true
        have hb : boundary (lo:Int)=boundary (m:Int) := by rw [same]
        rw [hn,hb] at ht'
        have hwin := maximal (form g lo m true true) (by rw [form_order,form_order])
          ((form_diameter _ _ _ _ _ (fun _ => by omega) (fun _ => by omega)).trans hd.symm)
        omega
      · rfl
    · simp only [if_neg odd]
      cases h : s
      · rfl
      · have hh := hs h
        dsimp [lo,m] at *
        omega
  unfold allSplit
  rw [hleft,hright]

theorem interval_maximiser_classification (k d : Nat) (T : Tree) (hk : 16≤k)
    (hn : boundary (((k/2:Nat):Int)-1)<(k:Int)+d ∧ (k:Int)+d<boundary ((k/2:Nat):Int))
    (order : T.order=(k:Int)+d) (diameter : T.diameter=(d:Int)) (maximal : T.Maximises) :
    Nonempty (Iso T (allSplit (d-5) k)) := by
  let m := k/2
  have hbounds := interval_bounds (m:Int) ((k:Int)+d) (by dsimp [m]; omega) hn.1
  have hd : 6≤d := by dsimp [m] at hbounds; omega
  let h := d/2-2
  let j := (d-1)/2-2
  have hdiam : T.diameter=((h+2:Nat):Int)+1+(j+2:Nat) := by dsimp [h,j]; omega
  have hj : h+2≤j+2+1 := by dsimp [h,j]; omega
  have hh : j+2≤h+2+1 := by dsimp [h,j]; omega
  have hg : h+j=d-5 := by dsimp [h,j]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T (h+2) (j+2) hj hh hdiam maximal
  let P := toTree (h+2) e
  let Q := toTree (j+2) f
  let swap := edgeSwap P Q
  have ho : (P.join Q).order=T.order := iso.order_eq.symm
  have ho' : (Q.join P).order=T.order := swap.order_eq.symm.trans ho
  have mx := iso.maximises_iff.mp maximal
  have mx' := swap.maximises_iff.mp mx
  have l := interval_side (h:=h+1) (j:=j+1) (k:=k) e f (by omega) (by omega) hk
    (by rw [ho,order]; omega) (by rw [ho,order]; exact hn.1) mx
  have r := interval_side (h:=j+1) (j:=h+1) (k:=k) f e (by omega) (by omega) hk
    (by rw [ho',order]; omega) (by rw [ho',order]; exact hn.1) mx'
  obtain ⟨a,s,_,hs,⟨ha⟩⟩ := identified h m e l
  obtain ⟨b,t,_,ht,⟨hb⟩⟩ := identified j m f r
  let typ : Iso T (form (h+j) a b s t) := iso.trans ((ha.join hb).toIso.trans (Wiener.Centre.collect_stems _ _ h j))
  have c := typ.order_eq
  rw [order,form_order] at c
  have cnt : a+b=k-1 := by omega
  have hn' : ((h+j:Nat):Int)+k+5<boundary (m:Int) := by
    rw [hg]
    have ht : ((d-5:Nat):Int)+k+5=(k:Int)+d := by omega
    rw [ht]
    exact hn.2
  rw [← hg]
  by_cases hab : a≤b
  · have hshape := interval_sorted_tips (h+j) k a b s t hk cnt hab hs ht hn' (typ.maximises_iff.mp maximal)
    exact ⟨hshape ▸ typ⟩
  · let flipped := typ.trans (formSwap (h+j) a b s t)
    have hshape := interval_sorted_tips (h+j) k b a t s hk (by omega) (by omega) ht hs hn' (flipped.maximises_iff.mp maximal)
    exact ⟨hshape ▸ flipped⟩

/-- Corollary 1 includes existence and uniqueness among all trees in the model. -/
theorem interval_unique (k d : Nat) (hk : 16≤k)
    (hn : boundary (((k/2:Nat):Int)-1)<(k:Int)+d ∧ (k:Int)+d<boundary ((k/2:Nat):Int)) :
    (allSplit (d-5) k).UniquelyMaximises := by
  have hb := interval_bounds ((k/2:Nat):Int) ((k:Int)+d) (by omega) hn.1
  have hd : 5≤d := by omega
  apply unique_of_classification
  intro T ho hdi hmax
  rw [allSplit_order _ _ (by omega)] at ho
  rw [allSplit_diameter _ _ hk] at hdi
  obtain ⟨iso⟩ := interval_maximiser_classification k d T hk hn (by omega) (by omega) hmax
  exact ⟨iso.symm⟩

theorem interval_iff (k d : Nat) (T : Tree) (hk : 16≤k)
    (hn : boundary (((k/2:Nat):Int)-1)<(k:Int)+d ∧ (k:Int)+d<boundary ((k/2:Nat):Int))
    (order : T.order=(k:Int)+d) (diameter : T.diameter=(d:Int)) :
    T.Maximises ↔ Nonempty (Iso T (allSplit (d-5) k)) := by
  refine ⟨interval_maximiser_classification k d T hk hn order diameter,?_⟩
  rintro ⟨iso⟩
  exact iso.maximises_iff.mpr (interval_unique k d hk hn).1

theorem interval_value (k d : Nat) (hk : 16≤k)
    (hn : boundary (((k/2:Nat):Int)-1)<(k:Int)+d ∧ (k:Int)+d<boundary ((k/2:Nat):Int)) :
    (allSplit (d-5) k).wienerIndex=(balancedTree k d).wienerIndex+
      (2-(2*((k/2:Nat):Int)+1-k))*(boundary ((k/2:Nat):Int)-((k:Int)+d)) := by
  have hQ := interval_bounds ((k/2:Nat):Int) ((k:Int)+d) (by omega) hn.1
  have hd : 5≤d := by omega
  let g := d-5
  let S := form g ((k-1)/2) (k/2) false false
  let iso := (unsplit_is_paper_broom k g (by omega)).trans (toPaperBroom k (g+1))
  have he : g+1+1=d-3 := by dsimp [g]; omega
  have hb : S.twiceW=(balancedTree k d).twiceW := by
    have hiso := iso.twiceW_eq
    rw [he] at hiso
    exact hiso
  have h := allSplit_gain g k
  change (allSplit g k).twiceW-S.twiceW = _ at h
  have ho : (form g ((k-1)/2) (k/2) false false).order=(k:Int)+d := by
    rw [form_order]
    dsimp [g]; omega
  rw [hb,ho,twiceW_eq,twiceW_eq] at h
  have eps : 2*((k/2:Nat):Int)+1-k=if k%2=1 then 0 else 1 := by
    by_cases ho : k%2=1 <;> simp only [ho,if_true,if_false] <;> omega
  rw [eps]
  change (allSplit g k).wienerIndex = _
  by_cases odd : k%2=1 <;> simp only [odd,if_true,if_false] at h ⊢ <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem order101_analytic :
    ∃ T : Tree, T.order=101 ∧ T.diameter=75 ∧ T.UniquelyMaximises ∧ T.wienerIndex=156450 := by
  refine ⟨allSplit 70 26,by decide,by decide,interval_unique 26 75 (by decide) (by decide),?_⟩
  have hb : (balancedTree 26 75).twiceW=312876 := by decide
  have h := interval_value 26 75 (by decide) (by decide)
  rw [twiceW_eq] at hb
  have hc : (2-(2*((26/2:Nat):Int)+1-(↑(26:Nat):Int)))*
      (boundary ((26/2:Nat):Int)-((↑(26:Nat):Int)+(↑(75:Nat):Int)))=12 := by decide
  rw [hc] at h
  change (allSplit 70 26).wienerIndex = _ at h
  omega

end Wiener.CompactV6
