import Wiener.CompactEarlyScores

namespace Wiener.CompactV6.Levels

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

private theorem length_two {α : Type} (xs : List α) (h : xs.length=2) : ∃ a b, xs=[a,b] := by
  match xs with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h

private theorem length_three {α : Type} (xs : List α) (h : xs.length=3) : ∃ a b c, xs=[a,b,c] := by
  match xs with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

def singleChildFit (parent child : List Int) : Prop :=
  parent.length=2 → child.length=3 → ∃ a∈parent, ∃ b∈child, a=b+1

private theorem child_point (h : Nat) (e : End (h+1)) (count : (children h e).length=1) :
    ∃ f : End h, children h e=[f] ∧ (size (h+1) e:Int)=(size h f:Int)+1 := by
  obtain ⟨f,fs⟩ := e
  change fs.length+1=1 at count
  have hn : fs.length=0 := by omega
  have eq := List.length_eq_zero_iff.mp hn
  subst fs
  exact ⟨f,rfl,by simp [size]; omega⟩

private theorem forest_compatibility (h : Nat) (es : List (End (h+1))) :
    singleChildFit (orders (h+1) es) (orders h (es.flatMap (children h))) := by
  intro p c
  have hP : es.length=2 := by simpa [orders] using p
  obtain ⟨x,y,rfl⟩ := length_two es hP
  have both : (children h x).length+(children h y).length=3 := by
    simpa [orders,List.flatMap_cons,List.length_append] using c
  have h₁ : 1≤(children h x).length := by simp [children]
  have h₂ : 1≤(children h y).length := by simp [children]
  rcases two_parent_counts _ _ h₁ h₂ both with left | right
  · obtain ⟨f,hf,eq⟩ := child_point h x left
    refine ⟨(size (h+1) x:Int),by simp [orders],(size h f:Int),?_,eq⟩
    simp [orders,List.flatMap_cons,hf]
  · obtain ⟨f,hf,eq⟩ := child_point h y right
    refine ⟨(size (h+1) y:Int),by simp [orders],(size h f:Int),?_,eq⟩
    simp [orders,List.flatMap_cons,hf]

def consecutiveFits : List (List Int) → Prop
  | [] => True
  | x::xs => (∀ y, xs.head?=some y → singleChildFit x y) ∧ consecutiveFits xs

private theorem forest_head (h : Nat) (es : List (End h)) :
    (forestLayers h es).head?=some (orders h es) := by cases h <;> rfl

theorem forest_consecutive_fits (h : Nat) (es : List (End h)) :
    consecutiveFits (forestLayers h es) := by
  induction h with
  | zero => simp [forestLayers,consecutiveFits]
  | succ h ih =>
    refine ⟨?_,ih _⟩
    intro x hx
    change (forestLayers h (es.flatMap (children h))).head?=some x at hx
    rw [forest_head] at hx
    cases hx
    exact forest_compatibility h es

def loss (n : Int) (sizes : List Int) : Int := layerLimit n sizes-levelScore n sizes

private theorem loss_square (n : Int) (sizes : List Int) :
    loss n sizes=squareMass sizes -
      ((sizes.length:Int)*(sizes.sum/(sizes.length:Int))^2+(sizes.sum%(sizes.length:Int))*(2*(sizes.sum/(sizes.length:Int))+1)) := by
  unfold loss layerLimit
  rw [level_score_square]
  dsimp only
  omega

private theorem loss_nonneg (n : Int) (sizes : List Int) : 0≤loss n sizes := by
  have h := (level_cut_bound n sizes).1
  unfold loss
  omega

private theorem loss_even (n : Int) (sizes : List Int) : (loss n sizes)%2=0 := by
  let t := sizes.sum
  let q : Int := sizes.length
  let u := t/q
  let w := t%q
  have hs := Int.emod_add_mul_ediv t q
  have hsq := square_mass_parity sizes
  have hu := square_mass_parity [u]
  simp only [squareMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at hu
  have hp : u^2-u=2*((u^2-u)/2) := by omega
  have hdiff : q*u^2+w*(2*u+1)-t=2*(q*((u^2-u)/2)+u*w) := by
    change w+q*u=t at hs
    grind
  have he : (q*u^2+w*(2*u+1)-t)%2=0 := by omega
  rw [loss_square]
  change (squareMass sizes-(q*u^2+w*(2*u+1)))%2=0
  change (squareMass sizes-t)%2=0 at hsq
  omega

private theorem loss_sum_nonneg (n : Int) (layers : List (List Int)) :
    0≤(layers.map (loss n)).sum := by
  induction layers with
  | nil => simp
  | cons x xs ih => have h := loss_nonneg n x; simp only [List.map_cons,List.sum_cons]; omega

theorem loss_sum_eq (n : Int) (layers : List (List Int)) :
    (layers.map (loss n)).sum=(layers.map (layerLimit n)).sum-(layers.map (levelScore n)).sum := by
  induction layers with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,loss]; omega

theorem pair_loss_23336 (n : Int) (A B : List Int) (qa : A.length=2) (qb : B.length=3)
    (ma : A.sum=17) (mb : B.sum=15) (fit : singleChildFit A B) : 4≤loss n A+loss n B := by
  obtain ⟨x,y,rfl⟩ := length_two A qa
  obtain ⟨a,b,c,rfl⟩ := length_three B qb
  obtain ⟨parent,hP,child,hC,relation⟩ := fit qa qb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hP hC
  have single : x=a+1 ∨ x=b+1 ∨ x=c+1 ∨ y=a+1 ∨ y=b+1 ∨ y=c+1 := by omega
  have h := compatibility_23336 a b c x y (by simpa [Int.add_assoc] using mb) (by simpa using ma) single
  have ha := loss_square n [x,y]
  have hb := loss_square n [a,b,c]
  rw [qa,ma] at ha
  rw [qb,mb] at hb
  change loss n [x,y]=x^2+(y^2+0)-145 at ha
  change loss n [a,b,c]=a^2+(b^2+(c^2+0))-75 at hb
  have ea := loss_even n [x,y]
  have eb := loss_even n [a,b,c]
  omega

private theorem pair_loss_from_rounding (n : Int) (A B : List Int) (qa : A.length=2) (qb : B.length=3)
    (fit : singleChildFit A B)
    (incompatible : ∀ a b : Int, (a=A.sum/2 ∨ a=A.sum/2+1) → (b=B.sum/3 ∨ b=B.sum/3+1) → a≠b+1) :
    2≤loss n A+loss n B := by
  have ea := loss_even n A
  have eb := loss_even n B
  have ha := loss_nonneg n A
  have hb := loss_nonneg n B
  apply Classical.byContradiction
  intro h
  have eqA : levelScore n A=layerLimit n A := by unfold loss at *; omega
  have eqB : levelScore n B=layerLimit n B := by unfold loss at *; omega
  obtain ⟨a,ha,b,hb,he⟩ := fit qa qb
  have hA := (level_cut_bound n A).2.mp eqA a ha
  have hB := (level_cut_bound n B).2.mp eqB b hb
  rw [qa] at hA
  rw [qb] at hB
  exact incompatible a b hA hB he

theorem pair_loss_22238 (n : Int) (A B : List Int) (qa : A.length=2) (qb : B.length=3)
    (ma : A.sum=13) (mb : B.sum=11) (fit : singleChildFit A B) : 2≤loss n A+loss n B := by
  apply pair_loss_from_rounding n A B qa qb fit
  rw [ma,mb]
  exact compatibility_22238

theorem pair_loss_22337 (n : Int) (A B : List Int) (qa : A.length=2) (qb : B.length=3)
    (ma : A.sum=15) (mb : B.sum=13) (fit : singleChildFit A B) : 2≤loss n A+loss n B := by
  apply pair_loss_from_rounding n A B qa qb fit
  rw [ma,mb]
  exact compatibility_22337

private theorem length_five {α : Type} (xs : List α) (h : xs.length=5) : ∃ a b c d e, xs=[a,b,c,d,e] := by
  match xs with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

private theorem critical_profiles_check : (evenProfiles 8 10).all (fun L => decide (
    profileUpperInt 18 L≤759 ∨ L=[2,3,3,3,6] ∨ L=[2,2,2,3,8] ∨ L=[2,2,3,3,7]))=true := by decide

def evenUpperInt (k d : Nat) (L : List Nat) : Int :=
  if k=8 ∧ d=10 ∧ L=[2,3,3,3,6] then 757
  else if k=8 ∧ d=10 ∧ (L=[2,2,2,3,8] ∨ L=[2,2,3,3,7]) then 758
  else profileUpperInt (k+d) L

theorem corrected_profile_bound_810 (layers : List (List Int)) (hm : massMatches layers)
    (fits : consecutiveFits layers) (allowed : profile layers ∈ evenProfiles 8 10) :
    (layers.map (levelScore 18)).sum≤evenUpperInt 8 10 (profile layers) := by
  have hraw := of_decide_eq_true (List.all_eq_true.mp critical_profiles_check _ allowed)
  have hscore := loss_sum_eq 18 layers
  rw [profile_limit_agrees 18 _ hm] at hscore
  have hnonneg := loss_sum_nonneg 18 layers
  rcases hraw with good | critical
  · have not_23336 : profile layers ≠ [2,3,3,3,6] := fun h => by rw [h] at good; exact (by decide : ¬(761:Int)≤759) good
    have not_22238 : profile layers ≠ [2,2,2,3,8] := fun h => by rw [h] at good; exact (by decide : ¬(760:Int)≤759) good
    have not_22337 : profile layers ≠ [2,2,3,3,7] := fun h => by rw [h] at good; exact (by decide : ¬(760:Int)≤759) good
    simp only [evenUpperInt, not_23336, not_22238, not_22337, or_false,and_false,if_false]
    change _≤profileUpperInt 18 (profile layers)
    omega
  have n : (profile layers).length=5 := by rcases critical with e | e | e <;> rw [e] <;> decide
  have n' : layers.length=5 := by simpa [profile] using n
  obtain ⟨A,B,C,D,E,rfl⟩ := length_five layers n'
  have fitAB : singleChildFit A B := fits.1 B rfl
  have fitBC : singleChildFit B C := fits.2.1 C rfl
  have fitCD : singleChildFit C D := fits.2.2.1 D rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hscore ⊢
  have lA := loss_nonneg 18 A
  have lB := loss_nonneg 18 B
  have lC := loss_nonneg 18 C
  have lD := loss_nonneg 18 D
  have lE := loss_nonneg 18 E
  rcases critical with eq | eq | eq
  · rw [eq]
    change _≤757
    have tab : profileUpperInt 18 [2,3,3,3,6]=761 := by decide
    rw [eq,tab] at hscore
    simp only [profile,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
    obtain ⟨qA,qB,qC,qD,qE⟩ := eq
    have hA := hm.1
    have hB := hm.2.1
    simp only [profile,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,qA,qB,qC,qD,qE] at hA hB
    have pen := pair_loss_23336 18 A B qA qB (by omega) (by omega) fitAB
    omega
  · rw [eq]
    change _≤758
    have tab : profileUpperInt 18 [2,2,2,3,8]=760 := by decide
    rw [eq,tab] at hscore
    simp only [profile,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
    obtain ⟨qA,qB,qC,qD,qE⟩ := eq
    have hC := hm.2.2.1
    have hD := hm.2.2.2.1
    simp only [profile,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,qC,qD,qE] at hC hD
    have pen := pair_loss_22238 18 C D qC qD (by omega) (by omega) fitCD
    omega
  · rw [eq]
    change _≤758
    have tab : profileUpperInt 18 [2,2,3,3,7]=760 := by decide
    rw [eq,tab] at hscore
    simp only [profile,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
    obtain ⟨qA,qB,qC,qD,qE⟩ := eq
    have hB := hm.2.1
    have hC := hm.2.2.1
    simp only [profile,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,qB,qC,qD,qE] at hB hC
    have pen := pair_loss_22337 18 B C qB qC (by omega) (by omega) fitBC
    omega

theorem corrected_layer_bound_810 (layers : List (List Int)) (hm : massMatches layers)
    (fits : consecutiveFits layers) (allowed : profile layers ∈ evenProfiles 8 10) :
    (layers.map (levelScore 18)).sum≤759 := by
  have ok : (evenProfiles 8 10).all (fun p => decide (evenUpperInt 8 10 p≤759))=true := by decide
  exact Int.le_trans (corrected_profile_bound_810 layers hm fits allowed)
    (of_decide_eq_true (List.all_eq_true.mp ok _ allowed))

private theorem early_810_upper (T : Tree) (order : T.order=18) (diameter : T.diameter=10)
    (opt : T.Maximises) : T.wienerIndex≤759 := by
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends T 5 4 (by decide) (by decide) (by omega) opt
  let E : End 5 := (f,e.1::e.2)
  have he : toTree 5 E=(toTree 5 e).join (toTree 4 f) := rfl
  have hsize := iso.order_eq
  rw [←he,order_toTree,order] at hsize
  have hs : size 5 E=18 := by omega
  obtain ⟨inc,hi,repr⟩ := side_profile 4 E 2 (by simp [E,children])
  rw [hs] at hi
  have hprof : profile (sideLayers 5 E) ∈ evenProfiles 8 10 := List.mem_map.mpr ⟨inc,hi,repr.symm⟩
  have fit := forest_consecutive_fits 4 (children 4 E)
  have hm := forest_mass_matches 4 (children 4 E)
  have hupper := corrected_layer_bound_810 (sideLayers 5 E) hm fit hprof
  rw [←side_layer_cut_score] at hupper
  have hW := iso.twiceW_eq
  rw [←he,twiceW_eq,twiceW_eq,wienerIndex_eq_edgeCutSum (toTree 5 E),order_toTree,hs] at hW
  change 2*T.wienerIndex=2*edgeCutSum 18 (toTree 5 E) at hW
  omega

theorem early_810_score :
    let T := chainSupports 5 [1,2,2]
    T.order=18 ∧ T.diameter=10 ∧ T.wienerIndex=759 ∧ T.Maximises := by
  dsimp only
  let W := chainSupports 5 [1,2,2]
  have order : W.order=18 := by decide
  have diameter : W.diameter=10 := by decide
  have score : W.twiceW=1518 := by decide
  have w : W.wienerIndex=759 := by rw [twiceW_eq] at score; omega
  refine ⟨order,diameter,w,?_⟩
  obtain ⟨T,ht,dt,opt⟩ := maximiser_exists W
  have upper := early_810_upper T (ht.trans order) (dt.trans diameter) opt
  have lower := opt _ ht.symm dt.symm
  have s := twiceW_eq T
  have eq : T.twiceW=W.twiceW := by omega
  exact transfer_maximises ht dt eq opt

end Wiener.CompactV6.Levels
