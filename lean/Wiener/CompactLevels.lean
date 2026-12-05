import Wiener.CutSum

namespace Wiener.CompactV6.Levels

def squareMass (sizes : List Int) : Int := (sizes.map fun x => x^2).sum

/-- Integer tangent inequality for the level square sum. Equality forces each
subtree order to be one of the two adjacent balanced orders. -/
theorem integer_tangent (u x : Int) :
    (2*u+1)*x-u*(u+1) ≤ x^2 ∧
      ((2*u+1)*x-u*(u+1) = x^2 ↔ x=u ∨ x=u+1) := by
  have h : x^2-((2*u+1)*x-u*(u+1))=(x-u)*(x-u-1) := by grind
  by_cases h₁ : x<u
  · have hp := Int.mul_pos (show 0 < u-x by omega) (show 0 < u+1-x by omega)
    have hd : (x-u)*(x-u-1)=(u-x)*(u+1-x) := by grind
    omega
  · by_cases h₂ : u+1<x
    · have hp := Int.mul_pos (show 0 < x-u by omega) (show 0 < x-u-1 by omega)
      omega
    · have he : x=u ∨ x=u+1 := by omega
      rcases he with he | he <;> subst x <;> grind

theorem square_mass_tangent (sizes : List Int) (u : Int) :
    (2*u+1)*sizes.sum-(sizes.length:Int)*u*(u+1) ≤ squareMass sizes ∧
      ((2*u+1)*sizes.sum-(sizes.length:Int)*u*(u+1) = squareMass sizes ↔
        ∀ x ∈ sizes, x=u ∨ x=u+1) := by
  induction sizes with
  | nil => simp [squareMass]
  | cons x xs ih =>
    obtain ⟨hx,he⟩ := integer_tangent u x
    obtain ⟨ht,hte⟩ := ih
    have hd : squareMass (x::xs)=x^2+squareMass xs := rfl
    rw [hd, List.sum_cons, List.length_cons, Int.natCast_succ]
    have hsplit : (2*u+1)*(x+xs.sum)-(↑xs.length+1)*u*(u+1) =
        ((2*u+1)*x-u*(u+1))+((2*u+1)*xs.sum-(xs.length:Int)*u*(u+1)) := by grind
    rw [hsplit]
    simp only [List.mem_cons, forall_eq_or_imp, ← he, ← hte]
    omega

theorem level_square_bound (sizes : List Int) (u w : Int)
    (total : sizes.sum=(sizes.length:Int)*u+w) :
    (sizes.length:Int)*u^2+w*(2*u+1) ≤ squareMass sizes ∧
      ((sizes.length:Int)*u^2+w*(2*u+1) = squareMass sizes ↔
        ∀ x ∈ sizes, x=u ∨ x=u+1) := by
  have h := square_mass_tangent sizes u
  rw [total] at h
  have hh : (2*u+1)*((sizes.length:Int)*u+w)-(sizes.length:Int)*u*(u+1) =
      (sizes.length:Int)*u^2+w*(2*u+1) := by grind
  rw [hh] at h
  exact h

theorem square_mass_parity (sizes : List Int) : (squareMass sizes-sizes.sum)%2=0 := by
  induction sizes with
  | nil => decide
  | cons x xs ih =>
    have h : x^2-x=2*((x/2)*(x-1+x%2)) := by
      have ht : x=2*(x/2)+x%2 := by omega
      have hr : x%2=0 ∨ x%2=1 := by omega
      rcases hr with hr | hr <;> rw [hr] at ht ⊢ <;> grind
    have hx : (x^2-x)%2=0 := by omega
    change (x^2+squareMass xs-(x+xs.sum))%2=0
    omega

def validParts (lo a : Nat) : List Nat → Prop
  | [] => a=0
  | x::xs => lo≤x ∧ x≤a ∧ validParts x (a-x) xs

/-- The arguments are the number of remaining levels, the remaining mass,
and the minimum first increment. This enumerates lists of integers only. -/
def partitions : Nat → Nat → Nat → List (List Nat)
  | 0,a,_ => if a=0 then [[]] else []
  | h+1,a,lo => (List.range (a+1)).flatMap fun x =>
      if lo≤x then (partitions h (a-x) x).map (x::·) else []

theorem mem_partitions (h a lo : Nat) (xs : List Nat) :
    xs ∈ partitions h a lo ↔ xs.length=h ∧ validParts lo a xs := by
  induction h generalizing a lo xs with
  | zero => cases xs <;> by_cases ha : a=0 <;> simp [partitions,validParts,ha]
  | succ h ih =>
    cases xs with
    | nil => simp [partitions, List.mem_flatMap]
    | cons y ys =>
      constructor
      · intro hm
        simp only [partitions, List.mem_flatMap, List.mem_range] at hm
        obtain ⟨x,hx,hm⟩ := hm
        split at hm
        · rename_i hlo
          obtain ⟨zs,hzs,he⟩ := List.mem_map.mp hm
          cases he
          have ht := (ih (a-y) y ys).mp hzs
          exact ⟨by simp [ht.1],hlo,by omega,ht.2⟩
        · simp at hm
      · rintro ⟨hlen,hlo,hy,ha⟩
        apply List.mem_flatMap.mpr
        refine ⟨y,List.mem_range.mpr (by omega),?_⟩
        rw [if_pos hlo]
        exact List.mem_map.mpr ⟨ys,(ih _ _ _).mpr ⟨by simpa using hlen, ha⟩,rfl⟩

def balancedSquares (t q : Nat) : Nat :=
  let u := t/q
  q*u^2+(t%q)*(2*u+1)

def upperBound (n : Nat) (profile : List Nat) : Nat :=
  (profile.foldr (fun q (t,w) => (q+t,w+n*(q+t)-balancedSquares (q+t) q)) (0,0)).2

def evenProfiles (k d : Nat) : List (List Nat) :=
  (partitions (d/2) (k-1) 0).map (List.map (2+·))

def oddProfiles (d a : Nat) : List (List Nat) :=
  (partitions (d/2) a 0).map (List.map (1+·))

def sideUpper (n d a : Nat) : Nat :=
  (oddProfiles d a).foldl (fun w L => max w (upperBound n L)) 0

def pairedUpper (k d a : Nat) : Nat :=
  let b := k-1-a
  sideUpper (k+d) d a + sideUpper (k+d) d b + (d/2+1+a)*(d/2+1+b)

def evenCells : List (Nat × Nat × List Nat) :=
  [(6,4,[112,117,114]), (6,6,[215,218,213,220,215]), (7,4,[140,146,144,140]),
   (7,6,[260,264,260,254,270,264,256]), (8,4,[170,179,178,173]),
   (8,6,[307,314,311,304,322,317,310,309]), (8,8,[500,505,500,491,509,502,493,490,516,507,493]),
   (8,10,[757,760,753,742,760,751,740,735,761,750,732,759,748])]

def oddCells : List (Nat × Nat × List Nat × List Nat) :=
  [(6,5,[28,44,58,72,88,102],[154,160,160]),
   (7,5,[31,49,65,80,98,114,130],[188,195,198,196]),
   (7,7,[70,99,124,145,169,198,223],[333,342,341,339]),
   (8,5,[34,54,72,88,108,126,144,162],[226,234,238,238]),
   (8,7,[76,108,136,160,184,216,244,272],[392,402,406,400]),
   (8,9,[140,186,226,260,290,326,372,412],[612,624,622,622])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem profile_table :
    evenCells.length=8 ∧ oddCells.length=6 ∧
    (evenCells.map fun (k,d,_) => (evenProfiles k d).length).sum=55 ∧
    (oddCells.map fun (k,d,_,_) => ((List.range k).map fun a => (oddProfiles d a).length).sum).sum=140 ∧
    evenCells.all (fun (k,d,expected) => decide ((evenProfiles k d).map (upperBound (k+d))=expected))=true ∧
    oddCells.all (fun (k,d,sides,pairs) => decide (
      (List.range k).map (sideUpper (k+d) d)=sides ∧
      (List.range ((k-1)/2+1)).map (pairedUpper k d)=pairs))=true := by
  decide

private theorem near_balanced_three (a b c : Int) (total : a+b+c=15)
    (sq : a^2+b^2+c^2≤77) : a≤6 ∧ b≤6 ∧ c≤6 := by
  have bound (x y z : Int) (ht : x+y+z=15) (hs : x^2+y^2+z^2≤77) : x≤6 := by
    apply Classical.byContradiction
    intro hn
    have h₁ := (integer_tangent 4 y).1
    have h₂ := (integer_tangent 4 z).1
    have hs := Int.mul_nonneg (show 0≤x-7 by omega) (show 0≤x-2 by omega)
    grind
  exact ⟨bound a b c total sq,bound b a c (by omega) (by omega),bound c a b (by omega) (by omega)⟩

theorem two_parent_counts (a b : Nat) (ha : 1≤a) (hb : 1≤b) (total : a+b=3) : a=1 ∨ b=1 := by
  omega

/-- Subtree orders for `L=(2,3,3,3,6)` cannot have a total square deficit of at most two.
The single-child parent's order is one more than one of the three child orders. -/
theorem compatibility_23336 (a b c x y : Int) (child_mass : a+b+c=15)
    (parent_mass : x+y=17) (single : x=a+1 ∨ x=b+1 ∨ x=c+1 ∨ y=a+1 ∨ y=b+1 ∨ y=c+1) :
    2 < (a^2+b^2+c^2-75)+(x^2+y^2-145) := by
  have p := (integer_tangent 8 x).1
  have q := (integer_tangent 8 y).1
  have hmin : 145≤x^2+y^2 := by omega
  apply Classical.byContradiction
  intro hn
  have hchildren := near_balanced_three a b c child_mass (by omega)
  have hsmall : x≤7 ∨ y≤7 := by omega
  have childmin : 75≤a^2+b^2+c^2 := by
    have sa := (integer_tangent 5 a).1
    have sb := (integer_tangent 5 b).1
    have sc := (integer_tangent 5 c).1
    omega
  have hbound (u v : Int) (hm : u+v=17) (hu : u≤7) : 149≤u^2+v^2 := by
    have prod := Int.mul_nonneg (show 0≤7-u by omega) (show 0≤10-u by omega)
    have id : v=17-u := by omega
    rw [id]
    grind
  rcases hsmall with hx | hy
  · have := hbound x y parent_mass hx
    omega
  · have := hbound y x (by omega) hy
    omega

/-- The other two profiles with raw score 760 cannot attain equality at
adjacent levels when a parent has a single child. -/
theorem compatibility_22238 (parent child : Int) (hp : parent=6 ∨ parent=7)
    (hc : child=3 ∨ child=4) : parent≠child+1 := by omega

theorem compatibility_22337 (parent child : Int) (hp : parent=7 ∨ parent=8)
    (hc : child=4 ∨ child=5) : parent≠child+1 := by omega

def correctedEven (k d : Nat) (L : List Nat) : Nat :=
  if k=8 ∧ d=10 then
    if L=[2,3,3,3,6] then 757
    else if L=[2,2,2,3,8] ∨ L=[2,2,3,3,7] then 758
    else upperBound (k+d) L
  else upperBound (k+d) L

def evenWinners : List (Nat × Nat × Nat × List (List Nat)) :=
  [(6,4,117,[[3,6]]), (6,6,220,[[3,3,5]]), (7,4,146,[[3,7]]),
   (7,6,270,[[3,3,6]]), (8,4,179,[[3,8]]), (8,6,322,[[3,3,7]]),
   (8,8,516,[[3,3,3,6]]), (8,10,759,[[3,3,3,3,5]])]

def oddWinners : List (Nat × Nat × Nat × List (List Nat × List Nat)) :=
  [(6,5,160,[([1,2],[2,4]),([1,3],[2,3])]), (7,5,198,[([1,3],[2,4])]),
   (7,7,342,[([1,1,2],[2,2,4])]),
   (8,5,238,[([1,3],[2,5]),([1,4],[2,4]),([2,3],[2,4])]),
   (8,7,406,[([1,1,3],[2,2,4])]), (8,9,624,[([1,1,1,2],[2,2,2,4])])]

def winningOddProfiles (k d score : Nat) : List (List Nat × List Nat) :=
  (List.range ((k-1)/2+1)).flatMap fun a =>
    let b := k-1-a
    if pairedUpper k d a=score then
      ((oddProfiles d a).filter (fun L => upperBound (k+d) L==sideUpper (k+d) d a)).flatMap fun L =>
        ((oddProfiles d b).filter (fun R => upperBound (k+d) R==sideUpper (k+d) d b)).map fun R => (L,R)
    else []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem winning_profile_table :
    evenWinners.all (fun (k,d,score,Ls) =>
      (evenProfiles k d).all (fun L => decide (correctedEven k d L≤score)) &&
        decide ((evenProfiles k d).filter (fun L => correctedEven k d L==score)=Ls))=true ∧
    oddWinners.all (fun (k,d,score,ps) =>
      (List.range ((k-1)/2+1)).all (fun a => decide (pairedUpper k d a≤score)) &&
        decide (winningOddProfiles k d score=ps))=true := by
  decide

end Wiener.CompactV6.Levels
