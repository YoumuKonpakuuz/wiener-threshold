import Wiener.CompactLevels
import Wiener.Ends

namespace Wiener.CompactV6.Levels

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

def children (h : Nat) (e : End (h+1)) : List (End h) := e.1::e.2

def orders (h : Nat) (es : List (End h)) : List Int := es.map fun e => (size h e:Int)

/-- Descendant subtree orders grouped by depth, starting at the roots of a forest. -/
def forestLayers : (h : Nat) → List (End h) → List (List Int)
  | 0,es => [orders 0 es]
  | h+1,es => orders (h+1) es :: forestLayers h (es.flatMap (children h))

def sideLayers : (h : Nat) → End h → List (List Int)
  | 0,_ => []
  | h+1,e => forestLayers h (children h e)

def levelScore (n : Int) (sizes : List Int) : Int := (sizes.map fun q => q*(n-q)).sum

private theorem sum_append_int (xs ys : List Int) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih]; omega

private def forestScore (n : Int) (h : Nat) (es : List (End h)) : Int :=
  (es.map fun e => edgeCutSum n (toTree h e)+(size h e:Int)*(n-size h e)).sum

private theorem forest_append (n : Int) {h : Nat} (xs ys : List (End h)) :
    forestScore n h (xs++ys)=forestScore n h xs+forestScore n h ys := by
  simp only [forestScore,List.map_append,sum_append_int]

private theorem plant_cut_score (n : Int) (h : Nat) (es : List (End h)) :
    edgeCutSum n (plant (toTree h) es)=forestScore n h es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [plant,edgeCutSum_join,order_toTree,ih,forestScore,List.map_cons,List.sum_cons]
    omega

private theorem forest_point_score (n : Int) (es : List (End 0)) :
    forestScore n 0 es=levelScore n (orders 0 es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e
    simp only [forestScore,orders,levelScore,List.map_cons,List.sum_cons,toTree,edgeCutSum,cutOrders,
      List.map_nil,List.sum_nil,Int.zero_add]
    simpa only [forestScore,orders,levelScore,toTree,edgeCutSum,cutOrders,List.map_nil,List.sum_nil,Int.zero_add]
      using congrArg (fun v : Int => (size 0 () : Int)*(n-size 0 ())+v) ih

private theorem forest_decompose (n : Int) (h : Nat) (es : List (End (h+1))) :
    forestScore n (h+1) es=levelScore n (orders (h+1) es)+forestScore n h (es.flatMap (children h)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hc : edgeCutSum n (toTree (h+1) e)=forestScore n h (children h e) := by
      cases e
      exact plant_cut_score n h _
    have hFirst : forestScore n (h+1) (e::es)=edgeCutSum n (toTree (h+1) e)+
        (size (h+1) e:Int)*(n-size (h+1) e)+forestScore n (h+1) es := rfl
    have hSecond : levelScore n (orders (h+1) (e::es))=
        (size (h+1) e:Int)*(n-size (h+1) e)+levelScore n (orders (h+1) es) := rfl
    rw [hFirst,hSecond,hc,ih,List.flatMap_cons,forest_append]
    omega

theorem forest_layer_cut_score (n : Int) (h : Nat) (es : List (End h)) :
    forestScore n h es=((forestLayers h es).map (levelScore n)).sum := by
  induction h with
  | zero => simp [forestLayers,forest_point_score]
  | succ h ih => simp only [forestLayers,List.map_cons,List.sum_cons,forest_decompose,ih]

theorem side_layer_cut_score (n : Int) (h : Nat) (e : End h) :
    edgeCutSum n (toTree h e)=((sideLayers h e).map (levelScore n)).sum := by
  cases h with
  | zero => rfl
  | succ h =>
    change edgeCutSum n (plant (toTree h) (children h e))=_
    rw [plant_cut_score,forest_layer_cut_score]
    rfl

def layerLimit (n : Int) (sizes : List Int) : Int :=
  let q := (sizes.length:Int)
  let t := sizes.sum
  let u := t/q
  let w := t%q
  n*t-(q*u^2+w*(2*u+1))

theorem level_score_square (n : Int) (sizes : List Int) :
    levelScore n sizes=n*sizes.sum-squareMass sizes := by
  induction sizes with
  | nil => simp [levelScore,squareMass]
  | cons x xs ih =>
    change x*(n-x)+levelScore n xs=n*(x+xs.sum)-(x^2+squareMass xs)
    rw [ih]
    grind

theorem level_cut_bound (n : Int) (sizes : List Int) :
    levelScore n sizes≤layerLimit n sizes ∧
      (levelScore n sizes=layerLimit n sizes ↔
        ∀ x ∈ sizes, x=sizes.sum/(sizes.length:Int) ∨ x=sizes.sum/(sizes.length:Int)+1) := by
  let t := sizes.sum
  let q := (sizes.length:Int)
  have hs : sizes.sum=q*(t/q)+t%q := by exact (Int.emod_add_mul_ediv t q).symm.trans (by omega)
  have hv := level_score_square n sizes
  obtain ⟨lo,eq⟩ := level_square_bound sizes (t/q) (t%q) hs
  change q*(t/q)^2+(t%q)*(2*(t/q)+1)≤squareMass sizes at lo
  change (q*(t/q)^2+(t%q)*(2*(t/q)+1)=squareMass sizes ↔ ∀ x ∈ sizes, x=t/q ∨ x=t/q+1) at eq
  change levelScore n sizes≤n*t-(q*(t/q)^2+(t%q)*(2*(t/q)+1)) ∧ _
  rw [hv]
  change n*t-squareMass sizes≤n*t-(q*(t/q)^2+(t%q)*(2*(t/q)+1)) ∧
      (n*t-squareMass sizes=n*t-(q*(t/q)^2+(t%q)*(2*(t/q)+1)) ↔ ∀ x ∈ sizes, x=t/q ∨ x=t/q+1)
  constructor
  · omega
  · rw [←eq]
    omega

theorem side_layer_upper (n : Int) (h : Nat) (e : End h) :
    edgeCutSum n (toTree h e)≤((sideLayers h e).map (layerLimit n)).sum := by
  rw [side_layer_cut_score]
  generalize sideLayers h e = layers
  induction layers with
  | nil => simp
  | cons x xs ih =>
    have h := (level_cut_bound n x).1
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem orders_append {h : Nat} (xs ys : List (End h)) :
    (orders h (xs++ys)).sum=(orders h xs).sum+(orders h ys).sum := by
  simp only [orders,List.map_append,sum_append_int]

private theorem orders_child (h : Nat) (e : End (h+1)) :
    (size (h+1) e:Int)=1+(orders h (children h e)).sum := by
  have hsum (xs : List (End h)) : ((xs.map (size h)).sum:Nat)=(orders h xs).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((size h x+(xs.map (size h)).sum:Nat):Int)=(size h x:Int)+(orders h xs).sum
      rw [Int.natCast_add,ih]
  obtain ⟨x,xs⟩ := e
  change ((1+size h x+(xs.map (size h)).sum:Nat):Int)=1+(orders h (x::xs)).sum
  rw [← hsum]
  simp only [List.map_cons,List.sum_cons,Int.natCast_add]
  omega

private theorem orders_step (h : Nat) (es : List (End (h+1))) :
    (orders (h+1) es).sum=(es.length:Int)+(orders h (es.flatMap (children h))).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (size (h+1) e:Int)+(orders (h+1) es).sum = _
    rw [List.length_cons,Int.natCast_succ,List.flatMap_cons,orders_append,orders_child,ih]
    omega

private theorem orders_unit (es : List (End 0)) : (orders 0 es).sum=es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change 1+(orders 0 es).sum=((es.length+1:Nat):Int)
    rw [ih,Int.natCast_succ]
    omega

def profile (layers : List (List Int)) : List Nat := layers.map List.length

theorem forest_profile_mass (h : Nat) (es : List (End h)) :
    ((profile (forestLayers h es)).sum:Nat)=(orders h es).sum := by
  induction h with
  | zero => simpa [forestLayers,profile,orders] using (orders_unit es).symm
  | succ h ih =>
    have hlen : (orders (h+1) es).length=es.length := by simp [orders]
    change ((((orders (h+1) es).length+(profile (forestLayers h (es.flatMap (children h)))).sum):Nat):Int)=_
    rw [Int.natCast_add,hlen,ih,orders_step]

def massMatches : List (List Int) → Prop
  | [] => True
  | layer::rest => layer.sum=((profile (layer::rest)).sum:Nat) ∧ massMatches rest

theorem forest_mass_matches (h : Nat) (es : List (End h)) : massMatches (forestLayers h es) := by
  induction h with
  | zero =>
    change (orders 0 es).sum=(((profile (forestLayers 0 es)).sum:Nat):Int) ∧ True
    exact ⟨(forest_profile_mass 0 es).symm,True.intro⟩
  | succ h ih => exact ⟨(forest_profile_mass (h+1) es).symm,ih _⟩

def countsGrow (lo : Nat) : List Nat → Prop
  | [] => True
  | x::xs => lo≤x ∧ countsGrow x xs

private theorem grow_weaken {a b : Nat} {xs : List Nat} (h : a≤b) (grow : countsGrow b xs) : countsGrow a xs := by
  cases xs with
  | nil => exact True.intro
  | cons x xs => exact ⟨Nat.le_trans h grow.1,grow.2⟩

private theorem children_count (h : Nat) (es : List (End (h+1))) : es.length≤(es.flatMap (children h)).length := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,children]; omega

theorem forest_counts_grow (h : Nat) (es : List (End h)) : countsGrow es.length (profile (forestLayers h es)) := by
  have hlen (h : Nat) (xs : List (End h)) : (orders h xs).length=xs.length := by simp [orders]
  induction h with
  | zero => simp [forestLayers,profile,countsGrow,hlen]
  | succ h ih =>
    have hg := ih (es.flatMap (children h))
    change countsGrow es.length ((orders (h+1) es).length::profile (forestLayers h (es.flatMap (children h))))
    rw [hlen]
    exact ⟨by omega,grow_weaken (children_count h es) hg⟩

private theorem increment_parts (b lo : Nat) (xs : List Nat) (h : b≤lo) (grow : countsGrow lo xs) :
    let inc := xs.map (·-b)
    validParts (lo-b) inc.sum inc ∧ inc.sum+b*xs.length=xs.sum ∧ inc.map (b+·)=xs := by
  induction xs generalizing lo with
  | nil => simp [validParts]
  | cons x xs ih =>
    have hlo : lo≤x := grow.1
    have hbx := Nat.le_trans h grow.1
    obtain ⟨hg,hm,hi⟩ := ih x hbx grow.2
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.map_map,validParts,Nat.mul_succ] at *
    have sub : x-b+(xs.map (·-b)).sum-(x-b)=(xs.map (·-b)).sum := by omega
    have eq : b+(x-b)=x := by omega
    refine ⟨⟨by omega,by omega,by rw [sub]; exact hg⟩,by omega,?_⟩
    simp only [eq,hi]

theorem side_profile (h : Nat) (e : End (h+1)) (b : Nat) (hb : b≤(children h e).length) :
    ∃ inc ∈ partitions (h+1) (size (h+1) e-1-b*(h+1)) 0,
      profile (sideLayers (h+1) e)=inc.map (b+·) := by
  let xs := profile (sideLayers (h+1) e)
  have hlen : xs.length=h+1 := by
    have hf (j : Nat) (es : List (End j)) : (profile (forestLayers j es)).length=j+1 := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [forestLayers,profile,List.map_cons,List.length_cons]; exact congrArg (·+1) (ih _)
    exact hf h (children h e)
  have hm : xs.sum=size (h+1) e-1 := by
    have hmass := forest_profile_mass h (children h e)
    have step := orders_child h e
    change (xs.sum:Int)=(orders h (children h e)).sum at hmass
    omega
  have grow := grow_weaken hb (forest_counts_grow h (children h e))
  obtain ⟨valid,sums,back⟩ := increment_parts b b xs (by omega) grow
  let inc := xs.map (·-b)
  have cnt : inc.sum=size (h+1) e-1-b*(h+1) := by change inc.sum+b*xs.length=xs.sum at sums; rw [hlen,hm] at sums; omega
  refine ⟨inc,(mem_partitions _ _ _ _).mpr ⟨by simp [inc,hlen],?_⟩,back.symm⟩
  change validParts (b-b) inc.sum inc at valid
  rw [←cnt]
  simpa only [Nat.sub_self] using valid

def profileUpperInt (n : Int) : List Nat → Int
  | [] => 0
  | q::qs => n*((q::qs).sum:Nat) - (balancedSquares (q::qs).sum q:Int) + profileUpperInt n qs

theorem profile_limit_agrees (n : Int) (layers : List (List Int)) (hm : massMatches layers) :
    (layers.map (layerLimit n)).sum=profileUpperInt n (profile layers) := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    have h : layer.sum=((profile (layer::rest)).sum:Nat) := hm.1
    have ht := ih hm.2
    change layerLimit n layer + (rest.map (layerLimit n)).sum =
      n*((profile (layer::rest)).sum:Nat) -
        (balancedSquares (profile (layer::rest)).sum layer.length:Int) + profileUpperInt n (profile rest)
    rw [ht]
    unfold layerLimit balancedSquares
    rw [h]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natCast_ediv,Int.natCast_emod]
    rfl

theorem side_layer_scalar_bound (n : Int) (h : Nat) (e : End (h+1)) :
    edgeCutSum n (toTree (h+1) e)≤profileUpperInt n (profile (sideLayers (h+1) e)) := by
  have hB := side_layer_upper n (h+1) e
  have hm : massMatches (sideLayers (h+1) e) := forest_mass_matches h (children h e)
  rw [profile_limit_agrees n _ hm] at hB
  exact hB

end Wiener.CompactV6.Levels
