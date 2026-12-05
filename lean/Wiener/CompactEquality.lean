import Wiener.CompactLevelTrees
import Wiener.Reindex

namespace Wiener.CompactV6.Levels

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

theorem plant_permutation {α : Type} (f : α → Tree) {xs ys : List α}
    (perm : xs.Perm ys) : Nonempty (RootIso (plant f xs) (plant f ys)) := by
  induction perm with
  | nil => exact ⟨RootIso.refl _⟩
  | cons x _ ih => obtain ⟨i⟩ := ih; exact ⟨i.join (RootIso.refl (f x))⟩
  | swap x y xs => exact ⟨siblings (plant f xs) (f x) (f y)⟩
  | trans _ _ p q => obtain ⟨i⟩ := p; obtain ⟨j⟩ := q; exact ⟨i.trans j⟩

private theorem forest_profile_head (h : Nat) (es : List (End h)) :
    (profile (forestLayers h es)).head? = some es.length := by
  cases h <;> simp [profile, forestLayers, orders]

private theorem children_at_least_one (h : Nat) (es : List (End (h+1))) :
    es.length ≤ (es.flatMap (children h)).length := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.length_cons,List.flatMap_cons,List.length_append,children]; omega

private theorem unary_of_constant_count (h : Nat) (es : List (End (h+1)))
    (eqn : (es.flatMap (children h)).length = es.length) :
    ∀ e ∈ es, e.2 = [] := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have tail := children_at_least_one h es
    simp only [List.flatMap_cons,List.length_append,children,List.length_cons] at eqn
    have hz : e.2.length = 0 := by omega
    have ht : (es.flatMap (children h)).length = es.length := by omega
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.length_eq_zero_iff.mp hz
    · exact ih ht v hv

private theorem unary_flatMap (h : Nat) (es : List (End (h+1)))
    (unary : ∀ e ∈ es, e.2 = []) : es.flatMap (children h) = es.map Prod.fst := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := unary e (by simp)
    rw [List.flatMap_cons, List.map_cons, children, he, List.singleton_append]
    exact congrArg (e.1 :: ·) (ih (fun a ha => unary a (by simp [ha])))

private theorem unit_lists (xs : List Unit) : xs = List.replicate xs.length () := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp only [List.length_cons, List.replicate_succ]; rw [←ih]

private theorem forest_of_arms (h : Nat) (es : List (End (h+1))) (q t : Nat)
    (pr : profile (forestLayers (h+1) es) = List.replicate (h+1) q ++ [t]) :
    ∃ xs : List Nat, es = xs.map (arm h) := by
  induction h with
  | zero =>
    refine ⟨es.map (fun e => e.2.length), ?_⟩
    rw [List.map_map]
    calc
      es = es.map id := by simp
      _ = _ := by
        apply List.map_congr_left
        intro x _
        obtain ⟨head,tail⟩ := x
        cases head
        exact Prod.ext rfl (unit_lists tail)
  | succ h ih =>
    change (orders (h+2) es).length :: profile (forestLayers (h+1) (es.flatMap (children (h+1)))) =
      q :: (List.replicate (h+1) q ++ [t]) at pr
    simp only [List.cons.injEq] at pr
    have a : es.length = q := by simpa [orders] using pr.1
    have tail : profile (forestLayers (h+1) (es.flatMap (children (h+1)))) =
        List.replicate (h+1) q ++ [t] := pr.2
    have b : (es.flatMap (children (h+1))).length = q := by
      have m := congrArg List.head? tail
      rw [forest_profile_head] at m
      simpa [List.replicate_succ] using m
    have un := unary_of_constant_count (h+1) es (b.trans a.symm)
    obtain ⟨xs,hx⟩ := ih (es.flatMap (children (h+1))) tail
    refine ⟨xs, ?_⟩
    have rebuild : es = (es.map Prod.fst).map (fun x : End (h+1) => (x,[])) := by
      rw [List.map_map]
      calc
        es = es.map id := by simp
        _ = _ := by
          apply List.map_congr_left
          intro e he
          change e = (e.1, [])
          exact Prod.ext rfl (un e he)
    rw [←unary_flatMap (h+1) es un, hx, List.map_map] at rebuild
    exact rebuild

private theorem arm_flatMap (h : Nat) (xs : List Nat) :
    (xs.map (arm (h+1))).flatMap (children (h+1)) = xs.map (arm h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change arm h x :: (xs.map (arm (h+1))).flatMap (children (h+1)) = _
    rw [ih, List.map_cons]

private theorem support_orders (h : Nat) (xs : List Nat) :
    ∃ last, (forestLayers (h+1) (xs.map (arm h))).drop h =
      [xs.map (fun a : Nat => (a:Int)+2),last] := by
  induction h with
  | zero =>
    refine ⟨orders 0 ((xs.map (arm 0)).flatMap (children 0)),?_⟩
    simp [forestLayers, orders, List.map_map, Function.comp_def, arm_size]
  | succ h ih =>
    simpa only [forestLayers, List.drop_succ_cons, arm_flatMap] using ih

private theorem massMatches_drop (n : Nat) (layers : List (List Int))
    (h : massMatches layers) : massMatches (layers.drop n) := by
  induction n generalizing layers with
  | zero => exact h
  | succ n ih => cases layers with
    | nil => exact True.intro
    | cons x xs => exact ih xs h.2

theorem level_eq_of_sum_eq (n : Int) (layers : List (List Int))
    (h : (layers.map (levelScore n)).sum = (layers.map (layerLimit n)).sum) :
    ∀ L ∈ layers, levelScore n L = layerLimit n L := by
  have le_sum (ls : List (List Int)) : (ls.map (levelScore n)).sum ≤ (ls.map (layerLimit n)).sum := by
    induction ls with
    | nil => simp
    | cons a as ih =>
      have ha := (level_cut_bound n a).1
      simp only [List.map_cons,List.sum_cons]; omega
  induction layers with
  | nil => simp
  | cons x xs ih =>
    have hx := (level_cut_bound n x).1
    have ht := le_sum xs
    simp only [List.map_cons,List.sum_cons] at h
    intro L hl
    rcases List.mem_cons.mp hl with rfl | hl
    · omega
    · exact ih (by omega) L hl

private theorem two_values_count (m : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x=m ∨ x=m+1) :
    xs.count m + xs.count (m+1) = xs.length ∧
      xs.sum = m*xs.length + xs.count (m+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨len, total⟩ := ih (fun a ha => h a (by simp [ha]))
    rcases h x (by simp) with rfl | rfl
    · simp [Nat.mul_succ]; omega
    · simp [Nat.mul_succ]; omega

private theorem balanced_perm (m : Nat) (xs ys : List Nat)
    (len : xs.length=ys.length) (total : xs.sum=ys.sum)
    (hx : ∀ x ∈ xs, x=m ∨ x=m+1) (hy : ∀ y ∈ ys, y=m ∨ y=m+1) : xs.Perm ys := by
  obtain ⟨l₁,s₁⟩ := two_values_count m xs hx
  obtain ⟨l₂,s₂⟩ := two_values_count m ys hy
  rw [len] at l₁
  rw [len,total] at s₁
  apply List.perm_iff_count.mpr
  intro a
  by_cases h₁ : a=m
  · subst a; omega
  by_cases h₂ : a=m+1
  · subst a; omega
  have rx : a ∉ xs := fun h => (hx a h).elim h₁ h₂
  have ry : a ∉ ys := fun h => (hy a h).elim h₁ h₂
  rw [List.count_eq_zero_of_not_mem rx,List.count_eq_zero_of_not_mem ry]

/-- A balanced realization of a winning profile, expressed by its leaf counts. -/
def SupportCounts (q t : Nat) (cs : List Nat) : Prop :=
  cs.length=q ∧ cs.sum=t ∧ ∀ c ∈ cs, c+1=(q+t)/q ∨ c+1=(q+t)/q+1

private theorem nat_cast_sum (xs : List Nat) : ((xs.sum:Nat):Int)=(xs.map (fun x : Nat => (x:Int))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.sum_cons, List.map_cons, Int.natCast_add, ih]

private theorem sum_add_one (xs : List Nat) : (xs.map (·+1)).sum = xs.sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega

private theorem plant_map_eq {α β : Type} (f : β → Tree) (g : α → β) (xs : List α) :
    plant f (xs.map g) = plant (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, plant, ih]

theorem side_eq_chainSupports_aux (h : Nat) (e : End (h+2)) (q t : Nat) (n : Int) (cs : List Nat)
    (pr : profile (sideLayers (h+2) e) = List.replicate (h+1) q ++ [t])
    (equal : edgeCutSum n (toTree (h+2) e) = profileUpperInt n (profile (sideLayers (h+2) e)))
    (shape : SupportCounts q t cs) :
    Nonempty (RootIso (toTree (h+2) e) (plant (stemStar h) cs)) := by
  let es := children (h+1) e
  have hpr : profile (forestLayers (h+1) es) = _ := pr
  obtain ⟨xs,he⟩ := forest_of_arms h es q t hpr
  have hmass := forest_mass_matches (h+1) es
  have hn := massMatches_drop h _ hmass
  obtain ⟨last, row⟩ := support_orders h xs
  rw [he,row] at hn
  let L := xs.map (fun a : Nat => (a:Int)+2)
  have hm : L.sum = ((profile [L,last]).sum:Nat) := hn.1
  have hdr : profile [L,last]=[q,t] := by
    have hd := congrArg (fun p : List Nat => p.drop h) hpr
    change (profile (forestLayers (h+1) es)).drop h = _ at hd
    rw [he, profile, ←List.map_drop, row, ←profile] at hd
    change _ = (List.replicate (h+1) q ++ [t]).drop h at hd
    rw [List.drop_append_of_le_length (by simp),List.drop_replicate] at hd
    have hr : h+1-h=1 := by omega
    simpa [hr,L] using hd
  have hlen : L.length=q := by have := congrArg List.head? hdr; simpa [profile] using this
  have hsum : L.sum = ((q+t:Nat):Int) := by rw [hdr] at hm; simpa using hm
  have eq_layers : ((forestLayers (h+1) es).map (levelScore n)).sum =
      ((forestLayers (h+1) es).map (layerLimit n)).sum := by
    change edgeCutSum n (toTree (h+2) e)=profileUpperInt n (profile (forestLayers (h+1) es)) at equal
    rw [profile_limit_agrees n _ hmass]
    rw [side_layer_cut_score] at equal
    exact equal
  have hmem : L ∈ forestLayers (h+1) es := by
    apply List.mem_of_mem_drop (i:=h)
    rw [he,row]
    exact List.mem_cons_self
  have hL := level_eq_of_sum_eq n _ eq_layers L hmem
  have rounded := (level_cut_bound n L).2.mp hL
  rw [hlen, hsum, ←Int.natCast_ediv] at rounded
  let us := xs.map (·+2)
  let vs := cs.map (·+1)
  have hul : us.length=q := by simpa [L,us] using hlen
  have hus : us.sum=q+t := by
    have hcast := nat_cast_sum us
    simp only [us,List.map_map,Function.comp_def,Int.natCast_add] at hcast
    change (us.sum : Int) = L.sum at hcast
    omega
  have hup : ∀ u ∈ us, u=(q+t)/q ∨ u=(q+t)/q+1 := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    have hr := rounded ((a:Int)+2) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    omega
  obtain ⟨vl,vsu,vp⟩ := shape
  have hvl : vs.length=q := by simpa [vs] using vl
  have hvs : vs.sum=q+t := by dsimp [vs]; rw [sum_add_one,vl,vsu]; omega
  have hvp : ∀ v ∈ vs, v=(q+t)/q ∨ v=(q+t)/q+1 := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    exact vp c hc
  obtain ⟨perm⟩ := plant_permutation (fun a : Nat => stemStar h (a-1))
    (balanced_perm _ us vs (hul.trans hvl.symm) (hus.trans hvs.symm) hup hvp)
  have left : plant (fun a : Nat => stemStar h (a-1)) us = toTree (h+2) e := by
    change _ = plant (toTree (h+1)) es
    dsimp [us]
    rw [he,plant_map_eq,plant_map_eq]
    congr 1
    funext a
    rw [arm_is_stemStar]
    congr 1
  have right : plant (fun a : Nat => stemStar h (a-1)) vs = plant (stemStar h) cs := by
    dsimp [vs]
    rw [plant_map_eq]
    simp
  rw [left,right] at perm
  exact ⟨perm⟩

end Wiener.CompactV6.Levels
