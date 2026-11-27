import Wiener.SmallTies

namespace Wiener.Ties
open Wiener.Trees Wiener.Trees.Tree

theorem gap_formula (k : Nat) (hk : 8≤k) :
    ((atBoundaryGap k:Int)+(k:Int)+5)=Wiener.Fork.boundary ((k/2:Nat):Int) := by
  let m : Int := ((k/2:Nat):Int)
  let n := Wiener.Fork.boundary m
  have hm : 4≤m := by dsimp [m]; omega
  have rk : (k:Int)≤2*m+1 := by dsimp [m]; omega
  have bound := (Wiener.Fork.boundary_bounds m).1
  have sq := Int.mul_nonneg (show 0≤m-4 by omega) (show 0≤m+4 by omega)
  have len : (k:Int)+5≤n := by dsimp [n]; grind
  have c : (claimedThreshold k:Int)=n+1 := threshold_cast k
  change (atBoundaryGap k:Int)+(k:Int)+5=n
  unfold atBoundaryGap
  omega

def representatives (k : Nat) : List Tree :=
  let G := atBoundaryGap k
  let l := (k-1)/2
  let m := k/2
  let b := form G l m false false
  let s := form G l m false true
  if k%2=1 then [b,s,form G l m true true] else [b,s]

theorem represent_iff (k : Nat) (hk : 1≤k) (T : Tree) :
    Family (atBoundaryGap k) ((k-1)/2) (k/2) T ↔
      ∃ u∈representatives k, Nonempty (Iso T u) := by
  by_cases h : k%2=1
  · have eq := (class_parity k hk).mpr h
    simp only [Family,eq,representatives,h,↓reduceIte,true_and,List.mem_cons,List.not_mem_nil,
      or_false]
    constructor
    · rintro (a|b|c)
      · exact ⟨_,Or.inl rfl,a⟩
      · exact ⟨_,Or.inr (Or.inl rfl),b⟩
      · exact ⟨_,Or.inr (Or.inr rfl),c⟩
    · rintro ⟨u,(rfl|rfl|rfl),v⟩
      · exact Or.inl v
      · exact Or.inr (Or.inl v)
      · exact Or.inr (Or.inr v)
  · have neq : ¬(k-1)/2=k/2 := fun e=>h ((class_parity k hk).mp e)
    simp only [Family,neq,representatives,h,↓reduceIte,false_and,or_false,List.mem_cons,List.not_mem_nil]
    constructor
    · rintro (a|b)
      · exact ⟨_,Or.inl rfl,a⟩
      · exact ⟨_,Or.inr rfl,b⟩
    · rintro ⟨u,(rfl|rfl),v⟩
      · exact Or.inl v
      · exact Or.inr v

/-- Two or three distinct representatives. Pairwise nonisomorphism is
verified by the count of diametral vertex pairs, including when m is odd. -/
theorem representative_count (k : Nat) (hk : 4≤k) :
    (representatives k).length=(if k%2=1 then 3 else 2) ∧
    (representatives k).Pairwise (fun x y=>¬Nonempty (Iso x y)) := by
  let G := atBoundaryGap k
  have ⟨one,two⟩ := boundary_forms_distinct G ((k-1)/2) (k/2) (by omega)
  by_cases h : k%2=1
  · have eq := (class_parity k (by omega)).mpr h
    simp only [representatives,h,↓reduceIte,List.length_cons,List.length_nil,List.pairwise_cons,
      List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨trivial,fun _ mem=>by rcases mem with rfl|rfl; exact one; exact (two eq).2,
      fun _ mem=>by subst_vars; exact (two eq).1,fun _ mem=>False.elim mem,.nil⟩
  · simp only [representatives,h,↓reduceIte,List.length_cons,List.length_nil,List.pairwise_cons,
      List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨trivial, fun _ mem=>by subst_vars; exact one, fun _ mem=>False.elim mem,.nil⟩

/-- The size, diameter, extremality and exhaustiveness statements for a
finite explicit list, together with its exact number of isomorphism classes. -/
structure CompleteBoundary (k : Nat) : Prop where
  count : (representatives k).length=(if k%2=1 then 3 else 2)
  distinct : (representatives k).Pairwise (fun x y=>¬Nonempty (Iso x y))
  winners : ∀ u∈representatives k, u.order=(claimedThreshold k:Int)-1 ∧
    u.diameter=u.order-k ∧ u.Maximises
  exhaustive : ∀ T : Tree, T.order=(claimedThreshold k:Int)-1 → T.diameter=T.order-k →
    (T.Maximises ↔ ∃ u∈representatives k, Nonempty (Iso T u))

theorem complete_of_classes (k : Nat) (hk : 8≤k)
    (classes : ∀ T : Tree, T.order=(claimedThreshold k:Int)-1 → T.diameter=T.order-k →
      (T.Maximises ↔ Family (atBoundaryGap k) ((k-1)/2) (k/2) T)) : CompleteBoundary k := by
  have cc := representative_count k (by omega)
  refine ⟨cc.1,cc.2,?_,fun t o d => (classes t o d).trans (represent_iff k (by omega) t)⟩
  intro u hu
  let G := atBoundaryGap k
  let l := (k-1)/2
  let m := k/2
  have g := gap_formula k hk
  have c := threshold_cast k
  have facts (s t : Bool) : (form G l m s t).order=(claimedThreshold k:Int)-1 ∧
      (form G l m s t).diameter=(form G l m s t).order-k := by
    rw [form_order,form_diameter _ _ _ _ _ (by dsimp [l]; omega) (by dsimp [m]; omega)]
    dsimp [G,l,m]; omega
  have all : u.order=(claimedThreshold k:Int)-1 ∧ u.diameter=u.order-k := by
    by_cases h : k%2=1
    · simp only [representatives,h,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl <;> exact facts _ _
    · simp only [representatives,h,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl <;> exact facts _ _
  exact ⟨all.1,all.2,(classes u all.1 all.2).mpr ((represent_iff k (by omega) u).mpr ⟨u,hu,⟨Iso.refl _⟩⟩)⟩

end Wiener.Ties
