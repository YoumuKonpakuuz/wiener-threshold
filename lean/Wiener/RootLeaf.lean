import Wiener.Peripheral

namespace Wiener.Trees.Tree

def rootDegree : Tree → Nat
  | .point => 0
  | .join l _ => l.rootDegree+1

/-- Insert `j` new vertices, a chain ending at the former root. -/
def grow : Nat → Tree → Tree
  | 0, t => t
  | j+1, t => point.join (grow j t)

theorem order_grow (j : Nat) (t : Tree) : (grow j t).order = t.order+(j:Int) := by
  induction j with
  | zero => simp [grow]
  | succ j ih => simp only [grow,order_join,order_point,ih,Int.natCast_succ]; omega

theorem height_grow (j : Nat) (t : Tree) : (grow j t).height = t.height+(j:Int) := by
  have h := height_nonneg t
  induction j with
  | zero => simp [grow]
  | succ j ih => simp only [grow,height,ih,Int.natCast_succ]; omega

theorem rootVertex_height_le_diameter (t : Tree) : t.height ≤ t.diameter := by
  induction t with
  | point => decide
  | join l r hl hr => have := height_nonneg l; simp only [height,diameter]; omega

theorem diameter_grow (j : Nat) (t : Tree) :
    (grow j t).diameter = max t.diameter (t.height+(j:Int)) := by
  have h := height_nonneg t
  induction j with
  | zero => have := rootVertex_height_le_diameter t; simp only [grow,Int.natCast_zero]; omega
  | succ j ih => simp only [grow,diameter,height,height_grow,ih,Int.natCast_succ]; omega

theorem transmission_grow (j : Nat) (t : Tree) : 2*(grow j t).transmission =
    2*t.transmission+2*(j:Int)*t.order+(j:Int)*((j:Int)-1) := by
  induction j with
  | zero => simp [grow]
  | succ j ih =>
    simp only [grow,twice_transmission_join,transmission_point,ih,order_grow,Int.natCast_succ]
    grind

theorem twiceW_grow (j : Nat) (t : Tree) : 3*(grow j t).twiceW =
    3*t.twiceW+6*(j:Int)*t.transmission+
      3*(j:Int)*((j:Int)+1)*t.order+((j:Int)^3-(j:Int)) := by
  induction j with
  | zero => simp [grow]
  | succ j ih =>
    simp only [grow,three_twiceW_join,twiceW_point,transmission_point,order_point,
      ih, transmission_grow,order_grow,Int.natCast_succ]
    grind

theorem grow_comp (j : Nat) (t : Tree) :
    grow j (point.join t) = grow (j+1) t := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (join point) ih

/-- Equal unrooted numerical invariants suffice to transfer global
maximality between two presentations. -/
theorem transfer_maximises {a b : Tree} (h1 : a.order = b.order)
    (h2 : a.diameter = b.diameter) (h3 : a.twiceW = b.twiceW) (h : a.Maximises) :
    b.Maximises := by
  intro u hu hv
  rw [←h1] at hu
  rw [←h2] at hv
  rw [←h3]
  exact h u hu hv

private theorem forkRoot {Q Y A : Tree} (j : Nat)
    (qo : Q.order=(Y.join A).order) (qh : Q.height=(Y.join A).height)
    (qd : Q.diameter=(Y.join A).diameter) (qw : Q.twiceW=(Y.join A).twiceW)
    (qt : Q.transmission=(Y.join A).transmission) (small : A.order<Y.order)
    (opt : (grow (j+1) Q).Maximises) :
    (grow (j+1) Q).diameter = (grow (j+1) Q).height := by
  let S := grow j point
  let U := Wiener.Peripheral.original Y A S
  have hs : S.height = (j:Int) := by simp [S,height_grow,height]
  have hd : S.diameter = (j:Int) := by simp only [S,diameter_grow,diameter,height]; omega
  have h₁ : (grow (j+1) Q).order = U.order := by
    simp only [U,S,Wiener.Peripheral.original,order_join,order_grow,order_point,Int.natCast_succ] at *
    omega
  have h₂ : (grow (j+1) Q).diameter = U.diameter := by
    have hh := height_nonneg (Y.join A)
    change (grow (j+1) Q).diameter =
      max (max (Y.join A).diameter S.diameter) ((Y.join A).height+1+S.height)
    rw [diameter_grow,hd,hs,qd,qh,Int.natCast_succ]
    omega
  have h₃ : (grow (j+1) Q).twiceW = U.twiceW := by
    have a := twiceW_grow (j+1) Q
    have b : 3*U.twiceW = _ := three_twiceW_join (Y.join A) S
    simp only [S,twiceW_grow,twiceW_point,transmission_grow,transmission_point,
      order_grow,order_point] at b
    rw [qw,qt,qo,Int.natCast_succ] at a
    grind
  have ma := transfer_maximises h₁ h₂ h₃ opt
  have per := Wiener.Peripheral.a_diameter_crosses Y A S small ma
  change U.diameter = _ at per
  rw [h₂,per,hs,height_grow,qh,Int.natCast_succ]
  omega

/-- Every global maximiser rooted at the free end of a nonempty pendant
path has its root on a diametral path. Peeling one-child roots terminates
at a path end or reaches the first fork. -/
theorem pendant_root_is_peripheral (Q : Tree) (j : Nat)
    (opt : (grow (j+1) Q).Maximises) :
    (grow (j+1) Q).diameter = (grow (j+1) Q).height := by
  induction Q generalizing j with
  | point => simp only [diameter_grow,height_grow,diameter,height,Int.natCast_succ]; omega
  | join l r _ ihr =>
    cases l with
    | point => rw [grow_comp] at opt ⊢; exact ihr (j+1) opt
    | join z b =>
      by_cases hs : r.order ≤ b.order
      · have hz := order_pos z
        exact forkRoot (Q := (z.join b).join r) (Y := z.join b) (A := r) j
          rfl rfl rfl rfl rfl (by rw [order_join]; omega) opt
      · have hz := order_pos z
        apply forkRoot (Q := (z.join b).join r) (Y := z.join r) (A := b) j
        · simp only [order_join]; omega
        · simp only [height]; omega
        · simp only [diameter,height]; omega
        · simp only [twiceW_join,transmission_join,order_join]; grind
        · simp only [transmission_join]; omega
        · rw [order_join]; omega
        · exact opt

theorem root_leaf_is_peripheral (t : Tree) (hl : t.rootDegree=1) (hm : t.Maximises) :
    t.diameter = t.height := by
  cases t with
  | point => simp [rootDegree] at hl
  | join l r =>
    cases l with
    | point => exact pendant_root_is_peripheral r 0 hm
    | join a b => simp [rootDegree] at hl

end Wiener.Trees.Tree
