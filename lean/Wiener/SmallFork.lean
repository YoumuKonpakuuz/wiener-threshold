import Wiener.EndMove

namespace Wiener.SmallFork
open Wiener.Ends

def allowed (k : Nat) : Prop := k=16 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23

def margin : Nat → Nat
  | 8 => 6 | 9 => 9 | 10 => 6 | 11 => 9 | 12 => 4 | 13 => 7
  | 14 => 2 | 15 => 5 | 17 => 1 | _ => 0

def fromOrder (k : Nat) : Int := Wiener.Fork.boundary (k/2 : Nat) + (margin k : Int)

theorem allowed_from (k : Nat) (hk : allowed k) : fromOrder k = Wiener.Fork.boundary (k/2 : Nat) := by
  rcases hk with h|h|h|h|h|h|h <;> subst k <;> decide

private def mergeAt (u a b : Nat) (n : Int) : Bool :=
  let x := (a:Int)+1; let y := (b:Int)+1; let p := (u:Int)+2
  decide (3*n*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1))

private def cell (k A a b u : Nat) : Bool :=
  let m := k/2
  let n := fromOrder k
  let rem := (A:Int)-((a:Int)+(b:Int)+(u:Int)+2)
  let moment := ((u:Int)+(b:Int)+2)*((u:Int)+1)+rem*(rem-1)
  !mergeAt u a b n || (decide (m ≤ A) &&
    (decide (A ≠ m) || (decide (u = 0 ∧ a+b+2=m ∧ a≤b+1 ∧ b≤a+1) && !mergeAt u a b (Wiener.Fork.boundary m+1))) &&
    (decide (A ≤ m) || decide (2*moment < (2*(A:Int)-(k:Int))*(n-(k:Int)-2))))

private def audit (k : Nat) := (List.range k).all fun A =>
  (List.range (A-1)).all fun a => (List.range (A-a-1)).all fun b =>
    (List.range (A-a-b-1)).all fun u => cell k A a b u

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked : ([8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23].all audit) = true := by
  decide

private theorem checked_cell (k A a b u : Nat) (hk : 8≤k ∧ k≤23) (hA : A<k)
    (fit : a+b+u+2 ≤ A) : cell k A a b u = true := by
  have ok : audit k = true := List.all_eq_true.mp checked k (by simp; omega)
  have okA := List.all_eq_true.mp ok A (List.mem_range.mpr hA)
  have oka := List.all_eq_true.mp okA a (List.mem_range.mpr (by omega))
  have okb := List.all_eq_true.mp oka b (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp okb u (List.mem_range.mpr (by omega))

theorem inequalities_from (k A a b u : Nat) (hk : 8≤k ∧ k≤23) (hA : A<k)
    (fit : a+b+u+2 ≤ A) (n : Int) (hn : fromOrder k ≤ n)
    (gain : let x := (a:Int)+1; let y := (b:Int)+1; let p := (u:Int)+2
            3*n*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1)) :
    k/2 ≤ A ∧ (A=k/2 → u=0 ∧ a+b+2=k/2 ∧ a≤b+1 ∧ b≤a+1 ∧ n=Wiener.Fork.boundary (k/2 : Nat)) ∧
    (k/2<A → let rem := (A:Int)-((a:Int)+(b:Int)+(u:Int)+2)
      2*(((u:Int)+(b:Int)+2)*((u:Int)+1)+rem*(rem-1)) < (2*(A:Int)-(k:Int))*(n-(k:Int)-2)) := by
  let n0 := fromOrder k
  let target := Wiener.Fork.boundary (k/2 : Nat)
  have ge : target ≤ n := by dsimp [fromOrder] at hn; dsimp [target]; omega
  have prod := Int.mul_nonneg (show 0 ≤ n-n0 by exact Int.sub_nonneg_of_le hn) (show 0 ≤ (u:Int)+2 by omega)
  have audited := checked_cell k A a b u hk hA fit
  simp only [cell,mergeAt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at audited
  dsimp only at gain ⊢
  change _ ≤ n at hn
  have g0 : 3*n0*((u:Int)+2) ≤ 5+12*((a:Int)+1)*((b:Int)+1)+12*(((a:Int)+1)+((b:Int)+1))*(((u:Int)+2)-1)+
      10*(((u:Int)+2)-1)^2+3*(((u:Int)+2)-1) := by grind
  change _ ∨ _ at audited
  rcases audited with fail | ⟨⟨lo,localCase⟩,move⟩
  · exact False.elim (fail g0)
  · refine ⟨lo,?_,?_⟩
    · intro eq
      rcases localCase with bad | ⟨⟨hu,hs,hab,hba⟩,strict⟩
      · exact False.elim (bad eq)
      · refine ⟨hu,hs,hab,hba,?_⟩
        apply Classical.byContradiction
        intro different
        have delta := Int.mul_nonneg (show 0 ≤ n-(target+1) by change ¬ n=target at different; omega)
          (show 0 ≤ (u:Int)+2 by omega)
        apply strict
        change 3*(target+1)*_ ≤ _
        grind
    · intro larger
      rcases move with le | improving
      · omega
      · have coeff : 0 ≤ 2*(A:Int)-(k:Int) := by omega
        have extra := Int.mul_nonneg coeff (show 0 ≤ n-n0 by exact Int.sub_nonneg_of_le hn)
        change _ < _*(n0-(k:Int)-2) at improving
        grind

end Wiener.SmallFork
