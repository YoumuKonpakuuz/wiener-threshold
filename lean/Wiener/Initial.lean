import Wiener.Tail

namespace Wiener.Paper
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

theorem exact_threshold_one : LeastThreshold 1 4 := by
  refine ⟨⟨by decide,?_⟩,fun _ h => h.1⟩
  intro n hn
  let d := n-1
  obtain ⟨ob,db⟩ := balanced_data 1 d (by decide) (by dsimp [d]; omega)
  apply unique_of_classification
  intro t ho hd maxT
  let g := d-1
  have result (u : Tree) (o : u.order=(1:Int)+d) (di : u.diameter=(d:Int)) (m : u.Maximises) :
      Nonempty (Iso u (doubleEnd 0 g () ())) := by
    obtain ⟨a,b,⟨i⟩⟩ := Wiener.Centre.maximal_canonical u 0 g
      (by dsimp [d,g] at *; omega) (by dsimp [d,g] at *; omega) m
    cases a; cases b; exact ⟨i⟩
  obtain ⟨iso⟩ := result t (ho.trans ob) (hd.trans db) maxT
  have broomPath : Nonempty (Iso (balancedTree 1 d) (doubleEnd 0 g () ())) := by
    change Nonempty (Iso ((star 1).join (stemStar (d-3) 1)) (point.join (extendStem g point)))
    have form : star 1=extend 1 point := rfl
    have e := shiftIso 1 point (extend (d-3) (extend 1 point))
    have len : 1+(d-3)+1=g := by dsimp [g,d]; omega
    simp only [extend_add] at e
    simp only [←extend_star,form,extend_add,extend_same]
    rw [←len]
    simpa [Nat.add_assoc] using ⟨e⟩
  obtain ⟨b⟩ := broomPath
  exact ⟨b.trans iso.symm⟩

private theorem arm_one (e : End 1) : ∃ a, e=arm 0 a := by
  obtain ⟨u,xs⟩ := e
  have claim (ys : List Unit) : ys=List.replicate ys.length () := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases y; simp [List.replicate_succ,←ih]
  cases u
  exact ⟨xs.length,by simp [arm,←claim xs]⟩

theorem exact_threshold_two : LeastThreshold 2 5 := by
  refine ⟨⟨by decide,?_⟩,fun _ h=>h.1⟩
  intro n hn
  let d := n-2
  apply unique_of_simple_ends 2 d (by decide) (by dsimp [d]; omega)
  intro t ho hd opt
  let g := d-3
  obtain ⟨e,f,⟨map⟩⟩ := Wiener.Centre.maximal_canonical t 1 g
    (by dsimp [g,d] at *; omega) (by dsimp [g,d] at *; omega) opt
  obtain ⟨a,rfl⟩ := arm_one e
  obtain ⟨b,rfl⟩ := arm_one f
  exact ⟨_,_,_,⟨map.trans (simpleEndsIso 0 g a b)⟩⟩

/-- Explicit witnesses at n=7,9,11,13,15; a difference in the number
of distance-two ordered pairs certifies non-isomorphism in the ties. -/
def initialWitness : Nat → Tree
  | 3 => (star 1).join ((point.join (star 1)).join (star 1))
  | 4 => (point.join (star 2)).join ((point.join (star 1)).join (star 1))
  | 5 => (point.join (star 1)).join ((point.join (point.join (star 1))).join (point.join (star 2)))
  | 6 => (point.join (point.join (star 2))).join ((point.join (point.join (star 1))).join (point.join (star 2)))
  | 7 => (point.join (point.join (star 1))).join
      ((point.join (point.join (point.join (star 2)))).join (point.join (point.join (star 2))))
  | _ => point

private theorem initial_data (k : Nat) (hk : 3≤k ∧ k≤7) :
    let b := balancedTree k (k+1)
    let c := initialWitness k
    c.order=b.order ∧ c.diameter=b.diameter ∧ b.twiceW≤c.twiceW ∧
      c.pairCount 2 ≠ b.pairCount 2 := by
  have cases : k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases cases with h|h|h|h|h <;> subst k <;> decide

theorem initial_lower (k N : Nat) (hk : 3≤k ∧ k≤7) (ev : Eventual k N) :
    2*k+2≤N := by
  by_cases early : N≤2*k+1
  · have opt := ev.2 (2*k+1) early
    have cd : 2*k+1-k=k+1 := by omega
    rw [cd] at opt
    obtain ⟨o,d,w,diff⟩ := initial_data k hk
    have rev := opt.1 (initialWitness k) o d
    obtain ⟨iso⟩ := opt.2 (initialWitness k) o d (Int.le_antisymm rev w)
    exact False.elim (diff (iso.pairCount_eq 2).symm)
  · omega

end Wiener.Paper
