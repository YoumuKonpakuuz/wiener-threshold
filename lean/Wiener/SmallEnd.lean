import Wiener.SmallFork
import Wiener.ForkMoment

namespace Wiener.SmallFork
open Wiener.Ends Wiener.Trees

/-- Exact end classification from global maximality at seven further values
of `k`. The finite checks here are bounded inequalities on branch counts,
not enumeration of unverified graph data. `T` is an actual two-end tree. -/
theorem classify_from {h g : Nat} (e f : End (h+1)) (k : Nat) (hk : 8≤k ∧ k≤23)
    (maximal : (doubleEnd (h+1) g e f).Maximises)
    (hn : fromOrder k ≤ (doubleEnd (h+1) g e f).order)
    (hkdef : (doubleEnd (h+1) g e f).order - (doubleEnd (h+1) g e f).diameter = k) :
    Classified h (doubleEnd (h+1) g e f).order (k/2 : Nat) e := by
  let T := doubleEnd (h+1) g e f
  let A := size (h+1) e - (h+2)
  let B := size (h+1) f - (h+2)
  have le := path_fits (h+1) e; have lf := path_fits (h+1) f
  have sizes : (doubleEnd (h+1) g e f).order = (size (h+1) e : Int)+(g:Int)+(size (h+1) f : Int) := by
    simp only [doubleEnd,Tree.order_join,extendOrder,order_toTree]; omega
  have hd := doubleEnd_diameter (h+1) g e f
  have alloc : A+B+1=k := by dsimp [A,B]; omega
  rcases arm_or_fork h e with simpEnd | ⟨u,a,b,fork⟩
  · exact Or.inl simpEnd
  · right
    have fit : a+b+u+2 ≤ A := by have c := fork.budget; dsimp [A]; omega
    have ⟨amin,atTie,movement⟩ := inequalities_from k A a b u hk (by omega) fit _ hn (doubleEnd_merge_bound maximal fork)
    have limit : A≤k/2 := by
      apply Classical.byContradiction
      intro excess
      have opposite : B<k/2 := by omega
      rcases arm_or_fork h f with ⟨l,eq⟩ | ⟨v,x,y,fork'⟩
      · subst f
        obtain ⟨is,pr⟩ := fork.projection
        have ub := pr.sharp_moment
        have move := doubleEnd_move_bound maximal pr
        have fitMom := movement (by omega)
        have same : A=is.length := by have q := pr.properties.1; dsimp [A]; omega
        have lb : l=B := by simp [B,arm_size]
        have eqD : (doubleEnd (h+1) g e (arm h l)).order-(k:Int) = (doubleEnd (h+1) g e (arm h l)).diameter := by omega
        have eqR : 2*(A:Int)-(k:Int) = (A:Int)-(l:Int)-1 := by omega
        rw [eqD,eqR] at fitMom
        dsimp only at move
        rw [← same] at move ub
        omega
      · have cost := fork'.budget
        have qfit : x+y+v+2≤B := by dsimp [B]; omega
        have impossible := (inequalities_from k B x y v hk (by omega) qfit _ hn (doubleEnd_merge_bound_right maximal fork')).1
        omega
    obtain ⟨uz,bal,first,second,nt⟩ := atTie (by omega)
    subst u
    refine ⟨nt,by dsimp [A] at *; omega,a,b,fork.exhaustion (by dsimp [A] at *; omega),by omega,first,second⟩

theorem classify_both_from {h g : Nat} (e f : End (h+1)) (k : Nat) (hk : 8≤k ∧ k≤23)
    (maximal : (doubleEnd (h+1) g e f).Maximises)
    (hn : fromOrder k ≤ (doubleEnd (h+1) g e f).order)
    (hkdef : (doubleEnd (h+1) g e f).order - (doubleEnd (h+1) g e f).diameter = k) :
    Classified h (doubleEnd (h+1) g e f).order (k/2 : Nat) e ∧
    Classified h (doubleEnd (h+1) g e f).order (k/2 : Nat) f := by
  refine ⟨classify_from e f k hk maximal hn hkdef,?_⟩
  have swap : (doubleEnd (h+1) g f e).order = (doubleEnd (h+1) g e f).order := by
    simp only [doubleEnd,Tree.order_join,extendOrder]; omega
  have sd : (doubleEnd (h+1) g f e).diameter = (doubleEnd (h+1) g e f).diameter := by
    rw [doubleEnd_diameter,doubleEnd_diameter]
  rw [← swap]
  exact classify_from f e k hk (doubleEnd_flip maximal) (by omega) (by omega)

theorem classify_both {h g : Nat} (e f : End (h+1)) (k : Nat) (hk : allowed k)
    (maximal : (doubleEnd (h+1) g e f).Maximises)
    (hn : Wiener.Fork.boundary (k/2 : Nat) ≤ (doubleEnd (h+1) g e f).order)
    (hkdef : (doubleEnd (h+1) g e f).order - (doubleEnd (h+1) g e f).diameter = k) :
    Classified h (doubleEnd (h+1) g e f).order (k/2 : Nat) e ∧
    Classified h (doubleEnd (h+1) g e f).order (k/2 : Nat) f := by
  apply classify_both_from e f k (by unfold allowed at hk; omega) maximal _ hkdef
  rwa [allowed_from k hk]

theorem classify {h g : Nat} (e f : End (h+1)) (k : Nat) (hk : allowed k)
    (maximal : (doubleEnd (h+1) g e f).Maximises)
    (hn : Wiener.Fork.boundary (k/2 : Nat) ≤ (doubleEnd (h+1) g e f).order)
    (hkdef : (doubleEnd (h+1) g e f).order - (doubleEnd (h+1) g e f).diameter = k) :
    Classified h (doubleEnd (h+1) g e f).order (k/2 : Nat) e :=
  (classify_both e f k hk maximal hn hkdef).1

end Wiener.SmallFork
