import Wiener.EndBounds

namespace Wiener.EndBounds
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Paper Wiener.EndCheck
open Wiener.FiniteDP (score IsMaximum)

private theorem inTags (x : Tag) : x ∈ tags := by cases x <;> simp [tags]

private theorem joined (N : Int) (l r : Tree) (h : l.order+r.order=N) :
    (l.join r).twiceW = score N l + score N r + 2*l.order*r.order := by
  rw [twiceW_join,←h]
  simp only [score]
  grind

def boundsAll (bound : Bounds) (h j r : Nat) (w : Int) : Bool :=
  (List.range (r+1)).all fun a => tags.all fun f => tags.all fun g =>
    let c := r-a
    match bound (h+1) a f, bound (j+1) c g with
    | some v,some z => decide (v+z+2*((h+2+a:Nat):Int)*((j+2+c:Nat):Int)≤w)
    | _,_ => true

theorem allScores {h j r : Nat} {b : Bounds} {H : Nat} {w : Int}
    (good : Good ((h+j+r+4:Nat):Int) b H r) (hh : h+1≤H) (hj : j+1≤H)
    (cert : boundsAll b h j r w = true)
    (e : End (h+1)) (f : End (j+1)) (sz : size (h+1) e + size (j+1) f = h+j+r+4) :
    pairScore (h+1) (j+1) e f ≤ w := by
  let a := size (h+1) e-(h+2)
  let c := size (j+1) f-(j+2)
  have v1 := path_fits (h+1) e
  have v2 := path_fits (j+1) f
  have s1 : size (h+1) e = h+2+a := by dsimp [a]; omega
  have s2 : size (j+1) f = j+2+c := by dsimp [c]; omega
  have sum : a+c=r := by omega
  have ⟨u,hu,bu⟩ := all_ends good _ e hh (by change a≤r; omega)
  have ⟨v,hv,bv⟩ := all_ends good _ f hj (by change c≤r; omega)
  change b (h+1) a _=some u at hu
  change b (j+1) c _=some v at hv
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert a
      (List.mem_range.mpr (by omega))) (tag (h+1) e) (inTags _)) (tag (j+1) f) (inTags _)
  dsimp only at q
  rw [show r-a=c by omega] at q
  simp only [hu,hv,decide_eq_true_eq] at q
  rw [pairScore_eq,joined ((h+j+r+4:Nat):Int) _ _ (by simp only [order_toTree,←Int.natCast_add,sz])]
  rw [order_toTree,order_toTree,s1,s2]
  omega

theorem numerical_max {h j r : Nat} {b : Bounds} {H : Nat} {w : Int}
    (close : h≤j+1 ∧ j≤h+1) (good : Good ((h+j+r+4:Nat):Int) b H r)
    (hh : h+1≤H) (hj : j+1≤H) (cert : boundsAll b h j r (2*w) = true)
    (x : Tree) (xo : x.order=((h+j+r+4:Nat):Int))
    (xd : x.diameter=((h+j+3:Nat):Int)) (xw : x.twiceW=2*w) :
    IsMaximum (h+j+r+4) ((h+j+3:Nat):Int) w := by
  refine ⟨⟨x,xo,xd,xw⟩,?_⟩
  intro t ot dt
  obtain ⟨u,uo,ud,um⟩ := maximiser_exists x
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends u (h+1) (j+1) (by omega) (by omega) (by omega) um
  have eq := iso.order_eq
  rw [order_join,order_toTree,order_toTree] at eq
  have bd := allScores good hh hj cert e f (by omega)
  rw [pairScore_eq,←iso.twiceW_eq] at bd
  exact Int.le_trans (um t (by omega) (by omega)) bd

end Wiener.EndBounds
