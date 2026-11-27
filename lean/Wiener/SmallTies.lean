import Wiener.Ties
import Wiener.EndBounds

namespace Wiener.SmallTies
open Wiener.Trees Wiener.Trees.Tree Wiener.Reroot Wiener.Ends Wiener.Centre
open Wiener.EndBounds Wiener.EndCheck Wiener.Ties

private theorem fork_size {a b H : Nat} {e : End H} (f : ExactFork 0 a b H e) :
    size H e=H+1+(a+b+2) := by
  induction f with
  | here => simp only [size,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,arm_size]; omega
  | up f ih => simp only [size,List.map_nil,List.sum_nil]; omega

private theorem tag_class {h : Nat} (e : End (h+2)) (m : Nat)
    (ok : tag (h+2) e=.arm ∨ (tag (h+2) e=.split ∧ size (h+2) e-(h+3)=m)) :
    Classified (h+1) (Wiener.Fork.boundary m) m e := by
  rcases ok with yes | ⟨yes,mm⟩
  · exact Or.inl ⟨_,tag_arm (h+1) e yes⟩
  · obtain ⟨a,b,ex,ab,ba⟩ := tag_split _ e yes
    have cnt := fork_size ex
    refine Or.inr ⟨rfl,?_,a,b,ex,by omega,ab,ba⟩
    change (size (h+2) e : Int)-(((h+1:Nat):Int)+2)=m
    omega

theorem family_of_allowed (h j r : Nat) (e : End (h+2)) (f : End (j+2))
    (checked : allow true r (size (h+2) e-(h+3)) (size (j+2) f-(j+3))
      (tag (h+2) e) (tag (j+2) f) = true) :
    Family (h+j) (r/2) (r-r/2) ((toTree (h+2) e).join (toTree (j+2) f)) := by
  simp [allow] at checked
  obtain ⟨⟨pair,tl⟩,tr⟩ := checked
  obtain ⟨l,s,sl,ls,⟨el⟩⟩ := identified h (r-r/2) e (tag_class e _ tl)
  obtain ⟨v,t,sv,vt,⟨fr⟩⟩ := identified j (r-r/2) f (tag_class f _ tr)
  have iso := (el.join fr).toIso.trans (collect_stems (tip l s) (tip v t) h j)
  change Iso _ (form (h+j) l v s t) at iso
  rcases pair with ⟨pl,pr⟩ | ⟨pr,pl⟩
  · have la : l=r/2 := by omega
    have va : v=r-r/2 := by omega
    rw [la,va] at iso
    exact family_transport iso (flag_family _ _ _ _ _ (by intro z; have := ls z; omega))
  · have la : l=r-r/2 := by omega
    have va : v=r/2 := by omega
    have swap := iso.trans (formSwap (h+j) l v s t)
    rw [la,va] at swap
    exact family_transport swap (flag_family _ _ _ _ _ (by intro z; have := vt z; omega))

/-- A fully verified finite boundary row implies the same global
if-and-only-if classification as the infinite-range argument. -/
theorem boundary_from_tagged (h j r : Nat) (k : Nat) (kr : k=r+1)
    (hj : h≤j+1) (jh : j≤h+1)
    (trans : ((h+j:Nat):Int)+k+5=Wiener.Fork.boundary ((k/2:Nat):Int))
    (cert : Certified (h+1) (j+1) r true)
    (T : Tree) (ord : T.order=((h+j:Nat):Int)+k+5) (diam : T.diameter=((h+j:Nat):Int)+5) :
    T.Maximises ↔ Family (h+j) ((k-1)/2) (k/2) T := by
  apply iff_of_boundary_necessity k (h+j) T (by omega) _ trans ord diam
  intro t ot dt opt
  obtain ⟨e,f,⟨iso⟩⟩ := central_ends t (h+2) (j+2) (by omega) (by omega) (by omega) opt
  have sz := iso.order_eq
  rw [order_join,order_toTree,order_toTree] at sz
  have sizes : size (h+2) e+size (j+2) f=(h+1)+(j+1)+r+4 := by omega
  let ref := (toTree (h+2) (arm (h+1) (r/2))).join (toTree (j+2) (arm (j+1) (r-r/2)))
  let ri := joinArms (h+1) (j+1) (r/2) (r-r/2)
  have co := ri.order_eq
  rw [doubleBroom_order] at co
  have cd := ri.diameter_eq
  rw [doubleBroom_diameter _ _ _ (by omega) (by omega)] at cd
  change ref.order=_ at co
  change ref.diameter=_ at cd
  have sc := opt ref (by omega) (by omega)
  rw [iso.twiceW_eq] at sc
  have test : armScore (h+1) (j+1) r ≤ pairScore (h+2) (j+2) e f := by
    simpa only [armScore,pairScore_eq] using sc
  have hit := cert e f sizes test
  have family := family_transport iso (family_of_allowed h j r e f hit)
  have kl : (k-1)/2=r/2 := by omega
  have km : k/2=r-r/2 := by omega
  rw [kl,km]
  exact family

end Wiener.SmallTies
