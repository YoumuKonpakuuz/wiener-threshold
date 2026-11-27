import Wiener.SimpleEnds
import Wiener.Centre
import Wiener.EndMove

namespace Wiener.Paper
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

/-- d is the diameter (at least three throughout the optimisation problem).
The leaf counts include the two endpoints of a diametral path. -/
def balancedTree (k d : Nat) : Tree := doubleBroom (d-3) (k/2+1) (k-k/2)

def Eventual (k N : Nat) : Prop :=
  k+3≤N ∧ ∀ n : Nat, N≤n → (balancedTree k (n-k)).UniquelyMaximises

def LeastThreshold (k N : Nat) : Prop :=
  Eventual k N ∧ ∀ N' : Nat, Eventual k N' → N≤N'

theorem unique_iff {a b : Tree} (e : Iso a b) : a.UniquelyMaximises ↔ b.UniquelyMaximises := by
  have forward {s t : Tree} (iso : Iso s t) (u : s.UniquelyMaximises) : t.UniquelyMaximises := by
    refine ⟨iso.maximises_iff.mp u.1,?_⟩
    intro other ho hd hw
    obtain ⟨map⟩ := u.2 other (ho.trans iso.order_eq.symm) (hd.trans iso.diameter_eq.symm)
      (hw.trans iso.twiceW_eq.symm)
    exact ⟨iso.symm.trans map⟩
  exact ⟨forward e,forward e.symm⟩

theorem eventual_lower (k N : Nat) (hk : 8≤k) (ev : Eventual k N) :
    claimedThreshold k ≤ N := by
  apply threshold_lower_bound k N hk
  intro j hj
  have opt := ev.2 (k+j+4) hj
  have dj : k+j+4-k-3=j+1 := by omega
  simp only [balancedTree,dj] at opt
  exact (unique_iff (toPaperBroom k j)).mpr opt

theorem balanced_data (k d : Nat) (hk : 1≤k) (hd : 3≤d) :
    (balancedTree k d).order=(k:Int)+d ∧ (balancedTree k d).diameter=(d:Int) := by
  have hp : 0<k-k/2 := by omega
  simp only [balancedTree,doubleBroom_order,doubleBroom_diameter (d-3) (k/2+1) (k-k/2) (by omega) hp]
  omega

/-- Converts either simple-end conclusion to the unique balanced unrooted
class. It is enough that the numerical range yields two simple ends. -/
theorem unique_of_simple_ends (k d : Nat) (hk : 1≤k) (hd : 3≤d)
    (simple : ∀ t : Tree, t.order=(k:Int)+d → t.diameter=(d:Int) → t.Maximises →
      ∃ h a b : Nat, Nonempty (Iso t (doubleBroom h (a+1) (b+1)))) :
    (balancedTree k d).UniquelyMaximises := by
  obtain ⟨order,diam⟩ := balanced_data k d hk hd
  apply unique_of_classification
  intro t ht dt opt
  have ot := ht.trans order
  have dd := dt.trans diam
  obtain ⟨h,a,b,⟨e⟩⟩ := simple t ot dd opt
  have size := e.order_eq
  have diam' := e.diameter_eq
  rw [doubleBroom_order] at size
  rw [doubleBroom_diameter _ _ _ (by omega) (by omega)] at diam'
  have hh : d-3=h := by omega
  obtain ⟨iso⟩ := balanced_iso_of_maximum h (a+1) (b+1) (k-k/2) (k/2+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.maximises_iff.mp opt)
  change Nonempty (Iso (doubleBroom (d-3) (k/2+1) (k-k/2)) t)
  rw [hh]
  exact ⟨(broomSwap _ _ _).trans (iso.symm.trans e.symm)⟩

theorem above_large (k d : Nat) (hk : 24≤k)
    (above : Wiener.Fork.boundary ((k/2:Nat):Int)<(k:Int)+d) :
    (balancedTree k d).UniquelyMaximises := by
  let h := k-2
  let r := h+1
  let m : Int := ((k/2:Nat):Int)
  let g := d-2*r-1
  have hm : 12≤m := by dsimp [m]; omega
  have hr : (r:Int)≤2*m := by dsimp [m,r,h]; omega
  have rk : r+1=k := by dsimp [r,h]; omega
  have long := Wiener.Fork.long_diameter m ((k:Int)+d) k r hm (Int.le_of_lt above) (by dsimp [m]; omega) hr
  have gd : (d:Int)=2*(r:Int)+(g:Int)+1 := by dsimp [g]; omega
  apply unique_of_simple_ends k d (by omega) (by omega)
  intro t order diam opt
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.maximal_canonical t r g (by omega) (by omega) opt
  have count := iso.order_eq.symm.trans order
  have height := iso.diameter_eq.symm.trans diam
  change (doubleEnd (h+1) g e f).order=(k:Int)+d at count
  change (doubleEnd (h+1) g e f).diameter=(d:Int) at height
  have budget := count
  simp only [doubleEnd,Tree.order_join,extendOrder,order_toTree] at budget
  have rdef : (r:Int)=(h:Int)+1 := by dsimp [r]
  obtain ⟨a,b,he,hf⟩ := doubleEnd_above e f m r (iso.maximises_iff.mp opt) hm
    (by rw [count]; exact above) hr (by omega) (by omega)
  subst e; subst f
  exact ⟨h+g+h,a,b,⟨iso.trans (simpleEndsIso h g a b)⟩⟩

/-- An unconditional main theorem on actual finite trees: for every k≥24
the stated order is the *least* eventual threshold, including uniqueness
up to arbitrary distance-preserving vertex bijections. -/
theorem exact_threshold_large (k : Nat) (hk : 24≤k) : LeastThreshold k (claimedThreshold k) := by
  have cast := threshold_cast k
  have hm : 12≤((k/2:Nat):Int) := by omega
  have pos := Wiener.Fork.long_diameter ((k/2:Nat):Int) (Wiener.Fork.boundary ((k/2:Nat):Int))
    k (k-1:Int) hm (Int.le_refl _) (by omega) (by omega)
  refine ⟨⟨by omega,?_⟩,fun N ev=>eventual_lower k N (by omega) ev⟩
  intro n hn
  apply above_large k _ hk
  omega

end Wiener.Paper
