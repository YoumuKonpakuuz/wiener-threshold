import Wiener.Isometry
import Wiener.Brooms

namespace Wiener.Trees.Tree

theorem star_top (z : Nat) : (star z).atDepth 1 = (z:Int) := by
  induction z with
  | zero => decide
  | succ z ih =>
    change (star z).atDepth 1 + 1 = _
    rw [ih]; omega

private theorem top_left_of_taller (t r : Tree) (h : r.height+1 < t.height) :
    (t.join r).atDepth t.height = t.atDepth t.height := by
  have no (y : r.Vertex) : ¬ 1+r.depth y=t.height := by have := height_bound r y; omega
  simp [atDepth,total,depth,no,total_const]

private theorem one_cluster (t : Tree) (s : Nat) (hs : 0<s) (d : Int)
    (ht : d=t.height+2) (hd : t.diameter<d) (hlarge : 2<d) :
    (t.join (star s)).pairCount d = 2*t.atDepth t.height*(s:Int) := by
  obtain ⟨a,rfl⟩ : ∃ a, s=a+1 := ⟨s-1,by omega⟩
  have eq := pairCount_cross t (star (a+1)) d (by rw [height_star_succ]; omega)
  have ds := star_diameter_le (a+1)
  rw [pairCount_above t d hd,pairCount_above (star (a+1)) d (by omega),height_star_succ,star_top] at eq
  simpa using eq

theorem split_loses_diametral_pairs (t : Tree) (p q : Nat)
    (hp : 0<p) (hq : 0<q) (ht : 2<t.height) (hd : t.diameter<t.height+2) :
    (unsplit t p q).pairCount (t.height+2) -
      (split t p q).pairCount (t.height+2) = 2*t.atDepth t.height := by
  let d := t.height+2
  have full := one_cluster t (p+q+1) (by omega) d rfl hd (by dsimp [d]; omega)
  have first := one_cluster t p hp d rfl hd (by dsimp [d]; omega)
  obtain ⟨a,rfl⟩ : ∃ a, p=a+1 := ⟨p-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=b+1 := ⟨q-1,by omega⟩
  let u := t.join (star (a+1))
  have uh : u.height=t.height := by simp only [u,height,height_star_succ]; omega
  have up : u.atDepth t.height=t.atDepth t.height :=
    top_left_of_taller _ _ (by rw [height_star_succ]; omega)
  have right := pairCount_cross u (star (b+1)) d (by rw [uh,height_star_succ]; dsimp [d]; omega)
  have ds := star_diameter_le (b+1)
  rw [pairCount_above (star (b+1)) d (by dsimp [d]; omega),height_star_succ,star_top,uh,up] at right
  change (t.join (star (a+1+(b+1)+1))).pairCount d - (u.join (star (b+1))).pairCount d = _
  change u.pairCount d = _ at first
  rw [full,right,first]
  simp only [Int.natCast_add,Int.natCast_succ]
  grind

theorem split_distinct (t : Tree) (p q : Nat) (hp : 0<p) (hq : 0<q)
    (ht : 2<t.height) (hd : t.diameter<t.height+2) :
    ¬ Nonempty (Iso (unsplit t p q) (split t p q)) := by
  rintro ⟨isom⟩
  have h := isom.pairCount_eq (t.height+2)
  have diff := split_loses_diametral_pairs t p q hp hq ht hd
  have pos := top_count_pos t
  omega

def UniquelyMaximises (t : Tree) : Prop :=
  t.Maximises ∧ ∀ u : Tree, u.order=t.order → u.diameter=t.diameter →
    u.twiceW=t.twiceW → Nonempty (Iso t u)

/-- Equal order, equal true diameter and equal score occur in *distinct*
unrooted isomorphism classes at the paper's transition order (d≥5). -/
theorem boundary_witness (k j : Nat) (hk : 4 ≤ k) (hj : 0<j)
    (eq : (j:Int)+4+k = Wiener.Fork.boundary ((k/2:Nat):Int)) :
    (paperSplit k j).order = (paperBroom k j).order ∧
    (paperSplit k j).diameter = (paperBroom k j).diameter ∧
    (paperSplit k j).twiceW = (paperBroom k j).twiceW ∧
    ¬ Nonempty (Iso (paperBroom k j) (paperSplit k j)) := by
  obtain ⟨ob,os,db,ds,w⟩ := split_data k j hk
  refine ⟨os.trans ob.symm,ds.trans db.symm,by omega,?_⟩
  have hb : 0<k-k/2 := by omega
  have dt := stem_diameter_le (j+1) (k-k/2) hb
  have ht := stem_height (j+1) (k-k/2) hb
  exact split_distinct _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem boundary_not_uniquely_maximising (k j : Nat) (hk : 4 ≤ k) (hj : 0<j)
    (eq : (j:Int)+4+k = Wiener.Fork.boundary ((k/2:Nat):Int)) :
    ¬ (paperBroom k j).UniquelyMaximises := by
  obtain ⟨o,d,s,ne⟩ := boundary_witness k j hk hj eq
  intro winner
  exact ne (winner.2 _ o d s)

def claimedThreshold (k : Nat) : Nat := 2+2*((k/2+2)^2/4)

theorem threshold_cast (k : Nat) :
    (claimedThreshold k : Int) = Wiener.Fork.boundary ((k/2:Nat):Int)+1 := by
  simp [claimedThreshold,Wiener.Fork.boundary,Int.natCast_pow]
  omega

/-- Every purported eventual uniqueness threshold, even one tested only
on d≥4, obeys the paper's lower bound. There is no hypothesis about the
existence or classification of extremisers. -/
theorem threshold_lower_bound (k N : Nat) (hk : 8 ≤ k)
    (eventual : ∀ j : Nat, N ≤ k+j+4 → (paperBroom k j).UniquelyMaximises) :
    claimedThreshold k ≤ N := by
  let m : Int := ((k/2:Nat):Int)
  let n₀ := Wiener.Fork.boundary m
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hks : (k:Int) ≤ 2*m+1 := by dsimp [m]; omega
  have square := Int.mul_nonneg (show 0 ≤ m-4 by omega) (show 0 ≤ m+4 by omega)
  have rnd := (Wiener.Fork.boundary_bounds m).1
  have room : (k:Int)+5 ≤ n₀ := by dsimp [n₀]; grind
  let j := n₀.toNat-k-4
  have hj : 0<j := by dsimp [j]; omega
  have coord : (j:Int)+4+k=n₀ := by dsimp [j]; omega
  have blocked := boundary_not_uniquely_maximising k j (by omega) hj coord
  have cast := threshold_cast k
  change (claimedThreshold k : Int) = n₀+1 at cast
  apply Classical.byContradiction; intro h
  exact blocked (eventual j (by omega))

end Wiener.Trees.Tree
