import Wiener.ExtremalFork

namespace Wiener.Trees.Tree

/-- The support vertices are separated by h+1 edges; a and b include the
two leaves serving as endpoints of a diametral path. -/
def doubleBroom (h a b : Nat) : Tree := (star a).join (stemStar h b)

theorem product_gap (h a b i j : Nat) (sum : a+b=i+j) :
    (doubleBroom h i j).twiceW - (doubleBroom h a b).twiceW =
      2*((h:Int)+1)*((i:Int)*(j:Int)-(a:Int)*(b:Int)) := by
  have eq : (b:Int) = (i:Int)+j-a := by omega
  have three : 3*(doubleBroom h i j).twiceW - 3*(doubleBroom h a b).twiceW =
      3*(2*((h:Int)+1)*((i:Int)*(j:Int)-(a:Int)*(b:Int))) := by
    simp only [doubleBroom, three_twiceW_join, star_twiceW, star_order,
      star_transmission, stem_order, stem_transmission, stem_twiceW, eq]
    grind
  omega

/-- Among double brooms of a fixed order and spine length, sorting the two
end sizes leaves one optimal pair, with a gap of at most one. -/
theorem balanced_among_brooms (h a b i j : Nat)
    (hab : a ≤ b) (hij : i ≤ j) (hbal : j ≤ i+1) (sum : a+b=i+j) :
    (doubleBroom h a b).twiceW ≤ (doubleBroom h i j).twiceW ∧
      ((doubleBroom h a b).twiceW = (doubleBroom h i j).twiceW ↔ a=i ∧ b=j) := by
  have gap := product_gap h a b i j sum
  have bval : (b:Int) = (i:Int)+j-a := by omega
  have fact : (i:Int)*j-(a:Int)*b = ((i:Int)-a)*((j:Int)-a) := by rw [bval]; grind
  rw [fact] at gap
  by_cases equal : a=i
  · have eb : b=j := by omega
    subst i; subst j
    simp
  · have pos := Int.mul_pos (show 0 < (i:Int)-a by omega) (show 0 < (j:Int)-a by omega)
    have full := Int.mul_pos (show 0 < 2*((h:Int)+1) by omega) pos
    simp only [Int.mul_assoc] at gap full
    constructor
    · omega
    · constructor <;> intro he <;> omega

theorem split_rounding (m : Nat) :
    Wiener.Fork.boundary (m:Int) =
      1 + 2*(((m/2 : Nat) : Int)+1)*((((m+1)/2 : Nat) : Int)+1) := by
  let i := m/2
  have cases : m = i+i ∨ m = i+i+1 := by dsimp [i]; omega
  unfold Wiener.Fork.boundary
  rcases cases with h | h
  · have x : (m:Int) = 2*(i:Int) := by omega
    have y : (m+1)/2 = i := by omega
    have sq : ((m:Int)+2)^2 = 4*(((i:Int)+1)*((i:Int)+1)) := by rw [x]; grind
    rw [sq,y]
    change 1+2*(4*(((i:Int)+1)*((i:Int)+1))/4) = _
    have z : 4*(((i:Int)+1)*((i:Int)+1))/4 = ((i:Int)+1)*((i:Int)+1) := by omega
    rw [z]; change 1+2*(((i:Int)+1)*((i:Int)+1)) = _
    grind
  · have x : (m:Int) = 2*(i:Int)+1 := by omega
    have y : (m+1)/2 = i+1 := by omega
    have sq : ((m:Int)+2)^2 = 4*(((i:Int)+1)*((i:Int)+2))+1 := by rw [x]; grind
    rw [sq,y]
    have z : (4*(((i:Int)+1)*((i:Int)+2))+1)/4 = ((i:Int)+1)*((i:Int)+2) := by omega
    rw [z]; simp only [Int.natCast_succ]
    change 1+2*(((i:Int)+1)*((i:Int)+2)) = 1+2*((i:Int)+1)*(_+1)
    grind

/-- Balanced double broom and its split competitor at d=j+4, n=d+k. -/
def paperBroom (k j : Nat) : Tree :=
  unsplit (stemStar (j+1) (k-k/2)) (k/2/2) ((k/2+1)/2)

def paperSplit (k j : Nat) : Tree :=
  split (stemStar (j+1) (k-k/2)) (k/2/2) ((k/2+1)/2)

theorem split_data (k j : Nat) (hk : 4 ≤ k) :
    (paperBroom k j).order = (j:Int)+4+k ∧
    (paperSplit k j).order = (j:Int)+4+k ∧
    (paperBroom k j).diameter = (j:Int)+4 ∧
    (paperSplit k j).diameter = (j:Int)+4 ∧
    (paperBroom k j).twiceW - (paperSplit k j).twiceW =
      2*((j:Int)+4+k-Wiener.Fork.boundary ((k/2:Nat):Int)) := by
  let t := stemStar (j+1) (k-k/2)
  let p := k/2/2
  let q := (k/2+1)/2
  have hp : 0 < p := by dsimp [p]; omega
  have hq : 0 < q := by dsimp [q]; omega
  have hb : 0 < k-k/2 := by omega
  have ht : t.height = (j:Int)+2 := by
    have h := stem_height (j+1) _ hb
    simpa [t,Int.add_assoc] using h
  have dt : t.diameter ≤ (j:Int)+3 := by
    have h := stem_diameter_le (j+1) _ hb
    simpa [t,Int.add_assoc] using h
  have order : (unsplit t p q).order = (j:Int)+4+k := by
    simp only [t,p,q,unsplit,order_join,stem_order,star_order,Int.natCast_add,Int.natCast_succ]
    omega
  have diam : (unsplit t p q).diameter = (j:Int)+4 := by
    have ds := star_diameter_le (p+q+1)
    simp only [unsplit,diameter,height_star_succ,ht]
    omega
  have sc := split_wiener t p q
  have rnd := split_rounding (k/2)
  change Wiener.Fork.boundary _ = 1 + 2*((p:Int)+1)*((q:Int)+1) at rnd
  exact ⟨order, (split_preserves_order t p q).symm.trans order, diam,
    (split_preserves_diameter t p q hp hq (by omega)).symm.trans diam, by
      change (unsplit t p q).twiceW - (split t p q).twiceW = _
      rw [sc,order,rnd]; grind⟩

/-- A global claim: at every admissible order strictly below the last tie
the balanced double broom actually fails to maximise over all trees. -/
theorem before_boundary_not_maximising (k j : Nat) (hk : 4 ≤ k)
    (before : (j:Int)+4+k < Wiener.Fork.boundary ((k/2:Nat):Int)) :
    ¬ (paperBroom k j).Maximises := by
  obtain ⟨ob,os,db,ds,w⟩ := split_data k j hk
  intro maximum
  have := maximum (paperSplit k j) (os.trans ob.symm) (ds.trans db.symm)
  omega

end Wiener.Trees.Tree
