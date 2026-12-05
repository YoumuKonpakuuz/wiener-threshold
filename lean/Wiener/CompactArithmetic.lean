import Wiener.Fork

namespace Wiener.CompactV6

open Wiener.Fork (boundary)

private theorem sq_nonneg (x : Int) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · simpa [Int.pow_succ] using Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hs := Int.mul_nonneg hn hn
    grind

theorem twice_boundary (c : Int) : 2 * boundary c = c^2 + 4*c + 6 - c%2 := by
  have hc : c = 2*(c/2) ∨ c = 2*(c/2)+1 := by omega
  generalize c/2 = q at hc
  rcases hc with hc | hc <;> subst c
  · have hs : (2*q+2)^2 = 4*(q+1)^2 := by grind
    have hdiv : (4*(q+1)^2)/4=(q+1)^2 := by omega
    have hpar : (2*q)%2=0 := by omega
    simp only [boundary, hs, hdiv, hpar, Int.sub_zero]
    grind
  · have hs : (2*q+1+2)^2 = 4*((q+1)*(q+2))+1 := by grind
    have hdiv : (4*((q+1)*(q+2))+1)/4=(q+1)*(q+2) := by omega
    have hpar : (2*q+1)%2=1 := by omega
    simp only [boundary, hs, hdiv, hpar]
    grind

/-- Equation (2), with its positive denominator `3*p` cleared. -/
def budgetNumerator (s p : Int) : Int :=
  3*((s-2)^2-s%2) + p*(12*(s-2)+10*p+7)

theorem budget_expansion (s p : Int) :
    budgetNumerator s p = 3*(s+p-2)^2+6*p*(s+p-2)+p*(p+7)-3*(s%2) := by
  unfold budgetNumerator
  grind

theorem balanced_leaf_product (x y : Int) :
    4*x*y ≤ (x+y)^2-(x+y)%2 ∧
    (4*x*y = (x+y)^2-(x+y)%2 ↔ x ≤ y+1 ∧ y ≤ x+1) := by
  have hs := sq_nonneg (x-y)
  have hident : (x+y)^2 = 4*x*y+(x-y)^2 := by grind
  rw [hident]
  by_cases eq : x=y
  · subst y
    have hpar : (x+x)%2=0 := by omega
    simp [hpar] <;> omega
  · have hsq : 1 ≤ (x-y)^2 := by
      by_cases h : x<y
      · have hm := Int.mul_nonneg (show 0 ≤ y-x-1 by omega) (show 0 ≤ y-x+1 by omega)
        grind
      · have hm := Int.mul_nonneg (show 0 ≤ x-y-1 by omega) (show 0 ≤ x-y+1 by omega)
        grind
    constructor
    · omega
    constructor
    · intro he
      constructor <;> apply Classical.byContradiction <;> intro hn
      · have hm := Int.mul_nonneg (show 0 ≤ x-y-2 by omega) (show 0 ≤ x-y+2 by omega)
        have hfour : 4 ≤ (x-y)^2 := by grind
        omega
      · have hm := Int.mul_nonneg (show 0 ≤ y-x-2 by omega) (show 0 ≤ y-x+2 by omega)
        have hfour : 4 ≤ (x-y)^2 := by grind
        omega
    · intro hb
      have hh : x-y=1 ∨ x-y= -1 := by omega
      rcases hh with hh | hh <;> rw [hh] <;> simp <;> omega

theorem budget_two (s : Int) : budgetNumerator s 2 = 6*boundary s := by
  have h := twice_boundary s
  unfold budgetNumerator
  grind

theorem budget_upper (s p : Int) (hs : 2 ≤ s) (hp : 2 ≤ p) :
    budgetNumerator s p ≤ 3*p*boundary (s+p-2) ∧
    (budgetNumerator s p = 3*p*boundary (s+p-2) ↔ p=2) := by
  by_cases ht : p=2
  · subst p
    have h : s+2-2=s := by omega
    simp [h, budget_two]
  let c := s+p-2
  have hc : p ≤ c := by dsimp [c]; omega
  have h3 : 3 ≤ p := by omega
  have hbound := twice_boundary c
  have hdiff : 6*p*boundary c - 2*budgetNumerator s p =
      (p-2)*(3*c^2-2*p)-3*p*(c%2)+6*(s%2) := by
    rw [budget_expansion]
    change 6*p*boundary c - 2*(3*c^2+6*p*c+p*(p+7)-3*(s%2)) = _
    have hb : 6*p*boundary c=3*p*(2*boundary c) := by grind
    rw [hb, hbound]
    grind
  have hsize := Int.mul_nonneg (show 0 ≤ c-p by omega) (show 0 ≤ c+p by omega)
  have hlarge := Int.mul_pos (show 0 < p by omega) (show 0 < 3*p-5 by omega)
  have hfactor : 0 < 3*c^2-5*p := by grind
  have hmult := Int.mul_nonneg (show 0 ≤ p-3 by omega) (show 0 ≤ 3*c^2-2*p by omega)
  have hpar := Int.mul_nonneg (show 0 ≤ 3*p by omega) (show 0 ≤ 1-c%2 by omega)
  have hpos : 0 < 6*p*boundary c - 2*budgetNumerator s p := by grind
  have hp' : budgetNumerator s p < 3*p*boundary c := by grind
  change budgetNumerator s p ≤ 3*p*boundary c ∧
    (budgetNumerator s p = 3*p*boundary c ↔ p=2)
  exact ⟨Int.le_of_lt hp', by omega⟩

/-- The scalar conclusion of the local-budget lemma, including both equality conditions. -/
theorem local_budget (n x y p : Int) (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : 2 ≤ p)
    (merge : 3*n*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1)) :
    let c := x+y+p-2
    3*p*n ≤ budgetNumerator (x+y) p ∧ n ≤ boundary c ∧
      (n = boundary c → p=2 ∧ x ≤ y+1 ∧ y ≤ x+1) := by
  dsimp only
  have hl := (balanced_leaf_product x y).1
  have lower : 3*p*n ≤ budgetNumerator (x+y) p := by unfold budgetNumerator; grind
  obtain ⟨upper, heq⟩ := budget_upper (x+y) p (by omega) hp
  refine ⟨lower, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    have hm := Int.mul_pos (show 0 < 3*p by omega)
      (show 0 < n-boundary (x+y+p-2) by omega)
    grind
  · intro hn
    have he : budgetNumerator (x+y) p = 3*p*boundary (x+y+p-2) := by rw [hn] at lower; omega
    refine ⟨heq.mp he, (balanced_leaf_product x y).2.mp ?_⟩
    unfold budgetNumerator at he
    grind

/-- Six times the parity-sensitive reduced gap in Equation (7). -/
def reducedGap (m v p n D eps : Int) : Int :=
  (p-1)*(3*p*(n-2*(m+v))-p*(p+7)-3*(m+v)^2+3*((m+v-p)%2)) +
    6*v*(v+eps)*D

theorem reduced_gap_budget_form (m v p n D eps : Int) :
    reducedGap m v p n D eps =
      (p-1)*(3*p*n-budgetNumerator (m+v-p+2) p)+6*v*(v+eps)*D := by
  rw [budget_expansion]
  have hz : m+v-p+2+p-2=m+v := by omega
  have hpar : (m+v-p+2)%2=(m+v-p)%2 := by omega
  rw [hz, hpar]
  unfold reducedGap
  grind

/-- Six times the lower bound for the gain after merging and balancing. -/
def mergedGap (m v p n D eps R : Int) : Int :=
  (p-1)*(3*p*n-budgetNumerator (m+v-p+2) p) +
    6*(v+R)*(v+R+eps)*D-12*(v+R)*R*(R-1)

theorem remainder_identity (m v p n D eps R : Int) :
    mergedGap m v p n D eps R-reducedGap m v p n D eps =
      6*R*((2*v+R+eps)*D-2*(v+R)*(R-1)) := by
  rw [reduced_gap_budget_form]
  unfold mergedGap
  grind

theorem remainder_bound (m v p n D eps R : Int) (hR : 0 ≤ R) (hD : 2*(v+R) ≤ D) :
    6*R*(2*v+1+eps)*D ≤ mergedGap m v p n D eps R-reducedGap m v p n D eps := by
  rw [remainder_identity]
  by_cases hz : R=0
  · simp [hz]
  · have hcost := Int.mul_nonneg (show 0 ≤ R-1 by omega) (show 0 ≤ D-2*(v+R) by omega)
    have hfact := Int.mul_nonneg (show 0 ≤ 6*R by omega) hcost
    grind

theorem remainder_elimination (m v p n D eps R : Int) (hv : 0 ≤ v) (heps : 0 ≤ eps)
    (hR : 0 ≤ R) (hD : 2*(v+R) ≤ D)
    (zero : v=0 → 0 ≤ reducedGap m v p n D eps)
    (pos : 1 ≤ v → -12*D ≤ reducedGap m v p n D eps)
    (gain : mergedGap m v p n D eps R ≤ 0) : R=0 := by
  apply Classical.byContradiction
  intro hn
  have hpositive : 0 < D := by omega
  have h := remainder_bound m v p n D eps R hR hD
  by_cases hz : v=0
  · have hpen := Int.mul_pos (show 0 < 6*R*(2*v+1+eps) by
      exact Int.mul_pos (by omega) (by omega)) hpositive
    have hf := zero hz
    omega
  · have hf := pos (by omega)
    have hterm : 0 < 6*R*(2*v+1+eps)-12 := by
      have hm := Int.mul_nonneg (show 0 ≤ 6*(R-1) by omega) (show 0 ≤ 2*v+1+eps by omega)
      grind
    have hpen := Int.mul_pos hterm hpositive
    have he : (6*R*(2*v+1+eps)-12)*D=6*R*(2*v+1+eps)*D-12*D := by grind
    omega

end Wiener.CompactV6
