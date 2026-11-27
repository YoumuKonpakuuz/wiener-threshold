import Std
import Lean.Elab.Tactic.Grind

/-! The terminal-fork budget in the large-parameter proof. All variables count
vertices or edges; integers let us express changes of score without truncation.
The hypothesis `hmerge` is the nonpositive merge gain after cancelling the
strictly positive factor `(p-1)/6`. -/

namespace Wiener.Fork

def boundary (m : Int) : Int := 1 + 2 * ((m + 2)^2 / 4)

private theorem squareNonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hz : 0 ≤ -z := by omega
    have h' := Int.mul_nonneg hz hz
    grind

/-- A square has residue zero or one modulo four. These tight bounds retain
the parity correction in the boundary value without a real division. -/
theorem boundary_bounds (m : Int) :
    (m+2)^2 + 1 ≤ 2 * boundary m ∧ 2 * boundary m ≤ (m+2)^2 + 2 := by
  let t := (m+2)/2
  have ht : m+2 = 2*t ∨ m+2 = 2*t + 1 := by dsimp [t]; omega
  unfold boundary
  rcases ht with he | ho
  · have hs : (m+2)^2 = 4*(t*t) := by rw [he]; grind
    rw [hs]
    omega
  · have hs : (m+2)^2 = 4*(t*t+t)+1 := by rw [ho]; grind
    rw [hs]
    omega

/- At leaf distance at least three, move the length down to `q=min(p,m+2)`.
The vertex budget pays for the accompanying increase from `s` to `m`. -/
private theorem longForkImpossible (m n s p : Int)
    (hm : 12 ≤ m) (hn : (m+2)^2 + 1 ≤ 2*n) (hs : 2 ≤ s) (hsm : s ≤ m)
    (hp : 3 ≤ p) (hbudget : s+p-2 ≤ 2*m)
    (hgain : 3*n*p ≤ 3*(s-2)^2 + p*(12*s+10*p-17)) : False := by
  let q := if p ≤ m+2 then p else m+2
  have hlen : 3 ≤ q ∧ q ≤ m+2 ∧ q ≤ p ∧ 12*s+10*p ≤ 12*m+10*q := by
    by_cases h : p ≤ m+2
    · simp only [q, if_pos h]; omega
    · simp only [q, if_neg h]; omega
  obtain ⟨hq, hqm, hqp, hsp⟩ := hlen
  have sq := squareNonneg (m-12)
  have coef : 20 ≤ 3*(m-2)^2-20*q := by grind
  have prod := Int.mul_nonneg (show 0 ≤ q-2 by omega)
    (show 0 ≤ 3*(m-2)^2-20*q-20 by omega)
  have scaled := Int.mul_nonneg (show 0 ≤ q by omega)
    (show 0 ≤ 2*n-((m+2)^2+1) by omega)
  have strict : 3*(m-2)^2 < q*(3*n-12*m-10*q+17) := by grind
  have hc : 0 ≤ 3*n-12*m-10*q+17 := by grind
  have widen := Int.mul_nonneg (show 0 ≤ p-q by omega) hc
  have move := Int.mul_nonneg (show 0 ≤ p by omega)
    (show 0 ≤ (12*m+10*q)-(12*s+10*p) by omega)
  have side := Int.mul_nonneg (show 0 ≤ m-s by omega)
    (show 0 ≤ m+s-4 by omega)
  grind

/-- At or above the transition a fork has at least `m` leaves. If it has
exactly `m`, its length is two, its two leaf counts are balanced, and the
tree order is exactly the boundary value. This result is uniform in `m`. -/
theorem fork_budget (m n x y p : Int)
    (hm : 12 ≤ m) (hn : boundary m ≤ n)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : 2 ≤ p)
    (hbudget : x+y+p-2 ≤ 2*m)
    (hmerge : 3*n*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1)) :
    m ≤ x+y ∧ (x+y = m → n = boundary m ∧ p = 2 ∧ x ≤ y+1 ∧ y ≤ x+1) := by
  by_cases short : x+y ≤ m
  · obtain ⟨hlo, _⟩ := boundary_bounds m
    have low : (m+2)^2 + 1 ≤ 2*n := by omega
    have square := squareNonneg (x-y)
    have major : 3*n*p ≤ 3*(x+y-2)^2+p*(12*(x+y)+10*p-17) := by grind
    have len : p = 2 := by
      apply Classical.byContradiction
      intro h
      exact longForkImpossible m n (x+y) p hm low (by omega) short (by omega) hbudget major
    subst p
    have eqs : x+y = m := by
      apply Classical.byContradiction
      intro h
      have wid := Int.mul_nonneg (show 0 ≤ m-(x+y)-1 by omega)
        (show 0 ≤ m+x+y+5 by omega)
      grind
    subst m
    have score : n = boundary (x+y) := by grind
    have balance : (x-y)*(x-y) ≤ 1 := by grind
    have dx : x ≤ y+1 := by
      apply Classical.byContradiction
      intro h
      have mul := Int.mul_nonneg (show 0 ≤ x-y-2 by omega) (show 0 ≤ x-y+2 by omega)
      grind
    have dy : y ≤ x+1 := by
      apply Classical.byContradiction
      intro h
      have mul := Int.mul_nonneg (show 0 ≤ y-x-2 by omega) (show 0 ≤ y-x+2 by omega)
      grind
    exact ⟨by omega, fun _ => ⟨score, rfl, dx, dy⟩⟩
  · omega

/-- The two ends are separated at every order covered by the large-parameter
argument. `n-k` is the diameter and `r` counts off-path vertices. -/
theorem long_diameter (m n k r : Int) (hm : 12 ≤ m) (hn : boundary m ≤ n)
    (hk : k ≤ 2*m+1) (hr : r ≤ 2*m) : 2*r < n-k-2 := by
  obtain ⟨lo, _⟩ := boundary_bounds m
  have sq := squareNonneg (m-12)
  grind

/-- Strict increase in score in the cross-end leaf move. `t` is the sum of
the attachment index minus one over all `a` extra vertices of the first end. -/
theorem leaf_move_positive (m r a b e d t : Int) (he : 1 ≤ e)
    (ha : a = m+e) (hb : b = r-a) (har : a ≤ r)
    (hr : r ≤ 2*m) (hd : 2*r < d-2) (ht : t ≤ e*a) :
    0 < (a-b-1)*(d-2)-2*t := by
  have first := Int.mul_nonneg (show 0 ≤ a-b-1-e by omega)
    (show 0 ≤ d-2 by omega)
  have second := Int.mul_pos (show 0 < e by omega) (show 0 < d-2-2*a by omega)
  grind

/-- Every off-path attachment lies on the first support, on the chosen
fork, or in a remaining branch whose length fits the remaining budget. -/
theorem attachment_index (s p m a i : Int) (h : m < a) (hmin : m ≤ s)
    (hlen : 2 ≤ p) (hside : s+p-2 ≤ a) (heq : s = m → p = 2)
    (hi : i = 1 ∨ i = p ∨ i ≤ a-(s+p-2)) : i-1 ≤ a-m := by
  by_cases hsm : s = m
  · have len := heq hsm
    omega
  · omega

theorem attachment_sum (indices : List Int) (e : Int)
    (h : ∀ i ∈ indices, i-1 ≤ e) :
    (indices.map (fun i => i-1)).sum ≤ e*(indices.length : Int) := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    have hi := h i (by simp)
    have hr := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add_one]
    grind

/-- Combine the fork inequality and the opposite-end move. The move
hypothesis states its score is nonpositive at an extremum; the index bound
is needed only in the case where the side uses more than `m` vertices.
The two branches exhaust all extra vertices on that side. -/
theorem saturated_fork (m n r a d t x y p : Int)
    (hm : 12 ≤ m) (hn : boundary m ≤ n) (hr : r ≤ 2*m)
    (har : a ≤ r) (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : 2 ≤ p)
    (hside : x+y+p-2 ≤ a) (hd : 2*r < d-2)
    (hmerge : 3*n*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1))
    (hindices : m < a → t ≤ (a-m)*a)
    (hmove : m < a → (a-(r-a)-1)*(d-2)-2*t ≤ 0) :
    a = m ∧ x+y = a ∧ n = boundary m ∧ p = 2 ∧ x ≤ y+1 ∧ y ≤ x+1 := by
  obtain ⟨hmin, heq⟩ := fork_budget m n x y p hm hn hx hy hp (by omega) hmerge
  have noExcess : a ≤ m := by
    apply Classical.byContradiction
    intro h
    have hex : m < a := by omega
    have pos := leaf_move_positive m r a (r-a) (a-m) d t (by omega) (by omega)
      rfl har hr hd (hindices hex)
    have fail := hmove hex
    omega
  exact ⟨by omega, by omega, heq (by omega)⟩

end Wiener.Fork
