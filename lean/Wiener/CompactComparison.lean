import Wiener.CompactArithmetic

namespace Wiener.CompactV6

private theorem square_nonnegative (x : Int) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · simpa [Int.pow_succ] using Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind

def scaledK (m p Q : Int) : Int := (p-2)*(3*Q-p)+6*Q-3*m^2

def quadraticLower (m v p Q : Int) : Int :=
  3*(2*Q-p+1)*v^2-6*(p-1)*(m+p)*v+(p-1)*scaledK m p Q

theorem reduced_gap_lower (m v p Q eps : Int)
    (hv : 0 ≤ v) (hp : 1 ≤ p) (hQ : 0 ≤ Q) (he : 0 ≤ eps) :
    quadraticLower m v p Q ≤ reducedGap m v p (Q+2*m+3) (Q+eps) eps := by
  have parity := Int.mul_nonneg (show 0 ≤ 3*(p-1) by omega)
    (show 0 ≤ (m+v-p)%2 by omega)
  have extra := Int.mul_nonneg (show 0 ≤ 6*v*eps by exact Int.mul_nonneg (by omega) he)
    (show 0 ≤ v+Q+eps by omega)
  unfold quadraticLower scaledK reducedGap
  grind

def discriminantBound (m p Q : Int) : Int :=
  (2*Q-p+1)*((p-2)*(3*Q-p)-6*m-9)-3*(p-1)*(m+p)^2

def endpoint (m : Int) : Int := 90*m^3-531*m^2+48*m+40

theorem left_endpoint (m : Int) :
    discriminantBound m 4 (3*m-1)=63*m^2-270*m-29 := by
  unfold discriminantBound
  grind

/-- The chord identity after clearing the denominator of `p₀=(3m+2)/2`. -/
theorem chord_identity (m p : Int) :
    let b := 3*m+2
    4*(b-8)*discriminantBound m p (3*m-1) =
      4*(b-2*p)*discriminantBound m 4 (3*m-1)+2*(p-4)*endpoint m+
      2*(b-8)*(p-4)*(b-2*p)*(2*p+24*m+5) := by
  dsimp [discriminantBound, endpoint]
  grind

/-- The right-hand polynomial identity, with `x = 2*(p-p₀)`. -/
theorem right_identity (m p : Int) :
    let x := 2*p-(3*m+2)
    4*discriminantBound m p (2*p-3) = endpoint m +
      x*(6*m*(20*m-51)+(48*m-43)*x+6*x^2) := by
  dsimp [discriminantBound, endpoint]
  grind

private theorem discriminant_factors (m p Q : Int)
    (hm : 6 ≤ m) (hp : 4 ≤ p) (hp' : p ≤ 2*m) (hQ : 3*m-1 ≤ Q) :
    0 < 2*Q-p+1 ∧ 0 < (p-2)*(3*Q-p)-6*m-9 := by
  have h := Int.mul_nonneg (show 0 ≤ p-4 by omega) (show 0 ≤ 3*Q-p by omega)
  constructor
  · omega
  · grind

private theorem discriminant_mono (m p Q Q' : Int)
    (hm : 6 ≤ m) (hp : 4 ≤ p) (hp' : p ≤ 2*m) (hQ : 3*m-1 ≤ Q) (hle : Q ≤ Q') :
    discriminantBound m p Q ≤ discriminantBound m p Q' := by
  obtain ⟨ha, hb⟩ := discriminant_factors m p Q hm hp hp' hQ
  have hf := Int.mul_nonneg (show 0 ≤ 2*(Q'-Q) by omega) (Int.le_of_lt hb)
  have hs := Int.mul_nonneg (show 0 ≤ 2*Q'-p+1 by omega)
    (Int.mul_nonneg (show 0 ≤ p-2 by omega) (show 0 ≤ 3*(Q'-Q) by omega))
  unfold discriminantBound
  grind

theorem discriminant_positive (m p Q : Int)
    (hm : 6 ≤ m) (hp : 4 ≤ p) (hp' : p ≤ 2*m)
    (hQ : 3*m-1 ≤ Q) (hQ' : 2*p-3 ≤ Q) : 0 < discriminantBound m p Q := by
  let b := 3*m+2
  have h₁ := Int.mul_pos (show 0 < m by omega) (show 63*m-270 > 0 by omega)
  have h₁' := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ 63*m-270 by omega)
  have hl : 0 < discriminantBound m 4 (3*m-1) := by rw [left_endpoint]; grind
  have h₂ := Int.mul_nonneg (square_nonnegative m) (show 0 ≤ 90*m-531 by omega)
  have hr : 0 < endpoint m := by unfold endpoint; grind
  by_cases h : 2*p ≤ b
  · have hh := chord_identity m p
    change 4*(b-8)*discriminantBound m p (3*m-1) = _ at hh
    have hnonneg := Int.mul_nonneg (show 0 ≤ 4*(b-2*p) by omega) (Int.le_of_lt hl)
    have hnonneg' := Int.mul_nonneg (show 0 ≤ 2*(p-4) by omega) (Int.le_of_lt hr)
    have hchord := Int.mul_nonneg (show 0 ≤ 2*(b-8) by dsimp [b]; omega)
      (Int.mul_nonneg (show 0 ≤ p-4 by omega)
        (Int.mul_nonneg (show 0 ≤ b-2*p by omega) (show 0 ≤ 2*p+24*m+5 by omega)))
    have hpos : 0 < 4*(b-8)*discriminantBound m p (3*m-1) := by
      by_cases he : p=4
      · subst p
        exact Int.mul_pos (by dsimp [b]; omega) hl
      · have ht := Int.mul_pos (show 0 < 2*(p-4) by omega) hr
        grind only
    have hs : 0 < discriminantBound m p (3*m-1) := by
      apply Classical.byContradiction
      intro hn
      have hm' := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*(b-8) by dsimp [b]; omega)
        (show discriminantBound m p (3*m-1) ≤ 0 by omega)
      omega
    exact Int.lt_of_lt_of_le hs (discriminant_mono m p _ Q hm hp hp' (by omega) hQ)
  · have hbase : 3*m-1 ≤ 2*p-3 := by dsimp [b] at h; omega
    let x := 2*p-b
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hm1 := Int.mul_nonneg (show 0 ≤ 6*m by omega) (show 0 ≤ 20*m-51 by omega)
    have hm2 := Int.mul_nonneg (show 0 ≤ 48*m-43 by omega) hx
    have hsq := square_nonnegative x
    have ht := Int.mul_nonneg hx
      (show 0 ≤ 6*m*(20*m-51)+(48*m-43)*x+6*x^2 by omega)
    have hi := right_identity m p
    change 4*discriminantBound m p (2*p-3) =
      endpoint m+x*(6*m*(20*m-51)+(48*m-43)*x+6*x^2) at hi
    have hs : 0 < discriminantBound m p (2*p-3) := by omega
    exact Int.lt_of_lt_of_le hs (discriminant_mono m p _ Q hm hp hp' hbase hQ')

private theorem quadratic_two (m v Q : Int) (hm : 6 ≤ m) (hv : 1 ≤ v)
    (hQ : 3*m-1 ≤ Q) (hsmall : m^2-2*Q ≤ 2*m+3) : 0 < quadraticLower m v 2 Q := by
  have hv2 := Int.mul_nonneg (show 0 ≤ v-1 by omega) (show 0 ≤ v by omega)
  have hl := Int.mul_nonneg (show 0 ≤ 3*(2*Q-1) by omega) (show 0 ≤ v^2-v by grind)
  have hs := Int.mul_nonneg (show 0 ≤ v-1 by omega) (show 0 ≤ 12*m-21 by omega)
  have ht := Int.mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ 6*(Q-(3*m-1)) by omega)
  unfold quadraticLower scaledK
  grind

private theorem quadratic_three (m v Q : Int) (hm : 6 ≤ m) (hv : 1 ≤ v)
    (hQ : 3*m-1 ≤ Q) (hsmall : m^2-2*Q ≤ 2*m+3) : 0 < quadraticLower m v 3 Q := by
  have hu := Int.mul_nonneg (show 0 ≤ 6*(Q-1) by omega) (show 0 ≤ v-1 by omega)
  have hp := Int.mul_nonneg (show 0 ≤ v-1 by omega)
    (show 0 ≤ 6*(Q-1)*(v+1)-12*(m+3) by grind)
  have hone : 0 < 4*Q-m^2-2*m-8 := by
    by_cases he : m=6
    · subst m
      simp at *
      omega
    · omega
  unfold quadraticLower scaledK
  grind

/-- Lemma 3, in integer units of six times the ordinary Wiener index. -/
theorem reduced_gap_positive (m v p Q eps : Int) (hm : 6 ≤ m)
    (hQ : 3*m-1 ≤ Q) (hsmall : m^2-2*Q ≤ 2*m+3)
    (he : 0 ≤ eps ∧ eps ≤ 1) (hv : 1 ≤ v ∧ v ≤ m-eps)
    (hp : 2 ≤ p ∧ p ≤ m+v) (hd : 2*p ≤ Q+eps+2) :
    0 < reducedGap m v p (Q+2*m+3) (Q+eps) eps := by
  apply Int.lt_of_lt_of_le ?_ (reduced_gap_lower m v p Q eps (by omega) (by omega) (by omega) he.1)
  by_cases htwo : p=2
  · subst p
    exact quadratic_two m v Q hm hv.1 hQ hsmall
  by_cases hthree : p=3
  · subst p
    exact quadratic_three m v Q hm hv.1 hQ hsmall
  have hdisc := discriminant_positive m p Q hm (by omega) (by omega) hQ (by omega)
  have hK := Int.mul_nonneg (show 0 ≤ 2*Q-p+1 by omega)
    (show 0 ≤ 6*Q-3*m^2+6*m+9 by omega)
  let a := 3*(2*Q-p+1)
  let b := -6*(p-1)*(m+p)
  let c := (p-1)*scaledK m p Q
  have hsum : 0 < (2*Q-p+1)*scaledK m p Q-3*(p-1)*(m+p)^2 := by
    unfold scaledK discriminantBound at *
    grind
  have hmul := Int.mul_pos (show 0 < 12*(p-1) by omega) hsum
  have hdisc' : 0 < 4*a*c-b^2 := by dsimp [a,b,c]; grind
  have hs := square_nonnegative (2*a*v+b)
  have hsq : 4*a*(a*v^2+b*v+c) = (2*a*v+b)^2+(4*a*c-b^2) := by grind
  have hpos : 0 < 4*a*(a*v^2+b*v+c) := by omega
  have form : quadraticLower m v p Q = a*v^2+b*v+c := by
    dsimp [quadraticLower,a,b,c]
    grind
  rw [form]
  apply Classical.byContradiction
  intro hn
  have hfail := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*a by dsimp [a]; omega)
    (show a*v^2+b*v+c ≤ 0 by omega)
  omega

end Wiener.CompactV6
