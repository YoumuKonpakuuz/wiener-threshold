import Wiener.CompactComparison

namespace Wiener.CompactV6

open Wiener.Fork (boundary)

theorem boundary_strict_mono (a b : Int) (ha : 0≤a) (hab : a<b) : boundary a<boundary b := by
  have h := Int.mul_nonneg (show 0≤b-a-1 by omega) (show 0≤a+b+4 by omega)
  have h₁ := twice_boundary a
  have h₂ := twice_boundary b
  grind

theorem interval_bounds (m n : Int) (hm : 8≤m) (hn : boundary (m-1)<n) :
    boundary m-n≤m+1 ∧ 3*m-1≤n-2*m-3 ∧ m^2-2*(n-2*m-3)≤2*m+3 := by
  have h₁ := twice_boundary m
  have h₂ := twice_boundary (m-1)
  have hs := Int.mul_nonneg (show 0≤m by omega) (show 0≤m-8 by omega)
  have hdiff : (m-1)^2=m^2-2*m+1 := by grind
  rw [hdiff] at h₂
  grind

theorem interval_fork_length (m p n : Int) (hm : 8≤m) (hp : 2≤p ∧ p≤m)
    (hn : boundary m-n≤m+1) (budget : 3*p*n≤budgetNumerator (m-p+2) p) : p=2 := by
  by_cases he : p=2
  · exact he
  have h3 : 3≤p := by omega
  have h₁ := twice_boundary m
  have h₂ := budget_expansion (m-p+2) p
  have heq : m-p+2+p-2=m := by omega
  rw [heq] at h₂
  have hmul := Int.mul_nonneg (show 0≤6*p by omega) (show 0≤n-(boundary m-m-1) by omega)
  have hpar := Int.mul_nonneg (show 0≤3*p by omega) (show 0≤1-m%2 by omega)
  have hfirst := Int.mul_nonneg (show 0≤m-8 by omega) (show 0≤3*m+6 by omega)
  have hcoef : 0≤3*m^2-6*m-2*(p+3)-5 := by grind
  have hpos := Int.mul_nonneg (show 0≤p-3 by omega) hcoef
  have hscale := congrArg (fun z : Int => 3*p*z) h₁
  dsimp only at hscale
  grind

theorem interval_merged_positive (m v p n eps R : Int) (hm : 8≤m)
    (hn : boundary (m-1)<n) (heps : 0≤eps ∧ eps≤1)
    (hv : 0≤v) (hR : 0≤R) (he : 1≤v+R ∧ v+R≤m-eps)
    (hp : 2≤p ∧ p≤m+v) (hfit : 2*p≤n-2*m-1+eps)
    (budget : 3*p*n ≤ budgetNumerator (m+v-p+2) p) :
    0 < mergedGap m v p n (n-2*m-3+eps) eps R := by
  let Q := n-2*m-3
  let D := Q+eps
  obtain ⟨near,hQ,hs⟩ := interval_bounds m n hm hn
  have hD : 2*(v+R)≤D := by dsimp [D,Q]; omega
  have h := remainder_bound m v p n D eps R hR hD
  by_cases hz : v=0
  · subst v
    have hpmax : 2≤p ∧ p≤m := by omega
    have hb : 3*p*n ≤ budgetNumerator (m-p+2) p := by simpa using budget
    have ht := interval_fork_length m p n hm hpmax near hb
    subst p
    have hf := reduced_gap_budget_form m 0 2 n D eps
    have harg : m+0-2+2=m := by omega
    rw [harg,budget_two] at hf
    have hval : reducedGap m 0 2 n D eps=6*(n-boundary m) := by grind
    have hpenalty := Int.mul_nonneg (show 0≤6*(R-1) by omega) (show 0≤(1+eps)*D by
      exact Int.mul_nonneg (by omega) (by dsimp [D,Q]; omega))
    have hpenalty' := Int.mul_nonneg heps.1 (show 0≤6*D by dsimp [D,Q]; omega)
    have hmin : 6*D ≤ 6*R*(2*0+1+eps)*D := by grind
    have hD' : m+1<D := by dsimp [D,Q]; omega
    change 0 < mergedGap m 0 2 n D eps R
    omega
  · have hq : Q+2*m+3=n := by dsimp [Q]; omega
    have ht := reduced_gap_positive m v p Q eps (by omega) hQ hs heps (by omega) hp
      (by dsimp [Q]; omega)
    rw [hq] at ht
    change 0 < reducedGap m v p n D eps at ht
    have hpenalty := Int.mul_nonneg (Int.mul_nonneg (show 0≤6*R by omega)
      (show 0≤2*v+1+eps by omega)) (show 0≤D by omega)
    change 0 < mergedGap m v p n D eps R
    omega

end Wiener.CompactV6
