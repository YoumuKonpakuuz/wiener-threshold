import Wiener.CompactQuadratics
import Wiener.CompactIntervalArithmetic

namespace Wiener.CompactV6

open Wiener.Fork (boundary)

theorem threshold_bounds (k : Nat) (d : Int) (hk : 3≤k) (hd : lastDiameter k≤d) :
    4≤d ∧ boundary (halfDeficit k)≤k+d ∧ 2*(halfDeficit k-deficitParity k)≤d-2 := by
  by_cases small : k≤11
  · have check : ∀ k : Fin 12, 3≤(k:Nat) →
        4≤lastDiameter k ∧ boundary (halfDeficit k)≤(k:Nat)+lastDiameter k ∧
        2*(halfDeficit k-deficitParity k)≤lastDiameter k-2 := by decide
    have h := check ⟨k,by omega⟩ hk
    change 4≤lastDiameter k ∧ boundary (halfDeficit k)≤(k:Int)+lastDiameter k ∧
        2*(halfDeficit k-deficitParity k)≤lastDiameter k-2 at h
    omega
  · let m := halfDeficit k
    have hm : 6≤m := by dsimp [m,halfDeficit]; omega
    have h := twice_boundary m
    have hs := Int.mul_nonneg (show 0≤m by omega) (show 0≤m-4 by omega)
    have hn : (k:Int)≤2*m+1 := by dsimp [m,halfDeficit]; omega
    have he : 0≤deficitParity k := by unfold deficitParity halfDeficit; omega
    have hlast : lastDiameter k=boundary m-k := by simp [lastDiameter,show ¬k≤7 by omega,m]
    rw [hlast] at hd
    change 4≤d ∧ boundary m≤k+d ∧ 2*(m-deficitParity k)≤d-2
    grind

private theorem large_gap_positive (k : Nat) (p v d : Int) (hk : 12≤k)
    (hd : lastDiameter k≤d) (hf : feasible k p v) (hfit : 2*p≤d) : 0 < gapAt k p v d := by
  let m := halfDeficit k
  let eps := deficitParity k
  let Q := (k:Int)+d-2*m-3
  have hm : 6≤m := by dsimp [m,halfDeficit]; omega
  have he : 0≤eps ∧ eps≤1 := by dsimp [eps,deficitParity,halfDeficit]; omega
  have hn : boundary m≤k+d := (threshold_bounds k d (by omega) hd).2.1
  have h := twice_boundary m
  have hq : m^2-1≤2*Q := by dsimp [Q]; omega
  have hh := Int.mul_nonneg (show 0≤m by omega) (show 0≤m-6 by omega)
  have hQ : 3*m-1≤Q := by grind
  obtain ⟨hp,hpv,hv,hvm⟩ := hf
  have res := reduced_gap_positive m v p Q eps hm hQ (by omega) he ⟨hv,hvm⟩ ⟨hp,hpv⟩ (by dsimp [Q,eps,deficitParity,m]; omega)
  have h₁ : Q+2*m+3=(k:Int)+d := by dsimp [Q]; omega
  have h₂ : Q+eps=d-2 := by dsimp [Q,eps,deficitParity,m]; omega
  rw [h₁,h₂] at res
  exact res

/-- In the threshold range an excessive side must be one of Table 1's
twelve surviving rows and must exhaust the two displayed fork branches. -/
theorem threshold_excess_rows (k : Nat) (p v d R : Int) (hk : 3≤k) (hd : lastDiameter k≤d)
    (hv : 0≤v) (hR : 0≤R) (he : 1≤v+R ∧ v+R≤halfDeficit k-deficitParity k)
    (hp : 2≤p ∧ p≤halfDeficit k+v) (hfit : 2*p≤d)
    (gain : mergedGap (halfDeficit k) v p (k+d) (d-2) (deficitParity k) R≤0) :
    R=0 ∧ k≤11 ∧ d=lastDiameter k ∧ (k,p,v,gapAt k p v d) ∈ nonpositiveRows := by
  let m := halfDeficit k
  let eps := deficitParity k
  obtain ⟨hdiam,hn,hD⟩ := threshold_bounds k d hk hd
  have heps : 0≤eps := by dsimp [eps,deficitParity,halfDeficit]; omega
  change boundary m≤(k:Int)+d at hn
  have hD' : 2*(v+R)≤d-2 := by dsimp [m,eps] at *; omega
  have zero : v=0 → 0≤gapAt k p v d := by
    intro hzero; subst v
    have hg := reduced_gap_budget_form m 0 p (k+d) (d-2) eps
    have hbud := (budget_upper (m+0-p+2) p (by omega) hp.1).1
    have harg : m+0-p+2+p-2=m := by omega
    rw [harg] at hbud
    have hm' := Int.mul_nonneg (show 0≤3*p by omega) (show 0≤(k:Int)+d-boundary m by omega)
    have hnum : 0≤3*p*((k:Int)+d)-budgetNumerator (m+0-p+2) p := by grind
    have hmul := Int.mul_nonneg (show 0≤p-1 by omega) hnum
    change 0≤reducedGap m 0 p (k+d) (d-2) eps
    rw [hg]
    simpa using hmul
  have lower : 1≤v → -12*(d-2)≤gapAt k p v d := by
    intro hv'
    have hf : feasible k p v := ⟨hp.1,hp.2,hv',by omega⟩
    by_cases small : k≤11
    · exact (small_gap_classification k p v d ⟨hk,small⟩ hf hd hfit).1
    · have h := large_gap_positive k p v d (by omega) hd hf hfit
      omega
  have hz := remainder_elimination m v p (k+d) (d-2) eps R hv heps hR hD' zero lower gain
  have hdiff := remainder_identity m v p (k+d) (d-2) eps R
  rw [hz] at hdiff gain
  have hg : gapAt k p v d≤0 := by
    change reducedGap m v p (k+d) (d-2) eps≤0
    simp only [Int.mul_zero,Int.zero_mul] at hdiff
    change mergedGap m v p (k+d) (d-2) eps 0 ≤ 0 at gain
    omega
  have hf : feasible k p v := ⟨hp.1,hp.2,by omega,by omega⟩
  have hsmall : k≤11 := by
    apply Classical.byContradiction
    intro hn
    have := large_gap_positive k p v d (by omega) hd hf hfit
    omega
  obtain ⟨hd',has⟩ := (small_gap_classification k p v d ⟨hk,hsmall⟩ hf hd hfit).2 hg
  exact ⟨hz,hsmall,hd',has⟩

theorem regular_rows_excluded (k : Nat) (p v score : Int) (hk : k=8 ∨ k=10 ∨ 12≤k) :
    (k,p,v,score) ∉ nonpositiveRows := by
  simp only [nonpositiveRows,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false]
  omega

end Wiener.CompactV6
