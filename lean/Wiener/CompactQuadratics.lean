import Wiener.CompactComparison

namespace Wiener.CompactV6

open Wiener.Fork (boundary)

def lastDiameter (k : Nat) : Int :=
  if k ≤ 7 then (k:Int)+1 else boundary ((k/2:Nat):Int)-k

abbrev halfDeficit (k : Nat) : Int := ((k/2:Nat):Int)
abbrev deficitParity (k : Nat) : Int := 2*halfDeficit k+1-k

def gapAt (k : Nat) (p v d : Int) : Int :=
  reducedGap (halfDeficit k) v p (k+d) (d-2) (deficitParity k)

def uncorrected (k : Nat) (p v : Int) : Int :=
  let m := halfDeficit k
  let d := lastDiameter k
  let D := d-2
  (6*D-3*(p-1))*v^2 + (6*deficitParity k*D-6*(p-1)*(m+p))*v +
    (p-1)*(3*p*(k+d-2*m)-p*(p+7)-3*m^2)

theorem parity_correction (k : Nat) (p v : Int) :
    gapAt k p v (lastDiameter k) = uncorrected k p v + 3*(p-1)*((halfDeficit k+v-p)%2) := by
  unfold gapAt uncorrected reducedGap
  grind

abbrev feasible (k : Nat) (p v : Int) : Prop :=
  2 ≤ p ∧ p ≤ halfDeficit k+v ∧ 1 ≤ v ∧ v ≤ halfDeficit k-deficitParity k

abbrev boundaryFeasible (k : Nat) (p v : Int) : Prop := feasible k p v ∧ 2*p ≤ lastDiameter k

structure MinimumRow where
  k : Nat
  p : Int
  v : Int
  value : Int
  deriving DecidableEq

def minima : List MinimumRow :=
  [⟨3,2,1,0⟩, ⟨4,2,1,9⟩, ⟨5,2,1,9⟩, ⟨5,3,2,-6⟩, ⟨6,2,1,24⟩, ⟨6,3,1,-6⟩,
   ⟨7,2,1,12⟩, ⟨7,3,1,6⟩, ⟨7,4,2,-33⟩, ⟨9,2,1,9⟩, ⟨9,3,1,0⟩, ⟨9,4,2,-12⟩,
   ⟨9,5,3,-96⟩, ⟨11,2,1,24⟩, ⟨11,3,1,30⟩, ⟨11,4,1,84⟩, ⟨11,5,2,120⟩,
   ⟨11,6,3,108⟩, ⟨11,7,4,-12⟩]

/-- Table 1's nonpositive rows, using scores scaled by six. -/
def nonpositiveRows : List (Nat × Int × Int × Int) :=
  [(3,2,1,0), (5,3,1,0), (5,3,2,0), (6,3,1,0), (7,4,2,-24), (7,4,3,-24),
   (9,3,1,0), (9,4,2,-12), (9,5,2,-48), (9,5,3,-96), (9,5,4,-48), (11,7,4,-12)]

private theorem small_diameter_bound : ∀ k : Fin 12, 3 ≤ (k:Nat) → lastDiameter k ≤ 15 := by decide

private theorem small_bounds (k : Nat) (p v : Int) (hk : 3 ≤ k ∧ k ≤ 11)
    (hf : boundaryFeasible k p v) : 0 ≤ p ∧ p < 8 ∧ 0 ≤ v ∧ v < 6 := by
  have hd := small_diameter_bound ⟨k,by omega⟩ hk.1
  change lastDiameter k ≤ 15 at hd
  obtain ⟨⟨hp,_,hv,hv'⟩,hp'⟩ := hf
  unfold deficitParity halfDeficit at hv'
  omega

private theorem minima_witnesses : minima.length=19 ∧
    ∀ r, r ∈ minima → boundaryFeasible r.k r.p r.v ∧ uncorrected r.k r.p r.v=r.value := by
  change minima.length=19 ∧ ∀ r ∈ minima, _
  have check : ∀ r ∈ minima, boundaryFeasible r.k r.p r.v ∧ uncorrected r.k r.p r.v=r.value := by
    exact List.all_eq_true.mp (by decide :
      minima.all (fun r => decide (boundaryFeasible r.k r.p r.v ∧ uncorrected r.k r.p r.v=r.value)) = true)
      |> fun h r hr => of_decide_eq_true (h r hr)
  exact ⟨by decide, check⟩

private theorem minima_check : ∀ (k : Fin 12) (p : Fin 8) (v : Fin 6),
    3 ≤ (k:Nat) → (k:Nat) ≠ 8 → (k:Nat) ≠ 10 → boundaryFeasible k (p:Nat) (v:Nat) →
    (minima.any fun r => decide (r.k=(k:Nat) ∧ r.p=(p:Nat) ∧ r.value≤uncorrected k (p:Nat) (v:Nat))) = true := by
  decide

theorem table_minima (k : Nat) (p v : Int) (hk : 3 ≤ k ∧ k ≤ 11) (h8 : k ≠ 8) (h10 : k ≠ 10)
    (hf : boundaryFeasible k p v) :
    ∃ r ∈ minima, r.k=k ∧ r.p=p ∧ boundaryFeasible k p r.v ∧
      uncorrected k p r.v=r.value ∧ r.value ≤ uncorrected k p v := by
  have h := small_bounds k p v hk hf
  let i : Fin 8 := ⟨p.toNat,by omega⟩
  let j : Fin 6 := ⟨v.toNat,by omega⟩
  have hi : ((i:Nat):Int)=p := by dsimp [i]; omega
  have hj : ((j:Nat):Int)=v := by dsimp [j]; omega
  have check := minima_check ⟨k,by omega⟩ i j hk.1 h8 h10 (by simpa only [hi,hj] using hf)
  obtain ⟨r,hr,hval⟩ := List.any_eq_true.mp check
  have hrow := of_decide_eq_true hval
  change r.k=k ∧ r.p=((i:Nat):Int) ∧ r.value ≤ uncorrected k (i:Nat) (j:Nat) at hrow
  rw [hi,hj] at hrow
  obtain ⟨rK,rP,rV⟩ := hrow
  have hw := minima_witnesses.2 r hr
  rw [rK,rP] at hw
  exact ⟨r,hr,rK,rP,hw.1,hw.2,rV⟩

private theorem low_check : ∀ (k : Fin 12) (p : Fin 8) (v : Fin 6),
    3 ≤ (k:Nat) → boundaryFeasible k (p:Nat) (v:Nat) →
    let F := gapAt k (p:Nat) (v:Nat) (lastDiameter k)
    0 ≤ F+12*(lastDiameter k-2) ∧
      (F ≤ 0 ↔ ((k:Nat), ((p:Nat):Int), ((v:Nat):Int), F) ∈ nonpositiveRows) ∧
      0 < gapAt k (p:Nat) (v:Nat) (lastDiameter k+1) := by
  decide

theorem table_nonpositive (k : Nat) (p v : Int) (hk : 3 ≤ k ∧ k ≤ 11) (hf : boundaryFeasible k p v) :
    let F := gapAt k p v (lastDiameter k)
    0 ≤ F+12*(lastDiameter k-2) ∧ (F ≤ 0 ↔ (k,p,v,F) ∈ nonpositiveRows) ∧
      0 < gapAt k p v (lastDiameter k+1) := by
  have h := small_bounds k p v hk hf
  let i : Fin 8 := ⟨p.toNat,by omega⟩
  let j : Fin 6 := ⟨v.toNat,by omega⟩
  have hi : ((i:Nat):Int)=p := by dsimp [i]; omega
  have hj : ((j:Nat):Int)=v := by dsimp [j]; omega
  simpa only [hi,hj] using low_check ⟨k,by omega⟩ i j hk.1 (by simpa only [hi,hj] using hf)

theorem gap_affine (k : Nat) (p v d d' : Int) :
    gapAt k p v d'-gapAt k p v d = (d'-d)*(3*p*(p-1)+6*v*(v+deficitParity k)) := by
  unfold gapAt reducedGap
  grind

theorem gap_monotone (k : Nat) (p v d d' : Int) (hd : d ≤ d') (hp : 2 ≤ p) (hv : 1 ≤ v) :
    gapAt k p v d ≤ gapAt k p v d' := by
  have he : 0 ≤ deficitParity k := by unfold deficitParity halfDeficit; omega
  have ha := Int.mul_nonneg (show 0 ≤ 3*p by omega) (show 0 ≤ p-1 by omega)
  have hb := Int.mul_nonneg (show 0 ≤ 6*v by omega) (show 0 ≤ v+deficitParity k by omega)
  have hc := Int.mul_nonneg (show 0 ≤ d'-d by omega) (show 0 ≤ 3*p*(p-1)+6*v*(v+deficitParity k) by omega)
  rw [← gap_affine] at hc
  omega

def highOffset (k : Nat) (p : Int) : Int :=
  let m := halfDeficit k
  let eps := deficitParity k
  4*p^2-(2*m+4-eps)*p-4*m^2+4*eps*m-4*eps^2

theorem high_square (k : Nat) (p v : Int) :
    gapAt k p v (2*p) = (p-1)*((3*v-p-halfDeficit k+2*deficitParity k)^2+
      3*((halfDeficit k+v-p)%2)+highOffset k p) := by
  have hk : (k:Int)=2*halfDeficit k+1-deficitParity k := by unfold deficitParity; omega
  unfold gapAt reducedGap highOffset
  grind

private theorem high_first : ∀ k : Fin 12, 4 ≤ (k:Nat) →
    let q := lastDiameter k/2+1
    3 ≤ q ∧ 0 ≤ highOffset k q ∧ (highOffset k q=0 → (k:Nat)=6 ∧ q=4) := by decide

theorem high_fork_positive (k : Nat) (p v : Int) (hk : 3 ≤ k ∧ k ≤ 11)
    (hf : feasible k p v) (hd : lastDiameter k < 2*p) : 0 < gapAt k p v (2*p) := by
  have hk' : 4 ≤ k := by
    by_cases ht : k=3
    · subst k
      simp [lastDiameter] at hd
      obtain ⟨_,hp,_,hv⟩ := hf
      have hm : halfDeficit 3=1 := by decide
      have he : deficitParity 3=0 := by decide
      rw [hm] at hp hv
      rw [he] at hv
      omega
    · omega
  let q := lastDiameter k/2+1
  have hq : q ≤ p := by dsimp [q]; omega
  obtain ⟨hq', hzero, hex⟩ := high_first ⟨k,by omega⟩ hk'
  change 3 ≤ q at hq'
  change 0 ≤ highOffset k q at hzero
  change highOffset k q=0 → k=6 ∧ q=4 at hex
  have hm5 : halfDeficit k ≤ 5 := by unfold halfDeficit; omega
  have he0 : 0 ≤ deficitParity k := by unfold deficitParity halfDeficit; omega
  have hstep : highOffset k p-highOffset k q = (p-q)*(4*(p+q)-(2*halfDeficit k+4-deficitParity k)) := by
    unfold highOffset
    grind
  have hm := Int.mul_nonneg (show 0 ≤ p-q by omega)
    (show 0 ≤ 4*(p+q)-(2*halfDeficit k+4-deficitParity k) by omega)
  let x := 3*v-p-halfDeficit k+2*deficitParity k
  have hsq : 0 ≤ x^2 := by
    by_cases ht : 0 ≤ x
    · simpa [Int.pow_succ] using Int.mul_nonneg ht ht
    · have ht' := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
      grind
  rw [high_square]
  apply Int.mul_pos (by omega)
  change 0 < x^2+3*((halfDeficit k+v-p)%2)+highOffset k p
  by_cases hl : q < p
  · have hm' := Int.mul_pos (show 0 < p-q by omega)
      (show 0 < 4*(p+q)-(2*halfDeficit k+4-deficitParity k) by omega)
    omega
  · have he : p=q := by omega
    rw [he]
    by_cases hz : highOffset k q=0
    · obtain ⟨hk6,hq4⟩ := hex hz
      have hh : x ≠ 0 := by
        dsimp [x]
        rw [he,hq4,hk6]
        change 3*v-4-3+2*1 ≠ 0
        omega
      have hp2 : 0 < x^2 := by
        by_cases ht : 0 < x
        · simpa [Int.pow_succ] using Int.mul_pos ht ht
        · have ht' := Int.mul_pos (show 0 < -x by omega) (show 0 < -x by omega)
          grind
      omega
    · omega

/-- Completeness of the twelve nonpositive rows, including all larger diameters. -/
theorem small_gap_classification (k : Nat) (p v d : Int) (hk : 3 ≤ k ∧ k ≤ 11)
    (hf : feasible k p v) (hd : lastDiameter k ≤ d) (hp : 2*p ≤ d) :
    -12*(d-2) ≤ gapAt k p v d ∧
      (gapAt k p v d ≤ 0 → d=lastDiameter k ∧ (k,p,v,gapAt k p v d) ∈ nonpositiveRows) := by
  have hdk : 2 ≤ lastDiameter k := by
    have check : ∀ k : Fin 12, 3 ≤ (k:Nat) → 2 ≤ lastDiameter k := by decide
    exact check ⟨k,by omega⟩ hk.1
  by_cases low : 2*p ≤ lastDiameter k
  · obtain ⟨hbound, hrows, hnext⟩ := table_nonpositive k p v hk ⟨hf,low⟩
    have hm := gap_monotone k p v _ d hd hf.1 hf.2.2.1
    refine ⟨by omega,?_⟩
    intro hn
    have he : d=lastDiameter k := by
      by_cases ht : d=lastDiameter k
      · exact ht
      · have h := gap_monotone k p v (lastDiameter k+1) d (by omega) hf.1 hf.2.2.1
        omega
    subst d
    exact ⟨rfl, hrows.mp hn⟩
  · have h := high_fork_positive k p v hk hf (by omega)
    have hm := gap_monotone k p v (2*p) d hp hf.1 hf.2.2.1
    omega

end Wiener.CompactV6
