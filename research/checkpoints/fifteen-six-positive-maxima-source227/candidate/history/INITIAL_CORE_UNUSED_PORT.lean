import OneEightLow111FifteenSixReduction

namespace P196.Research.OneEightLow111FifteenSixPositiveMaxima
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111FifteenSixReduction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. Same original18 inlet and same selected successor.
   Width is derived from the actual growing head; no future or room premise is added. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem head_ten_next_low_zero
    (P U : Nat → Nat) (W : Nat) (hP : Admissible W P)
    (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10) :
    carry U 1=0 := by
  have pOne : carry P 1=1 := by
    change (P 0+0)/10=1
    simp only [hP0,Nat.reduceAdd,Nat.reduceDiv]
  have emitted := next_column_overflow_outer P W hP.1 hGrowP
  have actual := hPU 0 (by omega)
  rw [actual,pOne,hP0] at emitted
  have uOne : U 0=1 := by omega
  change (U 0+0)/10=0
  simp only [uOne,Nat.reduceAdd,Nat.reduceDiv]

private theorem seven_eight_maximum_forces_high111
    (u t r q a b c : Nat)
    (uLower : 7≤u) (uUpper : u≤8)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10)
    (maximum : (u=7 ∧ q=9) ∨ (u=8 ∧ q=17)) :
    a=1 ∧ b=1 ∧ c=1 ∧ 16≤t ∧ t≤18 ∧ 14≤r ∧ r≤18 := by
  have lowSmall : u+1<10 := by omega
  have highSmall : u+a<10 := by omega
  rw [Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at et
  have tRange : 15≤t ∧ t≤18 := by omega
  have tlDiv : (t+1)/10=1 := by omega
  have thDiv : (t+b)/10=1 := by omega
  have tl := Nat.mod_add_div (t+1) 10
  have th := Nat.mod_add_div (t+b) 10
  rw [tlDiv] at tl
  rw [thDiv] at th
  have rBalance : r+20=2*t+1+b := by omega
  have rRange : 11≤r ∧ r≤18 := by omega
  have rlDiv : r/10=1 := by omega
  have rhDiv : (r+c)/10=1 := by omega
  have rl := Nat.mod_add_div r 10
  have rh := Nat.mod_add_div (r+c) 10
  rw [rlDiv] at rl
  rw [rhDiv] at rh
  have qBalance : q+20=2*r+c := by omega
  rcases maximum with ⟨seven,nine⟩ | ⟨eight,seventeen⟩ <;> omega

private theorem low011_high111_not_small
    (u t r a b c : Nat)
    (uUpper : u≤12)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) : False := by
  have uLower : 9≤u := by omega
  by_cases nine : u=9
  · have aOne : a=1 := by omega
    have tNine : t=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b=1 := by omega
    have rZero : r=0 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    omega
  · have uDiv : u/10=1 := by omega
    have low := Nat.mod_add_div u 10
    have high := Nat.mod_add_div (u+a) 10
    rw [uDiv] at low
    rw [uHigh] at high
    have tBalance : t+20=2*u+a := by omega
    omega

theorem same_matched_six_fifteen_current_six_excludes_positive_maxima
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenLow011SixEntry P U W L i)
    (qSix : nextColumns (nextColumns (nextColumns U L) L) L i=6) :
    FifteenSixSuccessorReduction P U W L i ∧
      (U (i+1)=7 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠9) ∧
      (U (i+1)=8 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠17) := by
  have previous := same_matched_six_fifteen_current_six_reduction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSix
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  have retained := previous
  obtain ⟨_ti,_ri,_uh,_th,_rh,inside,nextBase,baseBound,matched,emitted,
    ul,tl,rl,aBit,bBit,cBit,tEmission,rEmission,qEmission,_ueq,_teq,_req,
    _zeroCase⟩ := retained
  change j<W at inside
  change Matched P W j nextBase at matched
  change U j=6+nextBase at emitted
  change carry U j=1 at ul
  change carry T j=1 at tl
  change carry R j=0 at rl
  change a≤1 at aBit
  change b≤1 at bBit
  change c≤1 at cBit
  change T j=(U j+1)%10+(U j+a)%10 at tEmission
  change R j=(T j+1)%10+(T j+b)%10 at rEmission
  change Q j=R j%10+(R j+c)%10 at qEmission
  have headLow := head_ten_next_low_zero P U W hP hGrowP hPU hP0
  have impossible : (U j=7 ∧ Q j=9) ∨ (U j=8 ∧ Q j=17) → False := by
    intro maximum
    have uLower : 7≤U j := by rcases maximum with h | h <;> omega
    have uUpper : U j≤8 := by rcases maximum with h | h <;> omega
    obtain ⟨aOne,bOne,cOne,tLower,tUpper,rLower,rUpper⟩ :=
      seven_eight_maximum_forces_high111 (U j) (T j) (R j) (Q j) a b c
        uLower uUpper aBit bBit cBit tEmission rEmission qEmission maximum
    have room : j+1<W := by
      by_cases more : j+1<W
      · exact more
      · have terminal : W=j+1 := by omega
        have index : L-(j+1)=1 := by omega
        have aZero : a=0 := by
          change carry U (L-(j+1))=0
          rw [index]
          exact headLow
        omega
    let k := j+1
    let nextA := carry U (L-(k+1))
    let nextB := carry T (L-(k+1))
    let nextC := carry R (L-(k+1))
    have kL : k<L := by omega
    have nextABit : nextA≤1 := row_bit U L (L-(k+1)) hU (Nat.sub_le _ _)
    have nextBBit : nextB≤1 := row_bit T L (L-(k+1)) hT (Nat.sub_le _ _)
    have nextCBit : nextC≤1 := row_bit R L (L-(k+1)) hR (Nat.sub_le _ _)
    have nextULow : carry U k=0 := by
      have step := row_low U j
      change carry U k=(U j+carry U j)/10 at step
      rw [ul] at step
      have small : U j+1<10 := by omega
      exact step.trans (Nat.div_eq_of_lt small)
    have nextTLow : carry T k=1 := by
      have step := row_low T j
      change carry T k=(T j+carry T j)/10 at step
      rw [tl] at step
      omega
    have nextRLow : carry R k=1 := by
      have step := row_low R j
      change carry R k=(R j+carry R j)/10 at step
      rw [rl] at step
      omega
    have nextUHigh : (U k+nextA)/10=1 := by
      have step := row_high U L k hU kL
      change a=(U k+nextA)/10 at step
      rw [aOne] at step
      exact step.symm
    have nextTHigh : (T k+nextB)/10=1 := by
      have step := row_high T L k hT kL
      change b=(T k+nextB)/10 at step
      rw [bOne] at step
      exact step.symm
    have nextRHigh : (R k+nextC)/10=1 := by
      have step := row_high R L k hR kL
      change c=(R k+nextC)/10 at step
      rw [cOne] at step
      exact step.symm
    have nextTEmission : T k=U k%10+(U k+nextA)%10 := by
      have step := row_ng U L k hU kL hcU
      change T k=(U k+carry U k)%10+(U k+nextA)%10 at step
      simpa only [nextULow,Nat.add_zero] using step
    have nextREmission : R k=(T k+1)%10+(T k+nextB)%10 := by
      have step := row_ng T L k hT kL hcT
      change R k=(T k+carry T k)%10+(T k+nextB)%10 at step
      simpa only [nextTLow] using step
    have phase := (same_matched_ancestor_phase_step P U W j nextBase
      hP room hGrowP hPU (by omega) matched).2
    have smallNext : U k≤12 := by
      rcases phase with ⟨bNext,bound,_nextMatched,emission⟩ |
        ⟨_lower,emission⟩ | ⟨_upper,emission⟩
      · change U k=nextBase+bNext at emission
        omega
      · change U k+1=nextBase at emission
        omega
      · change U k=nextBase+10 at emission
        omega
    exact low011_high111_not_small (U k) (T k) (R k) nextA nextB nextC
      smallNext nextABit nextBBit nextCBit nextUHigh nextTHigh nextRHigh
      nextTEmission nextREmission
  refine ⟨previous,?_,?_⟩
  · intro seven nine
    exact impossible (Or.inl ⟨seven,nine⟩)
  · intro eight seventeen
    exact impossible (Or.inr ⟨eight,seventeen⟩)

#check same_matched_six_fifteen_current_six_excludes_positive_maxima
#print axioms same_matched_six_fifteen_current_six_excludes_positive_maxima

end P196.Research.OneEightLow111FifteenSixPositiveMaxima
