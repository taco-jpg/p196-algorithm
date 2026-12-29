import HeadTenTransientReflectedCarries
import OneEightLow111FifteenNineRepeatLower

namespace P196.Research.OneEightLow111FifteenTenExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111FifteenNineRepeatLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   This excludes current Q10 in the broader SAME matched6/U15/low011 inlet.
   Current T/R and all reflected bits are derived, not assumed.
   The original26 consumer therefore needs no current-Q9 guard. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i≤N) : carry X i≤1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) :
    carry X (N-i)=(X i+carry X (N-(i+1)))/10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) (hc : carry X N=0) :
    nextColumns X N i=(X i+carry X i)%10+(X i+carry X (N-(i+1)))%10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i<W) (head : P 0=10) (different : P i≠10) :
    i+1<W := by
  by_cases room : i+1<W
  · exact room
  · have reflection := hP.2.2.2.1 i hi
    have index : W-1-i=0 := by omega
    rw [index,head] at reflection
    exact False.elim (different reflection)

private theorem current_ten_scalar (t r a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=15%10+(15+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : (r+1)%10+(r+c)%10=10) :
    t=11 ∧ r=4 ∧ a=1 ∧ b=1 ∧ c=1 := by
  have modA : (15+a)%10=5+a := by omega
  have tValue : t=10+a := by
    simp only [Nat.reduceMod,modA] at et
    omega
  have tDiv : (t+1)/10=1 := by omega
  have tbDiv : (t+b)/10=1 := by omega
  have l := Nat.mod_add_div (t+1) 10
  have h := Nat.mod_add_div (t+b) 10
  rw [tDiv] at l
  rw [tbDiv] at h
  have rValue : r=1+2*a+b := by omega
  have rSmall : r+1<10 := by omega
  have rcSmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
  omega

private theorem high111_at_most_sixteen (u t r a b c : Nat)
    (uBound : u≤16) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=1)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10) :
    u=16 ∧ a=1 := by
  have uLower : 9≤u := by omega
  have tLower : 9≤t := by omega
  have rLower : 9≤r := by omega
  have notNine : u≠9 := by
    intro nine
    have aOne : a=1 := by omega
    have tZero : t=0 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    omega
  have uAtLeastTen : 10≤u := by omega
  have uLowDiv : (u+1)/10=1 := by omega
  have leftU := Nat.mod_add_div (u+1) 10
  have rightU := Nat.mod_add_div (u+a) 10
  rw [uLowDiv] at leftU
  rw [uHigh] at rightU
  have tBalance : t+20=2*u+1+a := by omega
  have tBound : t≤14 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  omega

def FifteenLow011Entry (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 6 ∧ U i=15 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1

theorem same_matched_six_fifteen_current_ten_impossible
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenLow011Entry P U W L i)
    (qTen : nextColumns (nextColumns (nextColumns U L) L) L i=10) :
    False := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change Q i=10 at qTen
  change i<W ∧ Matched P W i 6 ∧ U i=15 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 at entry
  obtain ⟨inside,matched,uFifteen,ul,tl,rl⟩ := entry
  have iL : i<L := by omega
  have currentT : T i=15%10+(15+carry U (L-(i+1)))%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+carry U (L-(i+1)))%10 at step
    simpa only [uFifteen,ul,Nat.add_zero] using step
  have currentR : R i=(T i+1)%10+(T i+carry T (L-(i+1)))%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+carry T (L-(i+1)))%10 at step
    simpa only [tl] using step
  have currentQ : (R i+1)%10+(R i+carry R (L-(i+1)))%10=10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at step
    rw [qTen,rl] at step
    exact step.symm
  obtain ⟨tEleven,rFour,uh,th,rh⟩ := current_ten_scalar
    (T i) (R i) (carry U (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    (row_bit U L (L-(i+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(i+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(i+1)) hR (Nat.sub_le _ _))
    currentT currentR currentQ
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have jlU : carry U j=1 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [uFifteen,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [tEleven,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [rFour,rl,Nat.reduceAdd,Nat.reduceDiv] using step
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP jInside
    hGrowP hPU (by decide) matched).2
  change (∃ base,base≤9 ∧ Matched P W j base ∧ U j=6+base) ∨
    (LowerMismatch P W j ∧ U j+1=6) ∨
    (UpperMismatch P W j ∧ U j=6+10) at phase
  have phaseBound : U j≤16 ∧ (U j=16 → UpperMismatch P W j) := by
    rcases phase with ⟨base,bounded,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨upper,emission⟩
    · refine ⟨by omega,?_⟩
      intro impossible
      omega
    · refine ⟨by omega,?_⟩
      intro impossible
      omega
    · exact ⟨by omega,fun _ => upper⟩
  have uHigh : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change carry U (L-(i+1))=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have tHigh : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change carry T (L-(i+1))=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=1 := by
    have step := row_high R L j hR jL
    change carry R (L-(i+1))=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [jlU] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [jlT] using step
  obtain ⟨uSixteen,aOne⟩ := high111_at_most_sixteen (U j) (T j) (R j) a b c
    phaseBound.1
    (row_bit U L (L-(j+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(j+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(j+1)) hR (Nat.sub_le _ _))
    uHigh tHigh rHigh et er
  have upper := phaseBound.2 uSixteen
  have aZero : a=0 :=
    same_head_ten_upper_reflected_zero
      P U W L j hP hU hLW hGrowP hPU hP0 jInside upper
  omega

#check same_matched_six_fifteen_current_ten_impossible
#print axioms same_matched_six_fifteen_current_ten_impossible

end P196.Research.OneEightLow111FifteenTenExclusion
