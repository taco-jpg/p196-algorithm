import OneEightLow111LowerReturn

namespace P196.Research.OneEightLow111FifteenNineRepeatLower
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111LowerReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- Candidate source. Native compilation and complete audit remain pending.
   The same initial base9/Q14 U15 branch is followed, with no earlier ancestor. -/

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

private theorem repeated_nine_scalar (u t r a b c : Nat)
    (_uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=0)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10)
    (qNine : r%10+(r+c)%10=9) :
    u=15 ∧ t=11 ∧ r=4 ∧ a=0 ∧ b=1 ∧ c=1 := by
  have uLower : 9≤u := by omega
  have tLower : 9≤t := by omega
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
  have tBound : t≤18 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  have rSmall : r<10 := by omega
  have rSumSmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rSumSmall] at qNine
  omega

def FifteenNineEntry (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 6 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0

def FifteenNineRepeatedFrame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 9 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=1 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=1

theorem same_fifteen_nine_repeat_frame
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9) :
    FifteenNineRepeatedFrame P U W L (i+1) := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  obtain ⟨inside,matched,u15,t11,r4,ul,tl,rl,uh,th,rh⟩ := entry
  change T i=11 at t11
  change R i=4 at r4
  change carry T i=1 at tl
  change carry R i=1 at rl
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have nextULow : carry U j=1 := by
    simpa only [u15,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [t11,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    simpa only [r4,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  have uHigh : (U j+a)/10=1 := by
    have eq := row_high U L j hU jL
    rw [uh] at eq
    exact eq.symm
  have tHigh : (T j+b)/10=1 := by
    have eq := row_high T L j hT jL
    rw [th] at eq
    exact eq.symm
  have rHigh : (R j+c)/10=0 := by
    have eq := row_high R L j hR jL
    rw [rh] at eq
    exact eq.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    simpa only [nextULow] using row_ng U L j hU jL hcU
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    simpa only [nextTLow] using row_ng T L j hT jL hcT
  have eq : R j%10+(R j+c)%10=9 := by
    have emission := row_ng R L j hR jL hcR
    rw [qRepeat,nextRLow,Nat.add_zero] at emission
    exact emission.symm
  obtain ⟨uj,tj,rj,aa,bb,cc⟩ := repeated_nine_scalar (U j) (T j) (R j) a b c
    (hU.2.2.1 j jL)
    (row_bit U L (L-(j+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(j+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(j+1)) hR (Nat.sub_le _ _))
    uHigh tHigh rHigh et er eq
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP jInside
    hGrowP hPU (by decide) matched).2
  have matchedNine : Matched P W j 9 := by
    rcases phase with ⟨base,_bound,next,emission⟩ | ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · change U j=6+base at emission
      have baseNine : base=9 := by omega
      simpa only [baseNine] using next
    · change U j+1=6 at emission
      omega
    · change U j=6+10 at emission
      omega
  exact ⟨jInside,matchedNine,uj,tj,rj,nextULow,nextTLow,nextRLow,aa,bb,cc⟩


theorem same_fifteen_nine_repeated_frame_lower_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (state : FifteenNineRepeatedFrame P U W L i) :
    i+1<W ∧ LowerMismatch P W (i+1) ∧ U (i+1)=8 ∧
      LowerHeadTenReturn P U W (i+1) := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  obtain ⟨inside,matched,u15,t11,r4,ul,tl,rl,uh,th,rh⟩ := state
  change T i=11 at t11
  change carry T i=1 at tl
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=1 := by
    simpa only [u15,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [t11,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have uHigh : (U j+a)/10=0 := by
    have eq := row_high U L j hU jL
    rw [uh] at eq
    exact eq.symm
  have tHigh : (T j+b)/10=1 := by
    have eq := row_high T L j hT jL
    rw [th] at eq
    exact eq.symm
  have rHigh : (R j+c)/10=1 := by
    have eq := row_high R L j hR jL
    rw [rh] at eq
    exact eq.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    simpa only [nextULow] using row_ng U L j hU jL hcU
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    simpa only [nextTLow] using row_ng T L j hT jL hcT
  have uAtMostNine : U j≤9 := by omega
  have notNine : U j≠9 := by
    intro nine
    have aZero : a=0 := by omega
    have tNine : T j=9 := by
      simpa only [nine,aZero,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b=1 := by omega
    have rZero : R j=0 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    omega
  have phase := (same_matched_ancestor_phase_step P U W i 9 hP jInside
    hGrowP hPU (by decide) matched).2
  have actualLower : LowerMismatch P W j ∧ U j=8 := by
    rcases phase with ⟨base,_bound,_next,emission⟩ | ⟨lower,emission⟩ | ⟨_upper,emission⟩
    · change U j=9+base at emission
      have nine : U j=9 := by omega
      exact False.elim (notNine nine)
    · change U j+1=9 at emission
      exact ⟨lower,by omega⟩
    · change U j=9+10 at emission
      omega
  have finite := same_lower_head_ten_finite_matched_return
    P U W j hP hGrowP hPU hP0 jInside actualLower.1
  exact ⟨jInside,actualLower.1,actualLower.2,finite⟩

theorem same_fifteen_nine_repeat_finite_lower_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9) :
    FifteenNineRepeatedFrame P U W L (i+1) ∧
      i+2<W ∧ LowerMismatch P W (i+2) ∧ U (i+2)=8 ∧
      LowerHeadTenReturn P U W (i+2) := by
  have frame := same_fifteen_nine_repeat_frame
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qRepeat
  have lower := same_fifteen_nine_repeated_frame_lower_exit
    P U W L (i+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT frame
  refine ⟨frame,?_⟩
  simpa only [Nat.add_assoc,Nat.reduceAdd] using lower

#check same_fifteen_nine_repeat_frame
#print axioms same_fifteen_nine_repeat_frame
#check same_fifteen_nine_repeated_frame_lower_exit
#print axioms same_fifteen_nine_repeated_frame_lower_exit
#check same_fifteen_nine_repeat_finite_lower_return
#print axioms same_fifteen_nine_repeat_finite_lower_return

end P196.Research.OneEightLow111FifteenNineRepeatLower
