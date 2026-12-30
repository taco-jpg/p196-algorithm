import OneEightLow111FourBaseTwoLowerOne
import OneEightLow111LowerReturn

namespace P196.Research.OneEightLow111FourBaseTwoMiddleReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111LowerReturn
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111FourLowerFiniteExit
open P196.Research.OneEightLow111FourBaseTwoLowerOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Q16/Q17 refine the SAME source244 Lower-U1 and both retained witnesses.
   Accepted LowerReturn supplies the later finish/base/run once.
   Q16 forces that existing finish to be the immediate successor.
   Q17 may traverse Lower-U9/T9/R18, with actual low-R and reflected-R bits.
   The matched endpoint has base0..4 and its exact carried row correlations.
   No Q13 low110 entry, extra ancestor, future premise, or Q18 claim is used. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N-i) = (X i+carry X (N-(i+1)))/10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) (hc : carry X N=0) :
    nextColumns X N i=(X i+carry X i)%10+
      (X i+carry X (N-(i+1)))%10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (inside : i<W) (head : P 0=10) (other : P i≠10) :
    i+1<W := by
  by_cases room : i+1<W
  · exact room
  · have terminal : W=i+1 := by omega
    have reflection := hP.2.2.2.1 i inside
    have index : W-1-i=0 := by omega
    rw [index,head] at reflection
    exact False.elim (other reflection)

private theorem inside_extended (W L s : Nat)
    (width : L=W+1) (inside : s<W) : s<L := by omega

private theorem inside_of_room (k W : Nat) (room : k+1<W) : k<W := by omega

private theorem offset_after_start (k d : Nat) : k<k+1+d := by omega

private theorem previous_before_finish (s finish : Nat)
    (nextInside : s+1≤finish) : s<finish := by omega

private theorem interval_reconstruction (start s : Nat)
    (after : start≤s) : start+(s-start)=s := by omega

private theorem middle_reflected_bits (a b c q : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (form : q=12+4*a+2*b+c) (middle : q=16 ∨ q=17) :
    a=1 ∧ b=0 ∧ (q=16 → c=0) ∧ (q=17 → c=1) := by omega

private theorem return_immediate_or_later (k finish : Nat) (after : k<finish) :
    finish=k+1 ∨ k+1<finish := by omega

private theorem successor_is_later (k s : Nat) (after : k<s) :
    k+1<s+1 := by omega

private theorem retained_predecessor (k finish : Nat) (after : k<finish) :
    k≤finish-1 ∧ finish-1<finish ∧ (finish-1)+1=finish := by omega

private theorem small_actual_p_not_head (p base : Nat)
    (value : p=base) (bounded : base≤4) : p≠10 := by omega

private theorem lower_nine_zerozero_scalar (rho t r q x y z d : Nat)
    (rhoBit : rho≤1) (xBit : x≤1) (yBit : y≤1) (zBit : z≤1)
    (uHigh : (9+x)/10=1) (tHigh : (t+y)/10=0)
    (rHigh : (r+z)/10=d)
    (tRow : t=9%10+(9+x)%10)
    (rRow : r=t%10+(t+y)%10)
    (qRow : q=(r+rho)%10+(r+z)%10) :
    t=9 ∧ r=18 ∧ q=16+rho+z ∧ x=1 ∧ y=0 ∧ d=1 ∧
      (r+rho)/10=1 := by
  have xOne : x=1 := by omega
  have tNine : t=9 := by omega
  have yZero : y=0 := by omega
  have rEighteen : r=18 := by omega
  have dOne : d=1 := by omega
  have qForm : q=16+rho+z := by omega
  have rDiv : (r+rho)/10=1 := by omega
  exact ⟨tNine,rEighteen,qForm,xOne,yZero,dOne,rDiv⟩

private theorem matched_zerozero_scalar (base u t r rho x y z d : Nat)
    (baseBound : base≤8) (emission : u=base+10)
    (rhoBit : rho≤1) (xBit : x≤1) (yBit : y≤1) (zBit : z≤1)
    (_uHigh : (u+x)/10=1) (tHigh : (t+y)/10=0)
    (rHigh : (r+z)/10=d)
    (tRow : t=u%10+(u+x)%10) (rRow : r=t%10+(t+y)%10) :
    base≤4 ∧ t=2*base+x ∧ r=4*base+2*x+y ∧ t+y<10 ∧
      u/10=1 ∧ t/10=0 ∧ (r+rho)/10≤1 ∧
      (d=0 → base≤2 ∧ r+z<10) ∧ (d=1 → 2≤base) := by
  have tForm : t=2*base+x := by omega
  have tSmall : t+y<10 := by omega
  have rForm : r=4*base+2*x+y := by omega
  have smallBase : base≤4 := by omega
  have uDiv : u/10=1 := by omega
  have tDiv : t/10=0 := by omega
  have rDiv : (r+rho)/10≤1 := by omega
  have zero : d=0 → base≤2 ∧ r+z<10 := by intro isZero; omega
  have one : d=1 → 2≤base := by intro isOne; omega
  exact ⟨smallBase,tForm,rForm,tSmall,uDiv,tDiv,rDiv,zero,one⟩

private theorem zero_endpoint_q (rho r q z out : Nat)
    (rhoZero : rho=0) (small : r+z<10)
    (qRow : q=(r+rho)%10+(r+z)%10) (outRow : out=(r+rho)/10) :
    q=2*r+z ∧ out=0 := by omega

def MiddleZeroZeroFrame
    (U : Nat → Nat) (L k s : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  carry U s=0 ∧ carry T s=0 ∧
    carry U (L-s)=1 ∧ carry T (L-s)=0 ∧
    ((s=k+1 ∧ carry R s=0) ∨ (k+1<s ∧ carry R s=1))

def MiddleLowerNineRow (U : Nat → Nat) (L s : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let rho := carry R s
  let x := carry U (L-(s+1))
  let y := carry T (L-(s+1))
  let z := carry R (L-(s+1))
  U s=9 ∧ T s=9 ∧ R s=18 ∧ Q s=16+rho+z ∧
    carry U s=0 ∧ carry T s=0 ∧ rho≤1 ∧
    carry U (L-s)=1 ∧ carry T (L-s)=0 ∧ carry R (L-s)=1 ∧
    x=1 ∧ y=0 ∧ z≤1 ∧
    carry U (s+1)=0 ∧ carry T (s+1)=0 ∧ carry R (s+1)=1

def MiddleMatchedReturnEndpoint
    (P U : Nat → Nat) (W L k finish base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let rho := carry R finish
  let d := carry R (L-finish)
  let x := carry U (L-(finish+1))
  let y := carry T (L-(finish+1))
  let z := carry R (L-(finish+1))
  finish+1<W ∧ base≤4 ∧ Matched P W finish base ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧ U finish=base+10 ∧
    MiddleZeroZeroFrame U L k finish ∧
    rho≤1 ∧ d≤1 ∧ x≤1 ∧ y≤1 ∧ z≤1 ∧
    T finish=2*base+x ∧ R finish=4*base+2*x+y ∧ T finish+y<10 ∧
    Q finish=(R finish+rho)%10+(R finish+z)%10 ∧
    (R finish+z)/10=d ∧
    carry U (finish+1)=1 ∧ carry T (finish+1)=0 ∧
    carry R (finish+1)=(R finish+rho)/10 ∧ (R finish+rho)/10≤1 ∧
    (d=0 → base≤2 ∧ R finish+z<10) ∧ (d=1 → 2≤base)

def MiddleImmediateSixteenReturn
    (U : Nat → Nat) (L k finish base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let z := carry R (L-(finish+1))
  finish=k+1 ∧ base≤2 ∧ carry R finish=0 ∧ carry R (L-finish)=0 ∧
    Q finish=2*R finish+z ∧ carry R (finish+1)=0

def MiddleSeventeenEndpointTiming
    (U : Nat → Nat) (L k finish base : Nat) : Prop :=
  let R := nextColumns (nextColumns U L) L
  (finish=k+1 ∧ carry R finish=0 ∧ carry R (L-finish)=1 ∧ 2≤base) ∨
    (k+1<finish ∧ carry R finish=1)

def LowerOneMiddleFiniteReturn
    (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish base,k<finish ∧ finish<W ∧ base≤8 ∧
    Matched P W finish base ∧ U finish=base+10 ∧
    (∀ s,k≤s → s<finish →
      LowerMismatch P W s ∧ (k<s → U s=9)) ∧
    (∀ s,k<s → s≤finish → MiddleZeroZeroFrame U L k s) ∧
    (∀ s,k<s → s<finish → MiddleLowerNineRow U L s) ∧
    MiddleMatchedReturnEndpoint P U W L k finish base ∧
    (Q k=16 → MiddleImmediateSixteenReturn U L k finish base) ∧
    (Q k=17 → MiddleSeventeenEndpointTiming U L k finish base)

def LowerFourFirstMatchedExitWithBaseTwoMiddle
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish,start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → LowerFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧
    LowerFourMatchedExit P U W L finish ∧
    (U (finish+1)=12 →
      BaseTwoLowerOneSupport P U W L (finish+1) ∧
      ((nextColumns (nextColumns (nextColumns U L) L) L ((finish+1)+1)=16 ∨
        nextColumns (nextColumns (nextColumns U L) L) L ((finish+1)+1)=17) →
        LowerOneMiddleFiniteReturn P U W L ((finish+1)+1)))

private theorem lower_nine_zerozero_step
    (U : Nat → Nat) (L k s : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (inside : s<L) (after : k<s)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : MiddleZeroZeroFrame U L k s) (uNine : U s=9) :
    MiddleLowerNineRow U L s ∧ MiddleZeroZeroFrame U L k (s+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let rho := carry R s
  let d := carry R (L-s)
  let x := carry U (L-(s+1))
  let y := carry T (L-(s+1))
  let z := carry R (L-(s+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨uLow,tLow,uHigh,tHigh,_profile⟩ := frame
  have rhoBit : rho≤1 := row_bit R L s hR (Nat.le_of_lt inside)
  have xBit : x≤1 := row_bit U L (L-(s+1)) hU (Nat.sub_le _ _)
  have yBit : y≤1 := row_bit T L (L-(s+1)) hT (Nat.sub_le _ _)
  have zBit : z≤1 := row_bit R L (L-(s+1)) hR (Nat.sub_le _ _)
  have highU : (9+x)/10=1 := by
    have step := row_high U L s hU inside
    rw [uHigh,uNine] at step
    exact step.symm
  have highT : (T s+y)/10=0 :=
    (row_high T L s hT inside).symm.trans tHigh
  have highR : (R s+z)/10=d := (row_high R L s hR inside).symm
  have tRow : T s=9%10+(9+x)%10 := by
    simpa only [uLow,uNine,Nat.add_zero] using row_ng U L s hU inside hcU
  have rRow : R s=T s%10+(T s+y)%10 := by
    simpa only [tLow,Nat.add_zero] using row_ng T L s hT inside hcT
  have qRow : Q s=(R s+rho)%10+(R s+z)%10 :=
    row_ng R L s hR inside hcR
  obtain ⟨tNine,rEighteen,qForm,xOne,yZero,dOne,rDiv⟩ :=
    lower_nine_zerozero_scalar rho (T s) (R s) (Q s) x y z d
      rhoBit xBit yBit zBit highU highT highR tRow rRow qRow
  have nextU : carry U (s+1)=0 := by
    simpa only [uNine,uLow,Nat.add_zero,Nat.reduceDiv] using row_low U s
  have nextT : carry T (s+1)=0 := by
    simpa only [tNine,tLow,Nat.add_zero,Nat.reduceDiv] using row_low T s
  have nextR : carry R (s+1)=1 := (row_low R s).trans rDiv
  have later : k+1<s+1 := successor_is_later k s after
  exact ⟨⟨uNine,tNine,rEighteen,qForm,uLow,tLow,rhoBit,uHigh,tHigh,dOne,
    xOne,yZero,zBit,nextU,nextT,nextR⟩,
    ⟨nextU,nextT,xOne,yZero,Or.inr ⟨later,nextR⟩⟩⟩

private theorem retained_lower_endpoint_ports
    (P U : Nat → Nat) (W k finish base : Nat)
    (hP : Admissible W P) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s)
    (after : k<finish) (before : finish<W)
    (matched : Matched P W finish base)
    (run : ∀ s,k≤s → s<finish →
      LowerMismatch P W s ∧ (k<s → U s=9)) :
    P finish=base ∧ carry P (finish+1)=0 ∧ carry P (W-finish)=0 := by
  obtain ⟨fromStart,previousBefore,previousIndex⟩ := retained_predecessor k finish after
  have previousLower := (run (finish-1) fromStart previousBefore).1
  have previousRoom : (finish-1)+1<W := by
    simpa only [previousIndex] using before
  have previousCut := (same_lower_ancestor_phase_step P U W (finish-1)
    hP previousRoom hGrowP hPU previousLower).1
  have back : carry P (W-finish)=0 := by
    simpa only [previousIndex] using previousCut
  have value : P finish=base := by
    have matchedValue := matched.1
    rw [back] at matchedValue
    simpa only [Nat.mul_zero,Nat.add_zero] using matchedValue
  have low : carry P (finish+1)=0 := matched.2.trans back
  exact ⟨value,low,back⟩

private theorem matched_zerozero_endpoint
    (P U : Nat → Nat) (W L k s base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (inside : s<W) (baseBound : base≤8)
    (matched : Matched P W s base) (emission : U s=base+10)
    (pValue : P s=base) (pLow : carry P (s+1)=0) (pBack : carry P (W-s)=0)
    (frame : MiddleZeroZeroFrame U L k s) :
    MiddleMatchedReturnEndpoint P U W L k s base := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let rho := carry R s
  let d := carry R (L-s)
  let x := carry U (L-(s+1))
  let y := carry T (L-(s+1))
  let z := carry R (L-(s+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨uLow,tLow,uHigh,tHigh,profile⟩ := frame
  have sL : s<L := inside_extended W L s hLW inside
  have rhoBit : rho≤1 := row_bit R L s hR (Nat.le_of_lt sL)
  have dBit : d≤1 := row_bit R L (L-s) hR (Nat.sub_le _ _)
  have xBit : x≤1 := row_bit U L (L-(s+1)) hU (Nat.sub_le _ _)
  have yBit : y≤1 := row_bit T L (L-(s+1)) hT (Nat.sub_le _ _)
  have zBit : z≤1 := row_bit R L (L-(s+1)) hR (Nat.sub_le _ _)
  have highU : (U s+x)/10=1 :=
    (row_high U L s hU sL).symm.trans uHigh
  have highT : (T s+y)/10=0 :=
    (row_high T L s hT sL).symm.trans tHigh
  have highR : (R s+z)/10=d := (row_high R L s hR sL).symm
  have tRow : T s=U s%10+(U s+x)%10 := by
    simpa only [uLow,Nat.add_zero] using row_ng U L s hU sL hcU
  have rRow : R s=T s%10+(T s+y)%10 := by
    simpa only [tLow,Nat.add_zero] using row_ng T L s hT sL hcT
  have qRow : Q s=(R s+rho)%10+(R s+z)%10 := row_ng R L s hR sL hcR
  obtain ⟨smallBase,tForm,rForm,tSmall,uDiv,tDiv,rDiv,zero,one⟩ :=
    matched_zerozero_scalar base (U s) (T s) (R s) rho x y z d
      baseBound emission rhoBit xBit yBit zBit highU highT highR tRow rRow
  have nonhead : P s≠10 := small_actual_p_not_head (P s) base pValue smallBase
  have room : s+1<W := room_after_nonhead P W s hP inside hP0 nonhead
  have nextU : carry U (s+1)=1 := by
    simpa only [uLow,Nat.add_zero,uDiv] using row_low U s
  have nextT : carry T (s+1)=0 := by
    simpa only [tLow,Nat.add_zero,tDiv] using row_low T s
  have nextR : carry R (s+1)=(R s+rho)/10 := row_low R s
  exact ⟨room,smallBase,matched,pValue,pLow,pBack,emission,
    ⟨uLow,tLow,uHigh,tHigh,profile⟩,rhoBit,dBit,xBit,yBit,zBit,tForm,rForm,tSmall,
    qRow,highR,nextU,nextT,nextR,rDiv,zero,one⟩

private theorem middle_endpoint_zero_values
    (P U : Nat → Nat) (W L k finish base : Nat)
    (endpoint : MiddleMatchedReturnEndpoint P U W L k finish base)
    (lowZero : carry (nextColumns (nextColumns U L) L) finish=0)
    (highZero : carry (nextColumns (nextColumns U L) L) (L-finish)=0) :
    base≤2 ∧
      nextColumns (nextColumns (nextColumns U L) L) L finish=
        2*nextColumns (nextColumns U L) L finish+
          carry (nextColumns (nextColumns U L) L) (L-(finish+1)) ∧
      carry (nextColumns (nextColumns U L) L) (finish+1)=0 := by
  let R := nextColumns (nextColumns U L) L
  let Q := nextColumns R L
  let z := carry R (L-(finish+1))
  obtain ⟨_room,_smallBase,_matched,_pValue,_pLow,_pBack,_emission,_frame,
    _rhoBit,_dBit,_xBit,_yBit,_zBit,_tForm,_rForm,_tSmall,qRow,_highR,
    _nextU,_nextT,nextR,_rDiv,zero,_one⟩ := endpoint
  obtain ⟨baseTwo,rSmall⟩ := zero highZero
  obtain ⟨qForm,rOut⟩ :=
    zero_endpoint_q (carry R finish) (R finish) (Q finish) z (carry R (finish+1))
      lowZero rSmall qRow nextR
  exact ⟨baseTwo,qForm,rOut⟩

private theorem middle_endpoint_high_one
    (P U : Nat → Nat) (W L k finish base : Nat)
    (endpoint : MiddleMatchedReturnEndpoint P U W L k finish base)
    (highOne : carry (nextColumns (nextColumns U L) L) (L-finish)=1) :
    2≤base := by
  obtain ⟨_room,_smallBase,_matched,_pValue,_pLow,_pBack,_emission,_frame,
    _rhoBit,_dBit,_xBit,_yBit,_zBit,_tForm,_rForm,_tSmall,_qRow,_highR,
    _nextU,_nextT,_nextR,_rDiv,_zero,one⟩ := endpoint
  exact one highOne

theorem same_base_two_lower_one_sixteen_seventeen_return
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : BaseTwoLowerOneSupport P U W L j) :
    BaseTwoLowerOneSupport P U W L j ∧
      ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=16 ∨
        nextColumns (nextColumns (nextColumns U L) L) L (j+1)=17) →
        LowerOneMiddleFiniteReturn P U W L (j+1)) := by
  refine ⟨state,?_⟩
  intro middle
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let k := j+1
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  obtain ⟨room,lower,_uOne,_uLow,_tLow,_rLow,_uHigh,_tHigh,_rHigh,
    nextU,nextT,nextR,aBit,bBit,cBit,_tForm,_rForm,qForm,_branches,_zeroFuture⟩ := state
  have qMiddle : Q k=16 ∨ Q k=17 := middle
  obtain ⟨aOne,bZero,cZero,cOne⟩ :=
    middle_reflected_bits a b c (Q k) aBit bBit cBit qForm qMiddle
  have firstFrame : MiddleZeroZeroFrame U L k (k+1) :=
    ⟨nextU,nextT,aOne,bZero,Or.inl ⟨rfl,nextR⟩⟩
  have inside : k<W := inside_of_room k W room
  obtain ⟨finish,base,after,before,baseBound,matched,emission,run⟩ :=
    same_lower_head_ten_finite_matched_return P U W k
      hP hGrowP hPU hP0 inside lower
  have through :
      ∀ d,k+1+d≤finish → MiddleZeroZeroFrame U L k (k+1+d) := by
    intro d
    induction d with
    | zero =>
      intro _bounded
      simpa only [Nat.add_zero] using firstFrame
    | succ d ih =>
      intro bounded
      change (k+1+d)+1≤finish at bounded
      have currentBefore : k+1+d<finish :=
        previous_before_finish (k+1+d) finish bounded
      have currentAfter : k<k+1+d := offset_after_start k d
      have currentFrame := ih (Nat.le_of_lt currentBefore)
      have currentNine := (run (k+1+d) (Nat.le_of_lt currentAfter) currentBefore).2 currentAfter
      have currentInside : k+1+d<L :=
        inside_extended W L (k+1+d) hLW (Nat.lt_trans currentBefore before)
      have advanced := lower_nine_zerozero_step U L k (k+1+d)
        hU hT hR currentInside currentAfter hcU hcT hcR currentFrame currentNine
      exact advanced.2
  have allFrames :
      ∀ s,k<s → s≤finish → MiddleZeroZeroFrame U L k s := by
    intro s afterStart beforeFinish
    have reconstructed : k+1+(s-(k+1))=s :=
      interval_reconstruction (k+1) s (Nat.succ_le_of_lt afterStart)
    have offsetBound : k+1+(s-(k+1))≤finish := by
      simpa only [reconstructed] using beforeFinish
    have retained := through (s-(k+1)) offsetBound
    simpa only [reconstructed] using retained
  have allRows : ∀ s,k<s → s<finish → MiddleLowerNineRow U L s := by
    intro s afterStart beforeFinish
    have currentFrame := allFrames s afterStart (Nat.le_of_lt beforeFinish)
    have currentNine := (run s (Nat.le_of_lt afterStart) beforeFinish).2 afterStart
    have currentInside : s<L :=
      inside_extended W L s hLW (Nat.lt_trans beforeFinish before)
    exact (lower_nine_zerozero_step U L k s
      hU hT hR currentInside afterStart hcU hcT hcR currentFrame currentNine).1
  obtain ⟨pValue,pLow,pBack⟩ := retained_lower_endpoint_ports P U W k finish base
    hP hGrowP hPU after before matched run
  have endpoint := matched_zerozero_endpoint P U W L k finish base
    hP hU hT hR hLW hP0 hcU hcT hcR before baseBound matched emission
      pValue pLow pBack (allFrames finish after (Nat.le_refl _))
  have atSixteen : Q k=16 → MiddleImmediateSixteenReturn U L k finish base := by
    intro qSixteen
    have immediate : finish=k+1 := by
      rcases return_immediate_or_later k finish after with immediate | later
      · exact immediate
      · obtain ⟨_uNine,_tNine,_rEighteen,_qForm,_ul,_tl,_rhoBit,_uh,_th,rHighOne,
          _xOne,_yZero,_zBit,_nextU,_nextT,_nextR⟩ :=
            allRows (k+1) (Nat.lt_succ_self k) later
        have rHighZero : carry R (L-(k+1))=0 := cZero qSixteen
        have impossible : (1:Nat)=0 := rHighOne.symm.trans rHighZero
        contradiction
    have lowZero : carry R finish=0 := by
      simpa only [immediate] using nextR
    have highZero : carry R (L-finish)=0 := by
      simpa only [immediate] using (cZero qSixteen)
    obtain ⟨smallBase,qReturn,rOut⟩ := middle_endpoint_zero_values P U W L k finish base
      endpoint lowZero highZero
    exact ⟨immediate,smallBase,lowZero,highZero,qReturn,rOut⟩
  have atSeventeen : Q k=17 → MiddleSeventeenEndpointTiming U L k finish base := by
    intro qSeventeen
    obtain ⟨_ul,_tl,_uh,_th,profile⟩ := allFrames finish after (Nat.le_refl _)
    rcases profile with immediate | later
    · obtain ⟨sameIndex,lowZero⟩ := immediate
      have highOne : carry R (L-finish)=1 := by
        simpa only [sameIndex] using (cOne qSeventeen)
      have lowerBase := middle_endpoint_high_one P U W L k finish base endpoint highOne
      exact Or.inl ⟨sameIndex,lowZero,highOne,lowerBase⟩
    · exact Or.inr later
  exact ⟨finish,base,after,before,baseBound,matched,emission,run,
    allFrames,allRows,endpoint,atSixteen,atSeventeen⟩

theorem same_small_low110_four_six_eleven_base_two_middle_refinement
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)  :
    ((SmallLow110NextSupport P U W L i ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
        U (i+1)=6 →
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
        LowerFourFirstMatchedExit P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwo P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoMiddle P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_base_two_refinement P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,atBaseTwo⟩ :=
    previous.2 qFour uSix qEleven
  refine ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩
  intro uTwelve
  exact same_base_two_lower_one_sixteen_seventeen_return P U W L (finish+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR (atBaseTwo uTwelve)

#check same_base_two_lower_one_sixteen_seventeen_return
#print axioms same_base_two_lower_one_sixteen_seventeen_return
#check same_small_low110_four_six_eleven_base_two_middle_refinement
#print axioms same_small_low110_four_six_eleven_base_two_middle_refinement

end P196.Research.OneEightLow111FourBaseTwoMiddleReturn
