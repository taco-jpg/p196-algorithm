import HeadTenTransientReflectedCarries
import OneEightLow111FifteenNineRepeatLower

namespace P196.Research.OneEightLow111FifteenFifteenSmallReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111FifteenNineRepeatLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   At the SAME matched-six U15/T11/R4 inlet, next Q15 gives Upper/U16.
   The accepted head-ten first-exit witness is refined by actual row transport.
   A first matched base5 is followed by Lower/U4; the accepted lower first-match
   then has base2/3/4. The other upper exits already have base2/3/4.
   No new finite-descent existence proof or fixed reflected-bit premise is used. -/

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

private theorem fifteen_scalar (u t r a b c : Nat)
    (_uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=0)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10)
    (qFifteen : r%10+(r+c)%10=15) :
    u=16 ∧ t=13 ∧ r=7 ∧ a=0 ∧ b=0 ∧ c=1 := by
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
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rSumSmall] at qFifteen
  omega

private theorem low110_high001_small (u t r a b c : Nat)
    (uBound : u≤8) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=0) (tHigh : (t+b)/10=0)
    (rHigh : (r+c)/10=1)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    1≤u ∧ u≤4 ∧
      (u=4 → t=9 ∧ r=9 ∧ a=0 ∧ b=0 ∧ c=1) := by
  have uSmall : u+1<10 := by omega
  have uaSmall : u+a<10 := by omega
  have tValue : t=2*u+1+a := by
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
    omega
  have upper : u≤4 := by omega
  have positive : 1≤u := by
    by_cases zero : u=0
    · have tSmall : t+1<10 := by omega
      have tbSmall : t+b<10 := by omega
      rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
      omega
    · omega
  refine ⟨positive,upper,?_⟩
  intro four
  have aZero : a=0 := by omega
  have tNine : t=9 := by omega
  have bZero : b=0 := by omega
  have rNine : r=9 := by
    simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
  have cOne : c=1 := by omega
  exact ⟨tNine,rNine,aZero,bZero,cOne⟩

private theorem low010_high101_small (u t r a b c : Nat)
    (uLower : 10≤u) (uUpper : u≤18)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (tHigh : (t+b)/10=0) (rHigh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    12≤u ∧ u≤14 := by
  have uDiv : u/10=1 := by omega
  have uaDiv : (u+a)/10=1 := by omega
  have lowMod := Nat.mod_add_div u 10
  have highMod := Nat.mod_add_div (u+a) 10
  rw [uDiv] at lowMod
  rw [uaDiv] at highMod
  have tValue : t+20=2*u+a := by omega
  have upper : u≤14 := by omega
  have lower : 12≤u := by
    by_cases small : u≤11
    · have tSmall : t+1<10 := by omega
      have tbSmall : t+b<10 := by omega
      rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
      omega
    · omega
  exact ⟨lower,upper⟩

def UpperOneFrame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ UpperMismatch P W i ∧
    carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=1

def LowerOneFrame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ LowerMismatch P W i ∧
    carry U (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=1

def UpperOneExitPorts (U : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 ∧
    T j=(U j+1)%10+(U j+carry U (L-(j+1)))%10 ∧
    R j=(T j+1)%10+(T j+carry T (L-(j+1)))%10 ∧
    Q j=R j%10+(R j+carry R (L-(j+1)))%10 ∧
    (U j=4 → T j=9 ∧ R j=9 ∧ Q j=9 ∧
      carry U (L-(j+1))=0 ∧ carry T (L-(j+1))=0 ∧
      carry R (L-(j+1))=1)

def LowerOneExitPorts (U : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 ∧
    T j=U j%10+(U j+carry U (L-(j+1)))%10 ∧
    R j=(T j+1)%10+(T j+carry T (L-(j+1)))%10 ∧
    Q j=R j%10+(R j+carry R (L-(j+1)))%10

def UpperOneReturnAt (P U : Nat → Nat) (W L k exitIndex exitBase : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  k≤exitIndex ∧ exitIndex+1<W ∧ 1≤exitBase ∧ exitBase≤9 ∧
    Matched P W (exitIndex+1) exitBase ∧ UpperMismatch P W exitIndex ∧
    U (exitIndex+1)+1=exitBase ∧
    (∀ s,k≤s → s≤exitIndex → HeadTenTransient P W s) ∧
    (∀ s,k≤s → s<exitIndex → HeadTenTransientStep P U W s) ∧
    (∀ s,k≤s → s≤exitIndex → UpperOneFrame P U W L s) ∧
    (∀ s,k<s → s≤exitIndex → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    UpperOneExitPorts U L (exitIndex+1) ∧ exitIndex+2<W

def LowerOneReturnAt (P U : Nat → Nat) (W L k exitIndex exitBase : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  k<exitIndex ∧ exitIndex<W ∧ exitBase≤8 ∧
    Matched P W exitIndex exitBase ∧ U exitIndex=exitBase+10 ∧
    (∀ s,k≤s → s<exitIndex →
      LowerMismatch P W s ∧ (k<s → U s=9)) ∧
    (∀ s,k≤s → s<exitIndex → LowerOneFrame P U W L s) ∧
    (∀ s,k<s → s<exitIndex → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    LowerOneExitPorts U L exitIndex ∧ exitIndex+1<W

def FifteenFifteenSmallReturn (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  UpperOneFrame P U W L (i+1) ∧
    U (i+1)=16 ∧ T (i+1)=13 ∧ R (i+1)=7 ∧ Q (i+1)=15 ∧
    ∃ upperExit upperBase,
      UpperOneReturnAt P U W L (i+1) upperExit upperBase ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ LowerOneFrame P U W L (upperExit+2) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          LowerOneReturnAt P U W L (upperExit+2) lowerExit lowerBase))

private theorem fifteen_fifteen_upper
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qFifteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=15) :
    UpperOneFrame P U W L (i+1) ∧
      U (i+1)=16 ∧ nextColumns U L (i+1)=13 ∧
      nextColumns (nextColumns U L) L (i+1)=7 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=15 := by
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
  change Q j=15 at qFifteen
  change i<W ∧ Matched P W i 6 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0 at entry
  obtain ⟨inside,matched,u15,t11,r4,ul,tl,rl,uh,th,rh⟩ := entry
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have jlU : carry U j=1 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [u15,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [t11,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [r4,rl,Nat.reduceAdd,Nat.reduceDiv] using step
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
  have rHigh : (R j+c)/10=0 := by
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
  have eq : R j%10+(R j+c)%10=15 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    rw [qFifteen,jlR,Nat.add_zero] at step
    exact step.symm
  obtain ⟨uj,tj,rj,aa,bb,cc⟩ := fifteen_scalar (U j) (T j) (R j) a b c
    (hU.2.2.1 j jL)
    (row_bit U L (L-(j+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(j+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(j+1)) hR (Nat.sub_le _ _))
    uHigh tHigh rHigh et er eq
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP jInside
    hGrowP hPU (by decide) matched).2
  change (∃ base,base≤9 ∧ Matched P W j base ∧ U j=6+base) ∨
    (LowerMismatch P W j ∧ U j+1=6) ∨
    (UpperMismatch P W j ∧ U j=6+10) at phase
  have upper : UpperMismatch P W j := by
    rcases phase with ⟨base,bounded,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨atUpper,_emission⟩
    · omega
    · omega
    · exact atUpper
  have afterU : carry U (j+1)=1 := by
    have step := row_low U j
    simpa only [uj,jlU,Nat.reduceAdd,Nat.reduceDiv] using step
  have afterT : carry T (j+1)=1 := by
    have step := row_low T j
    simpa only [tj,jlT,Nat.reduceAdd,Nat.reduceDiv] using step
  have afterR : carry R (j+1)=0 := by
    have step := row_low R j
    simpa only [rj,jlR,Nat.reduceAdd,Nat.reduceDiv] using step
  exact ⟨⟨jInside,upper,afterU,afterT,afterR,aa,bb,cc⟩,uj,tj,rj,qFifteen⟩

private theorem upper_one_continued_row
    (P U : Nat → Nat) (W L i : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : UpperOneFrame P U W L i)
    (nextInside : i+1<W) (nextPhase : UpperMismatch P W (i+1))
    (nextNine : U (i+1)=9) :
    UpperOneFrame P U W L (i+1) ∧ U (i+1)=9 ∧
      nextColumns U L (i+1)=9 ∧
      nextColumns (nextColumns U L) L (i+1)=9 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 := by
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
  change j<W at nextInside
  change UpperMismatch P W j at nextPhase
  change U j=9 at nextNine
  change i<W ∧ UpperMismatch P W i ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 at frame
  obtain ⟨_inside,_phase,ul,tl,rl,uh,th,rh⟩ := frame
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have aZero : a=0 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    rw [uh,nextNine] at step
    omega
  have tNine : T j=9 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [nextNine,ul,aZero,Nat.reduceAdd,Nat.reduceMod] using step
  have bZero : b=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th,tNine] at step
    omega
  have rNine : R j=9 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tNine,tl,bZero,Nat.reduceAdd,Nat.reduceMod] using step
  have cOne : c=1 := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+c)/10 at step
    rw [rh,rNine] at step
    omega
  have qNine : Q j=9 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rNine,rl,cOne,Nat.reduceAdd,Nat.reduceMod] using step
  have afterU : carry U (j+1)=1 := by
    simpa only [nextNine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
  have afterT : carry T (j+1)=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
  have afterR : carry R (j+1)=0 := by
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
  exact ⟨⟨nextInside,nextPhase,afterU,afterT,afterR,aZero,bZero,cOne⟩,
    nextNine,tNine,rNine,qNine⟩

private theorem lower_one_continued_row
    (P U : Nat → Nat) (W L i : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : LowerOneFrame P U W L i)
    (nextInside : i+1<W) (nextPhase : LowerMismatch P W (i+1))
    (nextNine : U (i+1)=9) :
    LowerOneFrame P U W L (i+1) ∧ U (i+1)=9 ∧
      nextColumns U L (i+1)=9 ∧
      nextColumns (nextColumns U L) L (i+1)=9 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 := by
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
  change j<W at nextInside
  change LowerMismatch P W j at nextPhase
  change U j=9 at nextNine
  change i<W ∧ LowerMismatch P W i ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 at frame
  obtain ⟨_inside,_phase,ul,tl,rl,uh,th,rh⟩ := frame
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have aOne : a=1 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    rw [uh,nextNine] at step
    omega
  have tNine : T j=9 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [nextNine,ul,aOne,Nat.reduceAdd,Nat.reduceMod] using step
  have bZero : b=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th,tNine] at step
    omega
  have rNine : R j=9 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tNine,tl,bZero,Nat.reduceAdd,Nat.reduceMod] using step
  have cOne : c=1 := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+c)/10 at step
    rw [rh,rNine] at step
    omega
  have qNine : Q j=9 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rNine,rl,cOne,Nat.reduceAdd,Nat.reduceMod] using step
  have afterU : carry U (j+1)=0 := by
    simpa only [nextNine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
  have afterT : carry T (j+1)=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
  have afterR : carry R (j+1)=0 := by
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
  exact ⟨⟨nextInside,nextPhase,afterU,afterT,afterR,aOne,bZero,cOne⟩,
    nextNine,tNine,rNine,qNine⟩

private theorem upper_transient_edge
    (P U : Nat → Nat) (W i : Nat)
    (upper : UpperMismatch P W i)
    (edge : HeadTenTransientStep P U W i) :
    UpperMismatch P W (i+1) ∧ U (i+1)=9 := by
  have noLower : ¬LowerMismatch P W i := by
    intro lower
    have a := upper.2.1
    have b := lower.2.1
    omega
  have noZero : ¬Matched P W i 0 := by
    intro zero
    have a := upper.2.1
    have b := upper.2.2
    have equal := zero.2
    omega
  rcases edge with ⟨lower,_,_⟩ | ⟨lower,_,_⟩ |
    ⟨zero,_,_⟩ | ⟨zero,_,_⟩ | ⟨_,next,nine⟩
  · exact False.elim (noLower lower)
  · exact False.elim (noLower lower)
  · exact False.elim (noZero zero)
  · exact False.elim (noZero zero)
  · exact ⟨next,nine⟩

private theorem upper_one_exit_ports
    (P U : Nat → Nat) (W L i base : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : UpperOneFrame P U W L i) (nextInside : i+1<W)
    (bound : base≤9) (emission : U (i+1)+1=base) :
    (base=2 ∨ base=3 ∨ base=4 ∨ base=5) ∧
      UpperOneExitPorts U L (i+1) := by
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
  change j<W at nextInside
  change U j+1=base at emission
  change i<W ∧ UpperMismatch P W i ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 at frame
  obtain ⟨_inside,_upper,ul,tl,rl,uh,th,rh⟩ := frame
  have jL : j<L := by omega
  have uBound : U j≤8 := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have uHigh : (U j+a)/10=0 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have tHigh : (T j+b)/10=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=1 := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [ul] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tl] using step
  have eq : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rl,Nat.add_zero] using step
  obtain ⟨uLower,uUpper,four⟩ :=
    low110_high001_small (U j) (T j) (R j) a b c
      uBound aBit bBit cBit uHigh tHigh rHigh et er
  have bases : base=2 ∨ base=3 ∨ base=4 ∨ base=5 := by omega
  refine ⟨bases,ul,tl,rl,uh,th,rh,et,er,eq,?_⟩
  intro uFour
  obtain ⟨tNine,rNine,aZero,bZero,cOne⟩ := four uFour
  have qNine : Q j=9 := by
    simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
  exact ⟨tNine,rNine,qNine,aZero,bZero,cOne⟩

private theorem lower_one_exit_ports
    (P U : Nat → Nat) (W L i base : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : LowerOneFrame P U W L i) (nextInside : i+1<W)
    (bound : base≤8) (emission : U (i+1)=base+10) :
    (base=2 ∨ base=3 ∨ base=4) ∧
      LowerOneExitPorts U L (i+1) := by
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
  change j<W at nextInside
  change U j=base+10 at emission
  change i<W ∧ LowerMismatch P W i ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 at frame
  obtain ⟨_inside,_lower,ul,tl,rl,uh,th,rh⟩ := frame
  have jL : j<L := by omega
  have uLower : 10≤U j := by omega
  have uUpper : U j≤18 := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have tHigh : (T j+b)/10=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=1 := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have et : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [ul,Nat.add_zero] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tl] using step
  have eq : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rl,Nat.add_zero] using step
  obtain ⟨low,high⟩ := low010_high101_small (U j) (T j) (R j) a b c
    uLower uUpper aBit bBit cBit tHigh rHigh et er
  have bases : base=2 ∨ base=3 ∨ base=4 := by omega
  exact ⟨bases,ul,tl,rl,uh,th,rh,et,er,eq⟩

private theorem upper_one_finite_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : UpperOneFrame P U W L k) :
    ∃ exitIndex exitBase, UpperOneReturnAt P U W L k exitIndex exitBase ∧
      (exitBase=2 ∨ exitBase=3 ∨ exitBase=4 ∨ exitBase=5) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  have initialInside : k<W := frame.1
  have initialUpper : UpperMismatch P W k := frame.2.1
  have original := same_head_ten_transient_finite_positive_exit
    P U W k hP hGrowP hPU hP0 initialInside (Or.inr (Or.inr initialUpper))
  obtain ⟨exitIndex,after,room,atExit,states,steps⟩ := original
  have transport : ∀ s,k≤s → s≤exitIndex →
      UpperOneFrame P U W L s ∧
        (k<s → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro low high
      by_cases same : s=k
      · subst s
        refine ⟨frame,?_⟩
        intro impossible
        omega
      · let prev := s-1
        have index : prev+1=s := by omega
        have prevLess : prev<s := by omega
        have prevAfter : k≤prev := by omega
        have prevBefore : prev≤exitIndex := by omega
        have preserved := ih prev prevLess prevAfter prevBefore
        have edge := steps prev prevAfter (by omega)
        have atUpper : UpperMismatch P W prev := preserved.1.2.1
        obtain ⟨nextUpper,nextNine⟩ := upper_transient_edge P U W prev atUpper edge
        have nextInside : prev+1<W := by omega
        have moved := upper_one_continued_row
          P U W L prev hU hT hR hLW hcU hcT hcR
          preserved.1 nextInside nextUpper nextNine
        rw [index] at moved
        refine ⟨moved.1,?_⟩
        intro _strict
        exact moved.2
  have exitFrame := (transport exitIndex after (Nat.le_refl _)).1
  have upper : UpperMismatch P W exitIndex := exitFrame.2.1
  obtain ⟨base,positive,bounded,matched,kind⟩ := atExit
  have emission : U (exitIndex+1)+1=base := by
    rcases kind with ⟨lower,_,_⟩ | ⟨zero,_⟩ | ⟨_,value⟩
    · have a := upper.2.1
      have b := lower.2.1
      omega
    · have a := upper.2.1
      have b := upper.2.2
      have equal := zero.2
      omega
    · exact value
  obtain ⟨bases,ports⟩ := upper_one_exit_ports
    P U W L exitIndex base hU hT hR hLW hcU hcT hcR exitFrame room bounded emission
  have baseLower : 2≤base := by omega
  have pBit := row_bit P W (W-(exitIndex+1)) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P (exitIndex+1)≠10 := by omega
  have extra := room_after_nonhead P W (exitIndex+1) hP room hP0 different
  have extraRoom : exitIndex+2<W := by omega
  refine ⟨exitIndex,base,?_,bases⟩
  refine ⟨after,room,positive,bounded,matched,upper,emission,states,steps,?_,?_,ports,extraRoom⟩
  · intro s low high
    exact (transport s low high).1
  · intro s strict high
    exact (transport s (by omega) high).2 strict

private theorem lower_one_finite_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : LowerOneFrame P U W L k) :
    ∃ exitIndex exitBase, (exitBase=2 ∨ exitBase=3 ∨ exitBase=4) ∧
      LowerOneReturnAt P U W L k exitIndex exitBase := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  have initialInside : k<W := frame.1
  have initialLower : LowerMismatch P W k := frame.2.1
  have original := same_lower_head_ten_finite_matched_return
    P U W k hP hGrowP hPU hP0 initialInside initialLower
  obtain ⟨exitIndex,base,after,inside,bounded,matched,emission,run⟩ := original
  have transport : ∀ s,k≤s → s<exitIndex →
      LowerOneFrame P U W L s ∧
        (k<s → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro low high
      by_cases same : s=k
      · subst s
        refine ⟨frame,?_⟩
        intro impossible
        omega
      · let prev := s-1
        have index : prev+1=s := by omega
        have prevLess : prev<s := by omega
        have prevAfter : k≤prev := by omega
        have prevBefore : prev<exitIndex := by omega
        have preserved := ih prev prevLess prevAfter prevBefore
        have nextInside : prev+1<W := by omega
        have nextLower : LowerMismatch P W (prev+1) := by
          simpa only [index] using (run s low high).1
        have nextNine : U (prev+1)=9 := by
          simpa only [index] using (run s low high).2 (by omega)
        have moved := lower_one_continued_row
          P U W L prev hU hT hR hLW hcU hcT hcR
          preserved.1 nextInside nextLower nextNine
        rw [index] at moved
        refine ⟨moved.1,?_⟩
        intro _strict
        exact moved.2
  let prev := exitIndex-1
  have index : prev+1=exitIndex := by omega
  have before : prev<exitIndex := by omega
  have prevAfter : k≤prev := by omega
  have prevFrame := (transport prev prevAfter before).1
  have nextInside : prev+1<W := by omega
  have nextEmission : U (prev+1)=base+10 := by
    simpa only [index] using emission
  have classified := lower_one_exit_ports
    P U W L prev base hU hT hR hLW hcU hcT hcR
    prevFrame nextInside bounded nextEmission
  rw [index] at classified
  obtain ⟨bases,ports⟩ := classified
  have baseLower : 2≤base := by omega
  have pBit := row_bit P W (W-exitIndex) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P exitIndex≠10 := by omega
  have extraRoom := room_after_nonhead P W exitIndex hP inside hP0 different
  refine ⟨exitIndex,base,bases,after,inside,bounded,matched,emission,run,?_,?_,ports,extraRoom⟩
  · intro s low high
    exact (transport s low high).1
  · intro s strict high
    exact (transport s (by omega) high).2 strict

private theorem base_five_lower_entry
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (inside : i<W) (matched : Matched P W i 5) (uFour : U i=4)
    (ports : UpperOneExitPorts U L i) :
    LowerOneFrame P U W L (i+1) ∧ U (i+1)=4 ∧
      nextColumns U L (i+1)=9 ∧ nextColumns (nextColumns U L) L (i+1)=9 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 := by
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
  change carry U i=1 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-i)=0 ∧ carry T (L-i)=0 ∧ carry R (L-i)=1 ∧
    T i=(U i+1)%10+(U i+carry U (L-(i+1)))%10 ∧
    R i=(T i+1)%10+(T i+carry T (L-(i+1)))%10 ∧
    Q i=R i%10+(R i+carry R (L-(i+1)))%10 ∧
    (U i=4 → T i=9 ∧ R i=9 ∧ Q i=9 ∧
      carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧
      carry R (L-(i+1))=1) at ports
  obtain ⟨ul,tl,rl,_uh,_th,_rh,_et,_er,_eq,four⟩ := ports
  obtain ⟨tNine,rNine,_qNine,aZero,bZero,cOne⟩ := four uFour
  change carry U (L-j)=0 at aZero
  change carry T (L-j)=0 at bZero
  change carry R (L-j)=1 at cOne
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have jlU : carry U j=0 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [uFour,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using step
  have uHigh : (U j+a)/10=0 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    rw [aZero] at step
    exact step.symm
  have tHigh : (T j+b)/10=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [bZero] at step
    exact step.symm
  have rHigh : (R j+c)/10=1 := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+c)/10 at step
    rw [cOne] at step
    exact step.symm
  have uSmall : U j<10 := by omega
  have uaSmall : U j+a<10 := by omega
  have et : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [jlU,Nat.add_zero] using step
  have tValue : T j=2*U j+a := by
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
    omega
  have uBound : U j≤4 := by omega
  have phase := (same_matched_ancestor_phase_step
    P U W i 5 hP jInside hGrowP hPU (by decide) matched).2
  change (∃ base,base≤9 ∧ Matched P W j base ∧ U j=5+base) ∨
    (LowerMismatch P W j ∧ U j+1=5) ∨
    (UpperMismatch P W j ∧ U j=5+10) at phase
  have lowerData : LowerMismatch P W j ∧ U j=4 := by
    rcases phase with ⟨base,_bound,_matched,emission⟩ |
      ⟨lower,emission⟩ | ⟨_upper,emission⟩
    · omega
    · exact ⟨lower,by omega⟩
    · omega
  obtain ⟨lower,nextFour⟩ := lowerData
  have aOne : a=1 :=
    same_head_ten_lower_reflected_one
      P U W L j hP hU hLW hGrowP hPU hP0 jInside lower
  have nextTNine : T j=9 := by omega
  have nextBZero : b=0 := by omega
  have nextRNine : R j=9 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [nextTNine,jlT,nextBZero,Nat.reduceAdd,Nat.reduceMod] using step
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextCOne : c=1 := by omega
  have nextQNine : Q j=9 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [nextRNine,jlR,nextCOne,Nat.reduceAdd,Nat.reduceMod] using step
  have afterU : carry U (j+1)=0 := by
    simpa only [nextFour,jlU,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
  have afterT : carry T (j+1)=1 := by
    simpa only [nextTNine,jlT,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
  have afterR : carry R (j+1)=0 := by
    simpa only [nextRNine,jlR,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
  exact ⟨⟨jInside,lower,afterU,afterT,afterR,aOne,nextBZero,nextCOne⟩,
    nextFour,nextTNine,nextRNine,nextQNine⟩

theorem same_fifteen_nine_next_fifteen_small_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qFifteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=15) :
    FifteenFifteenSmallReturn P U W L i := by
  have initial := fifteen_fifteen_upper
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qFifteen
  obtain ⟨frame,uSixteen,tThirteen,rSeven,qFifteenRow⟩ := initial
  refine ⟨frame,uSixteen,tThirteen,rSeven,qFifteenRow,?_⟩
  obtain ⟨upperExit,upperBase,upperData,bases⟩ := upper_one_finite_return
    P U W L (i+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame
  refine ⟨upperExit,upperBase,upperData,?_⟩
  rcases bases with two | three | four | five
  · exact Or.inl (Or.inl two)
  · exact Or.inl (Or.inr (Or.inl three))
  · exact Or.inl (Or.inr (Or.inr four))
  · refine Or.inr ⟨five,?_⟩
    obtain ⟨_after,room,_positive,_bounded,matched,_upper,emission,
      _states,_steps,_frames,_nines,ports,_extraRoom⟩ := upperData
    let j := upperExit+1
    have jInside : j<W := room
    have matchedFive : Matched P W j 5 := by
      simpa only [five] using matched
    have uFour : U j=4 := by
      change U j+1=upperBase at emission
      omega
    have lowerInitial := base_five_lower_entry
      P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
      jInside matchedFive uFour ports
    have index : j+1=upperExit+2 := by omega
    rw [index] at lowerInitial
    obtain ⟨lowerFrame,lowerFour,lowerTNine,lowerRNine,lowerQNine⟩ := lowerInitial
    refine ⟨lowerFrame,lowerFour,lowerTNine,lowerRNine,lowerQNine,?_⟩
    exact lower_one_finite_return
      P U W L (upperExit+2) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR lowerFrame

#check same_fifteen_nine_next_fifteen_small_return
#print axioms same_fifteen_nine_next_fifteen_small_return

end P196.Research.OneEightLow111FifteenFifteenSmallReturn
