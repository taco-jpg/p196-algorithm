import OneEightLow111Q4FifteenCurrentSixReturn
import SixElevenFutureSupport

namespace P196.Research.OneEightLow111Q4FifteenSixFutureFilter
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneFourOddReturn
open P196.Research.OneEightLow111OneFourReturnReduction
open P196.Research.OneEightLow111OneFourNineContinuation
open P196.Research.OneEightLow111Q4FifteenSevenExclusion
open P196.Research.OneEightLow111FifteenNineRepeatLower
open P196.Research.OneEightLow111FifteenFourteenBoundedReturn
open P196.Research.OneEightLow111Q4FifteenNextReturnReduction
open P196.Research.OneEightLow111FifteenFifteenSmallReturn
open P196.Research.OneEightLow111Q4FifteenHighReturnReduction
open P196.Research.OneEightLow111FifteenEighteenExclusion
open P196.Research.OneEightLow111Q4FifteenEighteenExclusion
open P196.Research.OneEightLow111FifteenSixteenFirstReturn
open P196.Research.OneEightLow111Q4FifteenRemainingHighReturn
open P196.Research.OneEightLow111FifteenTenExclusion
open P196.Research.OneEightLow111Q4FifteenOuterRestriction
open P196.Research.OneEightLow111FifteenSixReduction
open P196.Research.OneEightLow111Q4FifteenCurrentSixReturn
open P196.Research.SixElevenFutureSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. The complete original26 result and its SAME
   selected finish/base/run remain. The actual future row excludes eight
   following Q values and narrows the matched-base1/2 alternatives.
   Physical high exits and triple-nine are retained; no corridor closure. -/

def FifteenSixFutureFilter (U : Nat → Nat) (L i : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let j := i+1
  SixElevenFutureSuccessorPorts Q L i ∧
    (U j=7 → Q j=3 ∨ Q j=4 ∨ Q j=5 ∨ Q j=8 ∨ Q j=9) ∧
    (U j=8 → Q j=12 ∨ Q j=13 ∨ Q j=14 ∨ Q j=17)

private theorem seven_eight_q_ranges (u t r q a b c : Nat)
    (lower : 7≤u) (upper : u≤8)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=7 → 2≤q ∧ q≤9) ∧ (u=8 → 10≤q ∧ q≤17) := by
  have uSmall : u+1<10 := by omega
  have uAfterSmall : u+a<10 := by omega
  rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uAfterSmall] at et
  have tRange : 15≤t ∧ t≤18 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have tHighDiv : (t+b)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHighDiv] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  have rRange : 11≤r ∧ r≤18 := by omega
  have rLowDiv : r/10=1 := by omega
  have rHighDiv : (r+c)/10=1 := by omega
  have leftR := Nat.mod_add_div r 10
  have rightR := Nat.mod_add_div (r+c) 10
  rw [rLowDiv] at leftR
  rw [rHighDiv] at rightR
  have qBalance : q+20=2*r+c := by omega
  constructor
  · intro seven
    constructor <;> omega
  · intro eight
    constructor <;> omega

private theorem attach_six_future_filter
    (P U : Nat → Nat) (W L i : Nat)
    (reduction : FifteenSixSuccessorReduction P U W L i)
    (future : SixElevenFutureSuccessorPorts
      (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    FifteenSixFutureFilter U L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  obtain ⟨_tTen,_rTwo,_uh,_th,_rh,_inside,_nextBase,_bound,_matched,_emission,
    _ul,_tl,_rl,aBit,bBit,cBit,et,er,eq,_uHigh,_tHigh,_rHigh,_zeroCase⟩ := reduction
  change a≤1 at aBit
  change b≤1 at bBit
  change c≤1 at cBit
  change T j=(U j+1)%10+(U j+a)%10 at et
  change R j=(T j+1)%10+(T j+b)%10 at er
  change Q j=R j%10+(R j+c)%10 at eq
  have excluded := future.2.2.2.2.1
  change Q j≠1 ∧ Q j≠2 ∧ Q j≠6 ∧ Q j≠7 ∧
    Q j≠10 ∧ Q j≠11 ∧ Q j≠15 ∧ Q j≠16 at excluded
  obtain ⟨_notOne,notTwo,notSix,notSeven,notTen,notEleven,notFifteen,notSixteen⟩ := excluded
  refine ⟨future,?_,?_⟩
  · intro uSeven
    have bounds := (seven_eight_q_ranges (U j) (T j) (R j) (Q j) a b c
      (by omega) (by omega) aBit bBit cBit et er eq).1 uSeven
    omega
  · intro uEight
    have bounds := (seven_eight_q_ranges (U j) (T j) (R j) (Q j) a b c
      (by omega) (by omega) aBit bBit cBit et er eq).2 uEight
    omega

def Q4FifteenSixFutureFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, (k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    Matched P W (finish+1) base ∧ U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s) ∧
    Q4ReturnProfiles P U W L k finish base ∧
    (base=9 → Q4NineNextPorts P U W L finish) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        FifteenNineRepeatedFrame P U W L (finish+3) ∧ finish+4<W ∧
          LowerMismatch P W (finish+4) ∧ U (finish+4)=8 ∧
          LowerHeadTenReturn P U W (finish+4)) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        FifteenFourteenBoundedReturn P U W L (finish+2)))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      FifteenFifteenSmallReturn P U W L (finish+2)) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 →
      FifteenSixteenFirstReturn P U W L (finish+2)) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)≠10) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6 →
      FifteenSixSuccessorReduction P U W L (finish+2))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6 →
      FifteenSixFutureFilter U L (finish+2))

theorem same_low111_one_q_four_fifteen_six_future_filter
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    ((((((((((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      UpperHighTRQFirstReturn P U W L (i+2)) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4RefinedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4NineContinuedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenSevenExcludedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenReducedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenHighReducedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenNoEighteenFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenRemainingHighFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenCurrentRestrictedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenCurrentSixFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenSixFutureFirstReturn P U W L (i+2)) := by
  have previous := same_low111_one_q_four_fifteen_current_six_return
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  refine ⟨previous,?_⟩
  intro qFour
  obtain ⟨finish,base,data⟩ := previous.2 qFour
  refine ⟨finish,base,data,?_⟩
  have retained := data
  obtain ⟨_after,_room,_positive,_bounded,_bases,_matched,_emission,_run,
    _profiles,ports,_notSeven,_previousReturns,_fifteenReturn,_notEighteen,
    _sixteenReturn,_notTen,sixReduction⟩ := retained
  intro nine uFifteen qSix
  have reduction := sixReduction nine uFifteen qSix
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let n := finish+1
  let m := n+1
  have indexM : m=finish+2 := by omega
  rw [← indexM] at uFifteen qSix reduction
  change Q m=6 at qSix
  change Admissible L Q at hQ
  change Admissible (L+1) B at hB
  obtain ⟨_nextBase,_baseBound,_nextMatched,nextRoom,_nextEmission,_ul,_tl,_rl,ql,bl,
    _tEmission,_rEmission,_qEmission,bEmission,qBack,_noBad,branches⟩ := ports nine
  change m+1<W at nextRoom
  change carry Q m=1 at ql
  change carry B m=0 at bl
  change B m=(Q m+1)%10+(Q n+carry Q (L-m))%10 at bEmission
  change carry Q (L-m)=(Q m+carry Q (L-(m+1)))/10 at qBack
  have qFourteen : Q n=14 := by
    rcases branches with ⟨fourteen,_⟩ | ⟨_fifteen,lower,_⟩
    · exact fourteen
    · change 17≤U m at lower
      omega
  have afterBit : carry Q (L-(m+1))≤1 :=
    carry_bounded Q L hQ.2.2.1 (L-(m+1)) (Nat.sub_le _ _)
  have small : Q m+carry Q (L-(m+1))<10 := by omega
  have qBackZero : carry Q (L-m)=0 := qBack.trans (Nat.div_eq_of_lt small)
  have bEleven : B m=11 := by
    simpa only [qSix,qFourteen,qBackZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using bEmission
  have future := same_six_eleven_future_successor_support Q L m hQ hB
    (by omega) hcQ hcB hcC hsmall qSix ql bEleven bl
  have filtered := attach_six_future_filter P U W L m reduction future
  simpa only [indexM] using filtered

#check same_low111_one_q_four_fifteen_six_future_filter
#print axioms same_low111_one_q_four_fifteen_six_future_filter

end P196.Research.OneEightLow111Q4FifteenSixFutureFilter
