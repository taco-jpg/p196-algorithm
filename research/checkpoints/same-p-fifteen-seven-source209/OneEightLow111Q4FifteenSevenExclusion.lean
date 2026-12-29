import OneEightLow111OneFourNineContinuation
import OneEightLow111FifteenSevenExclusion

namespace P196.Research.OneEightLow111Q4FifteenSevenExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneFourOddReturn
open P196.Research.OneEightLow111OneFourReturnReduction
open P196.Research.OneEightLow111OneFourNineContinuation
open P196.Research.OneEightLow111FifteenSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   The original 26 inputs and complete base9 parent are retained.
   The new exclusion concerns the SAME finish/base/run selected by that parent.
   Pending source suppliers are not represented as accepted native objects. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem initial_fifteen_nine_scalar (t r a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=15%10+(15+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : (r+1)%10+(r+c)%10=9) :
    t=11 ∧ r=4 ∧ a=1 ∧ b=1 ∧ c=0 := by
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

def Q4FifteenSevenExcludedFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    Matched P W (finish+1) base ∧ U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s) ∧
    Q4ReturnProfiles P U W L k finish base ∧
    (base=9 → Q4NineNextPorts P U W L finish) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7)

theorem same_low111_one_q_four_fifteen_next_not_seven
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
    (((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      UpperHighTRQFirstReturn P U W L (i+2)) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4RefinedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4NineContinuedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenSevenExcludedFirstReturn P U W L (i+2)) := by
  have previous := same_low111_one_q_four_nine_continuation
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  refine ⟨previous,?_⟩
  intro qFour
  obtain ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,ports⟩ :=
    previous.2 qFour
  refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,ports,?_⟩
  intro nine uFifteen qNine
  let n := finish+1
  let m := n+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  have indexM : m=finish+2 := by omega
  have indexNext : m+1=finish+3 := by omega
  rw [← indexM] at uFifteen qNine
  change Q m=9 at qNine
  change Q (finish+3)≠7
  rw [← indexNext]
  obtain ⟨nextBase,_bound,nextMatched,nextRoom,nextEmission,ul,tl,rl,ql,bl,
    tEmission,rEmission,qEmission,bEmission,_qBack,_noBad,branches⟩ := ports nine
  change Matched P W m nextBase at nextMatched
  change U m=9+nextBase at nextEmission
  change m+1<W at nextRoom
  change carry U m=0 at ul
  change carry T m=1 at tl
  change carry R m=1 at rl
  change carry Q m=1 at ql
  change carry B m=0 at bl
  change T m=U m%10+(U m+carry U (L-(m+1)))%10 at tEmission
  change R m=(T m+1)%10+(T m+carry T (L-(m+1)))%10 at rEmission
  change Q m=(R m+1)%10+(R m+carry R (L-(m+1)))%10 at qEmission
  change B m=(Q m+1)%10+(Q n+carry Q (L-m))%10 at bEmission
  have baseSix : nextBase=6 := by omega
  have matchedSix : Matched P W m 6 := by
    simpa only [baseSix] using nextMatched
  have qFourteen : Q n=14 := by
    rcases branches with ⟨fourteen,_⟩ | ⟨_fifteen,lower,_⟩
    · exact fourteen
    · change 17≤U m at lower
      omega
  have currentTFact :
      T m=15%10+(15+carry U (L-(m+1)))%10 := by
    simpa only [uFifteen] using tEmission
  have currentQFact :
      (R m+1)%10+(R m+carry R (L-(m+1)))%10=9 := by
    rw [qNine] at qEmission
    exact qEmission.symm
  obtain ⟨tEleven,rFour,aOne,bOne,cZero⟩ := initial_fifteen_nine_scalar
    (T m) (R m) (carry U (L-(m+1))) (carry T (L-(m+1))) (carry R (L-(m+1)))
    (row_bit U L (L-(m+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(m+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(m+1)) hR (Nat.sub_le _ _))
    currentTFact rEmission currentQFact
  have entry : MatchedSixFifteenFrame P U W L m :=
    ⟨by omega,matchedSix,uFifteen,tEleven,rFour,ul,tl,rl,aOne,bOne,cZero⟩
  have dBit : carry Q (L-m)≤1 :=
    row_bit Q L (L-m) hQ (Nat.sub_le _ _)
  have modFourteen : (14+carry Q (L-m))%10=4+carry Q (L-m) := by omega
  have bValue : B m=4+carry Q (L-m) := by
    simpa only [qNine,qFourteen,Nat.reduceAdd,Nat.reduceMod,
      modFourteen,Nat.zero_add] using bEmission
  have bNextLow : carry B (m+1)=0 := by
    have step := row_low B m
    rw [bValue,bl,Nat.add_zero] at step
    have small : 4+carry Q (L-m)<10 := by omega
    exact step.trans (Nat.div_eq_of_lt small)
  exact same_fifteen_nine_next_not_seven
    P U W L m hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall entry qNine ql bNextLow

#check same_low111_one_q_four_fifteen_next_not_seven
#print axioms same_low111_one_q_four_fifteen_next_not_seven
end P196.Research.OneEightLow111Q4FifteenSevenExclusion
