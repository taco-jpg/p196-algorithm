import OneEightLow111FifteenSixReduction
import OneEightLow111TripleNineFiniteRun

namespace P196.Research.OneEightLow111FifteenSixFiniteZeroReduction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111FifteenSixReduction
open P196.Research.OneEightLow111TripleNineFiniteRun
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def FifteenSixFiniteZeroReduction (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  T i=10 ∧ R i=2 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
    j<W ∧ ∃ nextBase, nextBase≤2 ∧ Matched P W j nextBase ∧ U j=6+nextBase ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=(U j+1)%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    (U j+a)/10=0 ∧ (T j+b)/10=1 ∧ (R j+c)/10=1 ∧
    (nextBase=0 →
      ((U j=6 ∧ T j=14 ∧ R j=10 ∧ Q j=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧
        MatchedNineLow011HighExit P U W L (j+1)) ∨
       (U j=6 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧ a=1 ∧ b=0 ∧ c=1 ∧
        (MatchedNineLow010TripleNine P U W L (j+1) ∧
        TripleNineFirstExit P U W L (j+1)))))

theorem same_matched_six_fifteen_current_six_finite_zero_reduction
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
    FifteenSixFiniteZeroReduction P U W L i := by
  have previous := same_matched_six_fifteen_current_six_reduction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSix
  dsimp only [FifteenSixSuccessorReduction] at previous
  dsimp only [FifteenSixFiniteZeroReduction]
  obtain ⟨currentT,currentR,reflectedU,reflectedT,reflectedR,room,
    nextBase,bounded,matched,emission,lowU,lowT,lowR,aBit,bBit,cBit,
    nextT,nextR,nextQ,highU,highT,highR,zeroCase⟩ := previous
  refine ⟨currentT,currentR,reflectedU,reflectedT,reflectedR,room,
    nextBase,bounded,matched,emission,lowU,lowT,lowR,aBit,bBit,cBit,
    nextT,nextR,nextQ,highU,highT,highR,?_⟩
  intro baseZero
  rcases zeroCase baseZero with finiteLow011 | tripleNine
  · exact Or.inl finiteLow011
  · obtain ⟨uSix,tFourteen,rNine,qNine,aOne,bZero,cOne,sameState⟩ := tripleNine
    refine Or.inr ⟨uSix,tFourteen,rNine,qNine,aOne,bZero,cOne,sameState,?_⟩
    exact same_matched_nine_triple_nine_has_finite_first_exit
      P U W L ((i+1)+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR sameState

#check same_matched_six_fifteen_current_six_finite_zero_reduction
#print axioms same_matched_six_fifteen_current_six_finite_zero_reduction
end P196.Research.OneEightLow111FifteenSixFiniteZeroReduction
