import OneEightLow111FifteenSevenExclusion

namespace P196.Research.OneEightLow111FifteenSevenExclusionLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_fifteen_seven_returns_nine
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : (i<W ∧ (P (i) = 6 + 9 * carry P (W - (i)) ∧
      carry P ((i) + 1) = carry P (W - (i))) ∧ U i=15 ∧ (nextColumns U L) i=11 ∧ (nextColumns (nextColumns U L) L) i=4 ∧
    carry U i=0 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=1 ∧
    carry U (L-(i+1))=1 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (qSeven : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=7) :
    i+2<W ∧
    ((P (i+1) = 9 + 9 * carry P (W - (i+1)) ∧
      carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=15 ∧ (nextColumns U L) (i+1)=11 ∧ (nextColumns (nextColumns U L) L) (i+1)=3 ∧
      carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+1)=0 ∧
      carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+2))=1) ∧
    ((P (i+2) = 0 + 9 * carry P (W - (i+2)) ∧
      carry P ((i+2) + 1) = carry P (W - (i+2))) ∧ U (i+2)=9 ∧ (nextColumns U L) (i+2)=9 ∧ (nextColumns (nextColumns U L) L) (i+2)=9 ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) (i+2)=9 ∧
      carry U (i+2)=1 ∧ carry (nextColumns U L) (i+2)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+2)=0 ∧
      carry U (L-(i+3))=0 ∧ carry (nextColumns U L) (L-(i+3))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+3))=1) :=
  same_fifteen_seven_returns_nine
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSeven

theorem literal_same_fifteen_nine_next_not_seven
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j,j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (entry : (i<W ∧ (P (i) = 6 + 9 * carry P (W - (i)) ∧
      carry P ((i) + 1) = carry P (W - (i))) ∧ U i=15 ∧ (nextColumns U L) i=11 ∧ (nextColumns (nextColumns U L) L) i=4 ∧
    carry U i=0 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=1 ∧
    carry U (L-(i+1))=1 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (qNine : nextColumns (nextColumns (nextColumns U L) L) L i=9)
    (qLow : carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1)
    (bNextLow : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (i+1)=0) :
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠7 :=
  same_fifteen_nine_next_not_seven
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall entry qNine qLow bNextLow

#check literal_same_fifteen_seven_returns_nine
#print axioms literal_same_fifteen_seven_returns_nine
#check literal_same_fifteen_nine_next_not_seven
#print axioms literal_same_fifteen_nine_next_not_seven
end P196.Research.OneEightLow111FifteenSevenExclusionLiteralAudit
