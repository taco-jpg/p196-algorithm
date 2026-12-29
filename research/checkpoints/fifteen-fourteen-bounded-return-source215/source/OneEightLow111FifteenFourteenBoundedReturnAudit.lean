import OneEightLow111FifteenFourteenBoundedReturn

namespace P196.Research.OneEightLow111FifteenFourteenBoundedReturnLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenFourteenBoundedReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_fifteen_nine_next_fourteen_small_return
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
    (hsmall : ∀ s,s<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) s≤9)
    (entry : (let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ (P (i)=6+9*carry P (W-(i)) ∧ carry P ((i)+1)=carry P (W-(i))) ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0))
    (qNine : nextColumns (nextColumns (nextColumns U L) L) L i=9)
    (qLow : carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1)
    (qFourteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=14) :
    let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  (i+1)<W ∧ (P ((i+1))=9 ∧ carry P (((i+1))+1)=0 ∧ carry P (W-((i+1)))=1) ∧
    carry U ((i+1)+1)=1 ∧ carry T ((i+1)+1)=1 ∧ carry R ((i+1)+1)=0 ∧
    carry U (L-((i+1)+1))=0 ∧ carry T (L-((i+1)+1))=0 ∧
    carry R (L-((i+1)+1))=0) ∧
    U (i+1)=16 ∧ T (i+1)=13 ∧ R (i+1)=7 ∧ Q (i+1)=14 ∧
    ∃ returnIndex returnBase,
      (returnIndex=i+2 ∨ returnIndex=i+3) ∧ returnIndex<W ∧
      (returnBase=1 ∨ returnBase=2 ∨ returnBase=5) ∧
      (P (returnIndex)=returnBase+9*carry P (W-(returnIndex)) ∧ carry P ((returnIndex)+1)=carry P (W-(returnIndex))) ∧ U returnIndex+1=returnBase ∧
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U returnIndex=1 ∧ carry T returnIndex=1 ∧ carry R returnIndex=0 ∧
    carry U (L-returnIndex)=0 ∧ carry T (L-returnIndex)=0 ∧ carry R (L-returnIndex)=0 ∧
    T returnIndex=(U returnIndex+1)%10+(U returnIndex+carry U (L-(returnIndex+1)))%10 ∧
    R returnIndex=(T returnIndex+1)%10+(T returnIndex+carry T (L-(returnIndex+1)))%10 ∧
    Q returnIndex=R returnIndex%10+(R returnIndex+carry R (L-(returnIndex+1)))%10 ∧
    (returnBase=5 → T returnIndex=9 ∧ R returnIndex=9 ∧ Q returnIndex=18 ∧
      carry U (L-(returnIndex+1))=0 ∧ carry T (L-(returnIndex+1))=0 ∧
      carry R (L-(returnIndex+1))=0)) ∧
      (∀ s,i+1≤s → s<returnIndex → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=0)) ∧
      (returnIndex=i+3 → U (i+2)=9 ∧ T (i+2)=9 ∧
        R (i+2)=9 ∧ Q (i+2)=18) :=
  same_fifteen_nine_next_fourteen_small_return
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall entry qNine qLow qFourteen

#check literal_same_fifteen_nine_next_fourteen_small_return
#print axioms literal_same_fifteen_nine_next_fourteen_small_return
end P196.Research.OneEightLow111FifteenFourteenBoundedReturnLiteralAudit
