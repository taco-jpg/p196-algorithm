import OneEightLow111ThirteenHighMatchedReturn

namespace P196.Research.OneEightLow111ThirteenHighMatchedReturnLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111ThirteenHighMatchedReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_high_matched_low_eleven_finite_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (frame : ((k)<W ∧ (∃ highBase,7≤highBase ∧ highBase≤9 ∧ (P (k)=highBase+9*carry P (W-(k)) ∧ carry P ((k)+1)=carry P (W-(k)))) ∧
      14≤U (k) ∧ carry U (k)=1 ∧ carry (nextColumns U L) (k)=1)) :
    ∃ finish previousBase,(k)<finish ∧ finish<W ∧
    7≤previousBase ∧ previousBase≤9 ∧ (P (finish-1)=previousBase+9*carry P (W-(finish-1)) ∧ carry P ((finish-1)+1)=carry P (W-(finish-1))) ∧
    (∀ s,(k)≤s → s<finish → ((s)<W ∧ (∃ highBase,7≤highBase ∧ highBase≤9 ∧ (P (s)=highBase+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s)))) ∧
      14≤U (s) ∧ carry U (s)=1 ∧ carry (nextColumns U L) (s)=1)) ∧
    carry U finish=1 ∧ carry (nextColumns U L) finish=1 ∧
    ((∃ returnedBase,returnedBase≤6 ∧ (P (finish)=returnedBase+9*carry P (W-(finish)) ∧ carry P ((finish)+1)=carry P (W-(finish))) ∧
      U (finish)=previousBase+returnedBase) ∨
    ((P (finish)=9 ∧ carry P ((finish)+1)=1 ∧ carry P (W-(finish))=0) ∧ U (finish)+1=previousBase) ∨
    ((P (finish)=9 ∧ carry P ((finish)+1)=0 ∧ carry P (W-(finish))=1) ∧ U (finish)=previousBase+10 ∧ previousBase≤8)) ∧
    ((∃ returnedBase,1≤returnedBase ∧ returnedBase≤6 ∧ (P (finish)=returnedBase+9*carry P (W-(finish)) ∧ carry P ((finish)+1)=carry P (W-(finish))) ∧
      U (finish)=previousBase+returnedBase) ∨
    (((P (finish)=9 ∧ carry P ((finish)+1)=1 ∧ carry P (W-(finish))=0) ∨ (P (finish)=0+9*carry P (W-(finish)) ∧ carry P ((finish)+1)=carry P (W-(finish))) ∨ (P (finish)=9 ∧ carry P ((finish)+1)=0 ∧ carry P (W-(finish))=1)) ∧ (∃ positiveCut,(finish)≤positiveCut ∧ positiveCut+1<W ∧
      (∃ positiveBase,1≤positiveBase ∧ positiveBase≤9 ∧
        (P ((positiveCut)+1)=positiveBase+9*carry P (W-((positiveCut)+1)) ∧ carry P (((positiveCut)+1)+1)=carry P (W-((positiveCut)+1))) ∧
        (((P (positiveCut)=9 ∧ carry P ((positiveCut)+1)=1 ∧ carry P (W-(positiveCut))=0) ∧ positiveBase≤8 ∧ U ((positiveCut)+1)=positiveBase+10) ∨
         ((P (positiveCut)=0+9*carry P (W-(positiveCut)) ∧ carry P ((positiveCut)+1)=carry P (W-(positiveCut))) ∧ U ((positiveCut)+1)=positiveBase) ∨
         ((P (positiveCut)=9 ∧ carry P ((positiveCut)+1)=0 ∧ carry P (W-(positiveCut))=1) ∧ U ((positiveCut)+1)+1=positiveBase))) ∧
      (∀ s,(finish)≤s → s≤positiveCut → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
      (∀ s,(finish)≤s → s<positiveCut → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s)+1)=9 ∧ carry P (((s)+1)+1)=1 ∧ carry P (W-((s)+1))=0) ∧ U ((s)+1)=9) ∨
        ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s)+1)=0+9*carry P (W-((s)+1)) ∧ carry P (((s)+1)+1)=carry P (W-((s)+1))) ∧ U ((s)+1)=10) ∨
        ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s)+1)=0+9*carry P (W-((s)+1)) ∧ carry P (((s)+1)+1)=carry P (W-((s)+1))) ∧ U ((s)+1)=0) ∨
        ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s)+1)=9 ∧ carry P (((s)+1)+1)=0 ∧ carry P (W-((s)+1))=1) ∧ U ((s)+1)=10) ∨
        ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s)+1)=9 ∧ carry P (((s)+1)+1)=0 ∧ carry P (W-((s)+1))=1) ∧ U ((s)+1)=9)))))) :=
  same_high_matched_low_eleven_finite_return
    P U W L k hP hU hLW hGrowP hPU hP0 hcU frame

theorem literal_same_fifteen_nine_next_thirteen_finite_positive_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : (let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ (P (i)=6+9*carry P (W-(i)) ∧ carry P ((i)+1)=carry P (W-(i))) ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0))
    (qThirteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=13) :
    (let T := nextColumns U L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i+1<W ∧ (P (i+1)=9+9*carry P (W-(i+1)) ∧ carry P ((i+1)+1)=carry P (W-(i+1))) ∧
      U (i+1)=15 ∧ T (i+1)=12 ∧ R (i+1)=6 ∧ Q (i+1)=13 ∧
      carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
      carry U (L-(i+2))=1 ∧ carry T (L-(i+2))=1 ∧ carry R (L-(i+2))=1) ∧
    (i+2<W ∧ ∃ base, 7≤base ∧ base≤9 ∧ (P (i+2)=base+9*carry P (W-(i+2)) ∧ carry P ((i+2)+1)=carry P (W-(i+2))) ∧
      U (i+2)=9+base) ∧
    carry U (i+2)=1 ∧ carry T (i+2)=1 ∧ carry R (i+2)=0 ∧
    T (i+2)=(U (i+2)+1)%10+(U (i+2)+carry U (L-(i+3)))%10 ∧
    R (i+2)=(T (i+2)+1)%10+(T (i+2)+carry T (L-(i+3)))%10 ∧
    Q (i+2)=R (i+2)%10+(R (i+2)+carry R (L-(i+3)))%10) ∧
    (∃ finish previousBase,(i+2)<finish ∧ finish<W ∧
    7≤previousBase ∧ previousBase≤9 ∧ (P (finish-1)=previousBase+9*carry P (W-(finish-1)) ∧ carry P ((finish-1)+1)=carry P (W-(finish-1))) ∧
    (∀ s,(i+2)≤s → s<finish → ((s)<W ∧ (∃ highBase,7≤highBase ∧ highBase≤9 ∧ (P (s)=highBase+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s)))) ∧
      14≤U (s) ∧ carry U (s)=1 ∧ carry (nextColumns U L) (s)=1)) ∧
    carry U finish=1 ∧ carry (nextColumns U L) finish=1 ∧
    ((∃ returnedBase,returnedBase≤6 ∧ (P (finish)=returnedBase+9*carry P (W-(finish)) ∧ carry P ((finish)+1)=carry P (W-(finish))) ∧
      U (finish)=previousBase+returnedBase) ∨
    ((P (finish)=9 ∧ carry P ((finish)+1)=1 ∧ carry P (W-(finish))=0) ∧ U (finish)+1=previousBase) ∨
    ((P (finish)=9 ∧ carry P ((finish)+1)=0 ∧ carry P (W-(finish))=1) ∧ U (finish)=previousBase+10 ∧ previousBase≤8)) ∧
    ((∃ returnedBase,1≤returnedBase ∧ returnedBase≤6 ∧ (P (finish)=returnedBase+9*carry P (W-(finish)) ∧ carry P ((finish)+1)=carry P (W-(finish))) ∧
      U (finish)=previousBase+returnedBase) ∨
    (((P (finish)=9 ∧ carry P ((finish)+1)=1 ∧ carry P (W-(finish))=0) ∨ (P (finish)=0+9*carry P (W-(finish)) ∧ carry P ((finish)+1)=carry P (W-(finish))) ∨ (P (finish)=9 ∧ carry P ((finish)+1)=0 ∧ carry P (W-(finish))=1)) ∧ (∃ positiveCut,(finish)≤positiveCut ∧ positiveCut+1<W ∧
      (∃ positiveBase,1≤positiveBase ∧ positiveBase≤9 ∧
        (P ((positiveCut)+1)=positiveBase+9*carry P (W-((positiveCut)+1)) ∧ carry P (((positiveCut)+1)+1)=carry P (W-((positiveCut)+1))) ∧
        (((P (positiveCut)=9 ∧ carry P ((positiveCut)+1)=1 ∧ carry P (W-(positiveCut))=0) ∧ positiveBase≤8 ∧ U ((positiveCut)+1)=positiveBase+10) ∨
         ((P (positiveCut)=0+9*carry P (W-(positiveCut)) ∧ carry P ((positiveCut)+1)=carry P (W-(positiveCut))) ∧ U ((positiveCut)+1)=positiveBase) ∨
         ((P (positiveCut)=9 ∧ carry P ((positiveCut)+1)=0 ∧ carry P (W-(positiveCut))=1) ∧ U ((positiveCut)+1)+1=positiveBase))) ∧
      (∀ s,(finish)≤s → s≤positiveCut → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
      (∀ s,(finish)≤s → s<positiveCut → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s)+1)=9 ∧ carry P (((s)+1)+1)=1 ∧ carry P (W-((s)+1))=0) ∧ U ((s)+1)=9) ∨
        ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s)+1)=0+9*carry P (W-((s)+1)) ∧ carry P (((s)+1)+1)=carry P (W-((s)+1))) ∧ U ((s)+1)=10) ∨
        ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s)+1)=0+9*carry P (W-((s)+1)) ∧ carry P (((s)+1)+1)=carry P (W-((s)+1))) ∧ U ((s)+1)=0) ∨
        ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s)+1)=9 ∧ carry P (((s)+1)+1)=0 ∧ carry P (W-((s)+1))=1) ∧ U ((s)+1)=10) ∨
        ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s)+1)=9 ∧ carry P (((s)+1)+1)=0 ∧ carry P (W-((s)+1))=1) ∧ U ((s)+1)=9)))))) ∧
    (let selectedT := nextColumns U L
      let selectedR := nextColumns selectedT L
      let selectedQ := nextColumns selectedR L
      carry selectedR finish≤1 ∧
        carry U (L-(finish+1))≤1 ∧ carry selectedT (L-(finish+1))≤1 ∧
        carry selectedR (L-(finish+1))≤1 ∧
        selectedT finish=(U finish+1)%10+
          (U finish+carry U (L-(finish+1)))%10 ∧
        selectedR finish=(selectedT finish+1)%10+
          (selectedT finish+carry selectedT (L-(finish+1)))%10 ∧
        selectedQ finish=(selectedR finish+carry selectedR finish)%10+
          (selectedR finish+carry selectedR (L-(finish+1)))%10 ∧
        carry selectedR (finish+1)=(selectedR finish+carry selectedR finish)/10 ∧
        carry U (L-finish)=(U finish+carry U (L-(finish+1)))/10 ∧
        carry selectedT (L-finish)=
          (selectedT finish+carry selectedT (L-(finish+1)))/10 ∧
        carry selectedR (L-finish)=
          (selectedR finish+carry selectedR (L-(finish+1)))/10)) :=
  same_fifteen_nine_next_thirteen_finite_positive_return
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qThirteen

#check literal_same_high_matched_low_eleven_finite_return
#print axioms literal_same_high_matched_low_eleven_finite_return
#check literal_same_fifteen_nine_next_thirteen_finite_positive_return
#print axioms literal_same_fifteen_nine_next_thirteen_finite_positive_return

end P196.Research.OneEightLow111ThirteenHighMatchedReturnLiteralAudit
