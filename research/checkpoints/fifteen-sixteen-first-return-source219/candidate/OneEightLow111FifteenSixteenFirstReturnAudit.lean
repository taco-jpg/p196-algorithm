import OneEightLow111FifteenSixteenFirstReturn

namespace P196.Research.OneEightLow111FifteenSixteenFirstReturnLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenSixteenFirstReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_fifteen_nine_next_sixteen_first_return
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
    (qSixteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=16) :
    let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  (i+1)<W ∧ (P ((i+1))=9 ∧ carry P (((i+1))+1)=0 ∧ carry P (W-((i+1)))=1) ∧
    carry U ((i+1)+1)=1 ∧ carry T ((i+1)+1)=1 ∧ carry R ((i+1)+1)=0 ∧
    carry U (L-((i+1)+1))=0 ∧ carry T (L-((i+1)+1))=1) ∧
    U (i+1)=16 ∧ T (i+1)=13 ∧ R (i+1)=8 ∧ Q (i+1)=16 ∧
    carry R (L-(i+2))=0 ∧
    ∃ runFinish runBase, (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (i+1)≤runFinish ∧ runFinish+1<W ∧ 1≤runBase ∧ runBase≤9 ∧
    (P (runFinish+1)=runBase+9*carry P (W-(runFinish+1)) ∧ carry P ((runFinish+1)+1)=carry P (W-(runFinish+1))) ∧ (P (runFinish)=9 ∧ carry P ((runFinish)+1)=0 ∧ carry P (W-(runFinish))=1) ∧
    U (runFinish+1)+1=runBase ∧
    (∀ s,(i+1)≤s → s≤runFinish → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,(i+1)≤s → s<runFinish → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=1 ∧ carry P (W-(s+1))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=0+9*carry P (W-(s+1)) ∧ carry P ((s+1)+1)=carry P (W-(s+1))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P (s+1)=9 ∧ carry P ((s+1)+1)=0 ∧ carry P (W-(s+1))=1) ∧ U (s+1)=9))) ∧
    (∀ s,(i+1)≤s → s≤runFinish → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=1)) ∧
    (∀ s,(i+1)<s → s≤runFinish →
      U s=9 ∧ T s=9 ∧ R s=0 ∧ Q s=carry R (L-(s+1))) ∧
    (∀ s,(i+1)≤s → s<runFinish → carry R (L-(s+1))=0) ∧
    (∀ s,(i+1)<s → s<runFinish → Q s=0) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (runFinish+1)=1 ∧ carry T (runFinish+1)=1 ∧ carry R (runFinish+1)=0 ∧
    carry U (L-(runFinish+1))=0 ∧ carry T (L-(runFinish+1))=1 ∧
    T (runFinish+1)=(U (runFinish+1)+1)%10+(U (runFinish+1)+carry U (L-((runFinish+1)+1)))%10 ∧
    R (runFinish+1)=(T (runFinish+1)+1)%10+(T (runFinish+1)+carry T (L-((runFinish+1)+1)))%10 ∧
    Q (runFinish+1)=R (runFinish+1)%10+(R (runFinish+1)+carry R (L-((runFinish+1)+1)))%10 ∧
    (carry R (L-(runFinish+1))=0 → runBase≤7) ∧
    (carry R (L-(runFinish+1))=1 → 7≤runBase)) ∧ runFinish+2<W) ∧
      (runBase=5 ∨ runBase=6 ∨ runBase=7 ∨ runBase=8 ∨ runBase=9) :=
  same_fifteen_nine_next_sixteen_first_return
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSixteen

#check literal_same_fifteen_nine_next_sixteen_first_return
#print axioms literal_same_fifteen_nine_next_sixteen_first_return

end P196.Research.OneEightLow111FifteenSixteenFirstReturnLiteralAudit
