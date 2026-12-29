import OneEightLow111FifteenFifteenSmallReturn

namespace P196.Research.OneEightLow111FifteenFifteenSmallReturnLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenFifteenSmallReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_fifteen_nine_next_fifteen_small_return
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
    (qFifteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=15) :
    let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (let T := nextColumns U L
  let R := nextColumns T L
  (i+1)<W ∧ (P ((i+1))=9 ∧ carry P (((i+1))+1)=0 ∧ carry P (W-((i+1)))=1) ∧
    carry U ((i+1)+1)=1 ∧ carry T ((i+1)+1)=1 ∧ carry R ((i+1)+1)=0 ∧
    carry U (L-((i+1)+1))=0 ∧ carry T (L-((i+1)+1))=0 ∧
    carry R (L-((i+1)+1))=1) ∧
    U (i+1)=16 ∧ T (i+1)=13 ∧ R (i+1)=7 ∧ Q (i+1)=15 ∧
    ∃ upperExit upperBase,
      (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (i+1)≤upperExit ∧ upperExit+1<W ∧ 1≤upperBase ∧ upperBase≤9 ∧
    (P (upperExit+1)=upperBase+9*carry P (W-(upperExit+1)) ∧ carry P ((upperExit+1)+1)=carry P (W-(upperExit+1))) ∧ (P (upperExit)=9 ∧ carry P ((upperExit)+1)=0 ∧ carry P (W-(upperExit))=1) ∧
    U (upperExit+1)+1=upperBase ∧
    (∀ s,(i+1)≤s → s≤upperExit → ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∨ (P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∨ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1))) ∧
    (∀ s,(i+1)≤s → s<upperExit → (((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=1 ∧ carry P (W-((s+1)))=0) ∧ U (s+1)=9) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=10) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=0+9*carry P (W-((s+1))) ∧ carry P (((s+1))+1)=carry P (W-((s+1)))) ∧ U (s+1)=0) ∨
  ((P (s)=0+9*carry P (W-(s)) ∧ carry P ((s)+1)=carry P (W-(s))) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=10) ∨
  ((P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧ (P ((s+1))=9 ∧ carry P (((s+1))+1)=0 ∧ carry P (W-((s+1)))=1) ∧ U (s+1)=9))) ∧
    (∀ s,(i+1)≤s → s≤upperExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=0 ∧ carry P (W-(s))=1) ∧
    carry U (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(i+1)<s → s≤upperExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U (upperExit+1)=1 ∧ carry T (upperExit+1)=1 ∧ carry R (upperExit+1)=0 ∧
    carry U (L-(upperExit+1))=0 ∧ carry T (L-(upperExit+1))=0 ∧ carry R (L-(upperExit+1))=1 ∧
    T (upperExit+1)=(U (upperExit+1)+1)%10+(U (upperExit+1)+carry U (L-((upperExit+1)+1)))%10 ∧
    R (upperExit+1)=(T (upperExit+1)+1)%10+(T (upperExit+1)+carry T (L-((upperExit+1)+1)))%10 ∧
    Q (upperExit+1)=R (upperExit+1)%10+(R (upperExit+1)+carry R (L-((upperExit+1)+1)))%10 ∧
    (U (upperExit+1)=4 → T (upperExit+1)=9 ∧ R (upperExit+1)=9 ∧ Q (upperExit+1)=9 ∧
      carry U (L-((upperExit+1)+1))=0 ∧ carry T (L-((upperExit+1)+1))=0 ∧
      carry R (L-((upperExit+1)+1))=1)) ∧ upperExit+2<W) ∧
      ((upperBase=2 ∨ upperBase=3 ∨ upperBase=4) ∨
       (upperBase=5 ∧ (let T := nextColumns U L
  let R := nextColumns T L
  (upperExit+2)<W ∧ (P ((upperExit+2))=9 ∧ carry P (((upperExit+2))+1)=1 ∧ carry P (W-((upperExit+2)))=0) ∧
    carry U ((upperExit+2)+1)=0 ∧ carry T ((upperExit+2)+1)=1 ∧ carry R ((upperExit+2)+1)=0 ∧
    carry U (L-((upperExit+2)+1))=1 ∧ carry T (L-((upperExit+2)+1))=0 ∧
    carry R (L-((upperExit+2)+1))=1) ∧
        U (upperExit+2)=4 ∧ T (upperExit+2)=9 ∧
        R (upperExit+2)=9 ∧ Q (upperExit+2)=9 ∧
        ∃ lowerExit lowerBase,
          (lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4) ∧
          (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (upperExit+2)<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
    (P (lowerExit)=lowerBase+9*carry P (W-(lowerExit)) ∧ carry P ((lowerExit)+1)=carry P (W-(lowerExit))) ∧ U lowerExit=lowerBase+10 ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit →
      (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧ ((upperExit+2)<s → U s=9)) ∧
    (∀ s,(upperExit+2)≤s → s<lowerExit → (let T := nextColumns U L
  let R := nextColumns T L
  s<W ∧ (P (s)=9 ∧ carry P ((s)+1)=1 ∧ carry P (W-(s))=0) ∧
    carry U (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
    carry U (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧
    carry R (L-(s+1))=1)) ∧
    (∀ s,(upperExit+2)<s → s<lowerExit → U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9) ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U lowerExit=0 ∧ carry T lowerExit=1 ∧ carry R lowerExit=0 ∧
    carry U (L-lowerExit)=1 ∧ carry T (L-lowerExit)=0 ∧ carry R (L-lowerExit)=1 ∧
    T lowerExit=U lowerExit%10+(U lowerExit+carry U (L-(lowerExit+1)))%10 ∧
    R lowerExit=(T lowerExit+1)%10+(T lowerExit+carry T (L-(lowerExit+1)))%10 ∧
    Q lowerExit=R lowerExit%10+(R lowerExit+carry R (L-(lowerExit+1)))%10) ∧ lowerExit+1<W))) :=
  same_fifteen_nine_next_fifteen_small_return
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qFifteen

#check literal_same_fifteen_nine_next_fifteen_small_return
#print axioms literal_same_fifteen_nine_next_fifteen_small_return

end P196.Research.OneEightLow111FifteenFifteenSmallReturnLiteralAudit
