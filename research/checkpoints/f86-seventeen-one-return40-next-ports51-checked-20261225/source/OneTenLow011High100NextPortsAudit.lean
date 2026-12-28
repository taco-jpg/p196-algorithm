import OneTenLow011High100NextPorts
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_one_ten_low011_high100_next_ports
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hi : i+1<W) (hPi : P i=1 ∨ P i=10)
    (hPl : carry P (i+1)=P i/10)
    (hUl : carry U (i+1)=0)
    (hTl : carry (nextColumns U L) (i+1)=1)
    (hRl : carry (nextColumns (nextColumns U L) L) (i+1)=1)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry (nextColumns U L) (L-(i+1))=0)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<W ∧ 9≤U (i+1) ∧ U (i+1)≤11 ∧
    carry U (L-(i+2))≤1 ∧ carry (nextColumns U L) (L-(i+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    ((U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
       nextColumns (nextColumns U L) L (i+1)=9 ∧
       nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
       carry U (L-(i+2))=1 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧
       carry (nextColumns (nextColumns U L) L) (L-(i+2))=0) ∨
     (U (i+1)=10 ∧ nextColumns U L (i+1)=carry U (L-(i+2)) ∧
       nextColumns (nextColumns U L) L (i+1)=
         1+2*carry U (L-(i+2))+carry (nextColumns U L) (L-(i+2)) ∧
       nextColumns (nextColumns (nextColumns U L) L) L (i+1)=
         3+4*carry U (L-(i+2))+2*carry (nextColumns U L) (L-(i+2))+
           carry (nextColumns (nextColumns U L) L) (L-(i+2))) ∨
     (U (i+1)=11 ∧ nextColumns U L (i+1)=2+carry U (L-(i+2)) ∧
       nextColumns (nextColumns U L) L (i+1)=
         5+2*carry U (L-(i+2))+carry (nextColumns U L) (L-(i+2)) ∧
       nextColumns (nextColumns (nextColumns U L) L) L (i+1)=
         11+4*carry U (L-(i+2))+2*carry (nextColumns U L) (L-(i+2))+
           carry (nextColumns (nextColumns U L) L) (L-(i+2)))) ∧
    ((U (i+1)=9 ∧
       ((P (i+1)=8 ∧ carry P (W-(i+1))=0) ∨
        (P (i+1)=17 ∧ carry P (W-(i+1))=1))) ∨
     (U (i+1)=10 ∧
       ((P i=1 ∧ P (i+1)=9 ∧ carry P (W-(i+1))=0 ∧ carry P (W-(i+2))=0) ∨
        (P (i+1)=18 ∧ carry P (W-(i+1))=1))) ∨
     (U (i+1)=11 ∧ P i=1 ∧ P (i+1)=9 ∧
       carry P (W-(i+1))=1 ∧ carry P (W-(i+2))=1)) ∧
    carry U (i+2)=U (i+1)/10 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=
      (nextColumns (nextColumns U L) L (i+1)+1)/10 ∧
    carry P (i+2)=(P (i+1)+P i/10)/10 := by
  exact P196.Research.OneTenLow011High100NextPorts.same_one_ten_low011_high100_next_ports
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi hPi hPl hUl hTl hRl hUh hTh hRh

#print axioms literal_same_one_ten_low011_high100_next_ports
