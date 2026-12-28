import ThreeTwelveTenSamePredecessorReturn
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

theorem literal_same_three_twelve_low011_high000_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hi : i+1<W) (hPi : P i=3 ∨ P i=12) (hPl : carry P i=0)
    (hUl : carry U (i+1)=0)
    (hTl : carry (nextColumns U L) (i+1)=1)
    (hRl : carry (nextColumns (nextColumns U L) L) (i+1)=1)
    (hUh : carry U (L-(i+1))=0)
    (hTh : carry (nextColumns U L) (L-(i+1))=0)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<W ∧
    U (i+1)=4 ∧ nextColumns U L (i+1)=9 ∧
    nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    carry U (i+2)=0 ∧ carry (nextColumns U L) (i+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=1 ∧
    carry U (L-(i+2))=1 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 ∧
    carry P (i+1)=P i/10 ∧
    ((P (i+1)=1 ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
     (P (i+1)=10 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1)) :=
  P196.Research.ThreeTwelveTenSamePredecessorReturn.same_three_twelve_low011_high000_return
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi hPi hPl hUl hTl hRl hUh hTh hRh

#print axioms literal_same_three_twelve_low011_high000_return
