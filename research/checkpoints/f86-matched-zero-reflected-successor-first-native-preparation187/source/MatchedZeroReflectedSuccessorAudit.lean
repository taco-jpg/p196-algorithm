import MatchedZeroReflectedSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.MatchedZeroReflectedSuccessor
set_option autoImplicit false
set_option Elab.async false

theorem literal_same_matched_zero_reflected_zero_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hRoom : i+1<W)
    (hMatch : P i=0+9*carry P (W-i) ∧ carry P (i+1)=carry P (W-i))
    (hBack : carry U (L-(i+1))=0) :
    ∃ base, base≤9 ∧
      (P (i+1)=base+9*carry P (W-(i+1)) ∧
        carry P ((i+1)+1)=carry P (W-(i+1))) ∧ U (i+1)=base := by
  exact same_matched_zero_reflected_zero_successor
    P U W L i hP hU hLW hGrowP hPU hRoom hMatch hBack

theorem literal_same_matched_zero_low00_high100_upper_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hRoom : i+1<W)
    (hMatch : P i=0+9*carry P (W-i) ∧ carry P (i+1)=carry P (W-i))
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hUl : carry U (i+1)=0) (hTl : carry (nextColumns U L) (i+1)=0)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry (nextColumns U L) (L-(i+1))=0)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    (P (i+1)=9 ∧ carry P ((i+1)+1)=0 ∧ carry P (W-(i+1))=1) ∧
      U (i+1)=10 := by
  exact same_matched_zero_low00_high100_upper_successor
    P U W L i hP hU hT hR hLW hGrowP hPU hRoom hMatch hcU hcT hUl hTl hUh hTh hRh

#print axioms literal_same_matched_zero_reflected_zero_successor
#print axioms literal_same_matched_zero_low00_high100_upper_successor
