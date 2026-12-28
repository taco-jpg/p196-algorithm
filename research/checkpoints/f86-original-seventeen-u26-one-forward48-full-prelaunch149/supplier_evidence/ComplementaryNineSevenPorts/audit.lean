import ComplementaryNineSevenPorts
namespace P196.Research.ComplementaryNineSevenPortsAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem audit_matched_successor_interior
    (A : Nat → Nat) (V i : Nat) (hi : i<V)
    (hA0 : A 0=9) (hAg : carry A V=1)
    (hMatched : carry A (i+1)=carry A (V-i)) : i+1<V :=
  P196.Research.ComplementaryNineSevenPorts.matched_successor_interior A V i hi hA0 hAg hMatched
#print axioms audit_matched_successor_interior
theorem audit_complementary_seven_column
    (P U : Nat → Nat) (W L i : Nat) (hWL : L=W+1)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hi : i+1<W) (hPg : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hU0 : carry U L=0) (hT0 : carry (nextColumns U L) L=0)
    (hR0 : carry (nextColumns (nextColumns U L) L) L=0)
    (hPi : P i=7) (hUi : U i=9) (hTi : nextColumns U L i=9)
    (hRi : nextColumns (nextColumns U L) L i=9)
    (hUl : carry U i=1) (hTl : carry (nextColumns U L) i=0)
    (hRl : carry (nextColumns (nextColumns U L) L) i=1)
    (hUh : carry U (L-(i+1))=0)
    (hTh : carry (nextColumns U L) (L-(i+1))=1)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
    nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=0 ∧
    carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
    carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 ∧
    carry P (i+1)=0 ∧
    ((P (i+1)=2 ∧ carry P (W-(i+1))=0) ∨
      (P (i+1)=11 ∧ carry P (W-(i+1))=1)) :=
  P196.Research.ComplementaryNineSevenPorts.complementary_seven_column P U W L i hWL hP hU hT hR hi hPg hPU hU0 hT0 hR0 hPi hUi hTi hRi hUl hTl hRl hUh hTh hRh
#print axioms audit_complementary_seven_column
theorem audit_complementary_seven_zero_ancestor
    (A P U : Nat → Nat) (V W L i : Nat)
    (hVW : W=V+1) (hWL : L=W+1)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hi : i<V) (hAg : carry A V=1) (hPg : carry P W=1)
    (hU0 : carry U L=0) (hT0 : carry (nextColumns U L) L=0)
    (hR0 : carry (nextColumns (nextColumns U L) L) L=0)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hA0 : A 0=9) (hAi : A i=9*carry A (V-i))
    (hAl : carry A (i+1)=carry A (V-i)) (hPi : P i=7)
    (hUi : U i=9) (hTi : nextColumns U L i=9)
    (hRi : nextColumns (nextColumns U L) L i=9)
    (hUl : carry U i=1) (hTl : carry (nextColumns U L) i=0)
    (hRl : carry (nextColumns (nextColumns U L) L) i=1)
    (hUh : carry U (L-(i+1))=0)
    (hTh : carry (nextColumns U L) (L-(i+1))=1)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<V ∧ P (i+1)=2 ∧
    A (i+1)=2+9*carry A (V-(i+1)) ∧
    carry A (i+2)=carry A (V-(i+1)) ∧
    U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
    nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=0 ∧
    carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
    carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 ∧
    carry P (i+1)=0 ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0 :=
  P196.Research.ComplementaryNineSevenPorts.complementary_seven_zero_ancestor A P U V W L i hVW hWL hA hP hU hT hR hi hAg hPg hU0 hT0 hR0 hAP hPU hA0 hAi hAl hPi hUi hTi hRi hUl hTl hRl hUh hTh hRh
#print axioms audit_complementary_seven_zero_ancestor
end P196.Research.ComplementaryNineSevenPortsAudit
