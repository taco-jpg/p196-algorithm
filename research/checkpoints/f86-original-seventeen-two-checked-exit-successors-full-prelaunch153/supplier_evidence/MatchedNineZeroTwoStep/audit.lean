import MatchedNineZeroTwoStep
namespace P196.Research.MatchedNineZeroTwoStepAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
theorem audit_matched_nine_zero_return_or_exit
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W=V+1) (hLW : L=W+1) (hi : i<V)
    (hAg : carry A V=1) (hPg : carry P W=1)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hA0 : A 0=9) (hAi : A i=9*carry A (V-i))
    (hAl : carry A (i+1)=carry A (V-i)) (hPi : P i=9)
    (hPl : carry P (i+1)=1) (hPh : carry P (W-(i+1))=0)
    (hU0 : carry U L=0) (hT0 : carry (T U L) L=0) (hR0 : carry (R U L) L=0)
    (hUl : carry U (i+1)=0) (hTl : carry (T U L) (i+1)=1)
    (hRl : carry (R U L) (i+1)=0)
    (hUh : carry U (L-(i+1))=1) (hTh : carry (T U L) (L-(i+1))=1)
    (_hRh : carry (R U L) (L-(i+1))=0) (hUn : U (i+1)=9) :
    i+2<V ∧ P (i+1)=9 ∧ A (i+1)=9+9*carry A (V-(i+1)) ∧
    carry A (i+2)=carry A (V-(i+1)) ∧
    T U L (i+1)=9 ∧ R U L (i+1)=0 ∧
    (Q U L (i+1)=0 ∨ Q U L (i+1)=1) ∧
    (Q U L (i+1)=0 →
      i+3<V ∧ P (i+2)=9 ∧ A (i+2)=9*carry A (V-(i+2)) ∧
      carry A (i+3)=carry A (V-(i+2)) ∧
      carry P (i+3)=1 ∧ carry P (W-(i+3))=0 ∧
      U (i+2)=9 ∧ T U L (i+2)=9 ∧ R U L (i+2)=0 ∧
      Q U L (i+2)=carry (R U L) (L-(i+3)) ∧ Q U L (i+2)≤1 ∧
      carry U (i+3)=0 ∧ carry (T U L) (i+3)=1 ∧ carry (R U L) (i+3)=0 ∧
      carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=1) ∧
    (Q U L (i+1)=1 →
      P (i+2)=8 ∧ A (i+2)=9 ∧ carry A (i+3)=1 ∧
      carry A (V-(i+2))=0 ∧ carry A (V-(i+3))=0 ∧
      carry P (i+3)=0 ∧ carry P (W-(i+3))≤1 ∧ U (i+2)=18 ∧
      ((T U L (i+2)=16 ∧ R U L (i+2)=13 ∧ Q U L (i+2)=6 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=16 ∧ R U L (i+2)=13 ∧ Q U L (i+2)=7 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=1) ∨
      (T U L (i+2)=16 ∧ R U L (i+2)=14 ∧ Q U L (i+2)=8 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=16 ∧ R U L (i+2)=14 ∧ Q U L (i+2)=9 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=1) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=15 ∧ Q U L (i+2)=10 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=15 ∧ Q U L (i+2)=11 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=1) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=16 ∧ Q U L (i+2)=12 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=16 ∧ Q U L (i+2)=13 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=1))) :=
  P196.Research.MatchedNineZeroTwoStep.matched_nine_zero_return_or_exit A P U V W L i hA hP hU hT hR hWV hLW hi hAg hPg hAP hPU hA0 hAi hAl hPi hPl hPh hU0 hT0 hR0 hUl hTl hRl hUh hTh _hRh hUn
#print axioms audit_matched_nine_zero_return_or_exit
end P196.Research.MatchedNineZeroTwoStepAudit
