import EightSeventeenExitPorts

namespace P196.Research.EightSeventeenExitPortsAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.EightSeventeenExitPorts
set_option autoImplicit false
set_option Elab.async false

theorem literal_same_eight_seventeen_non_nine_exit_ports
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hBoundary : (i+1<W ∧
  ((P i=1 ∨ P i=10) ∨ (P i=8 ∨ P i=17)) ∧
  carry P (i+1)=P i/10 ∧ carry P (W-i)=P i/10 ∧
  carry U (i+1)=0 ∧
  carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=1 ∧
  carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (hPhaseB : P i=8 ∨ P i=17) (notNine : U (i+1)≠9) :
    i+2<W ∧
    (U (i+1)=10 ∨ U (i+1)=11 ∨ U (i+1)=12 ∨ U (i+1)=14) ∧
    ((P (i+1)+8=U (i+1) ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
     (P (i+1)=U (i+1)+1 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1)) ∧
    carry U (L-(i+2))≤1 ∧
    carry (nextColumns U L) (L-(i+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    (((U (i+1))=10 ∧ (nextColumns U L (i+1))=(carry U (L-(i+2))) ∧ (nextColumns (nextColumns U L) L (i+1))=1+2*(carry U (L-(i+2)))+(carry (nextColumns U L) (L-(i+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=3+4*(carry U (L-(i+2)))+2*(carry (nextColumns U L) (L-(i+2)))+(carry (nextColumns (nextColumns U L) L) (L-(i+2)))) ∨
  ((U (i+1))=11 ∧ (nextColumns U L (i+1))=2+(carry U (L-(i+2))) ∧ (nextColumns (nextColumns U L) L (i+1))=5+2*(carry U (L-(i+2)))+(carry (nextColumns U L) (L-(i+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=11+4*(carry U (L-(i+2)))+2*(carry (nextColumns U L) (L-(i+2)))+(carry (nextColumns (nextColumns U L) L) (L-(i+2)))) ∨
  ((U (i+1))=12 ∧ (nextColumns U L (i+1))=4 ∧ (nextColumns (nextColumns U L) L (i+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=9 ∧ (carry U (L-(i+2)))=0 ∧ (carry (nextColumns U L) (L-(i+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(i+2)))=0) ∨
  ((U (i+1))=14 ∧ (nextColumns U L (i+1))=9 ∧ (nextColumns (nextColumns U L) L (i+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (i+1))=9 ∧ (carry U (L-(i+2)))=1 ∧ (carry (nextColumns U L) (L-(i+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(i+2)))=0)) ∧
    carry U (i+2)=1 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=
      (nextColumns (nextColumns U L) L (i+1)+1)/10 := by
  simpa only [ExitRows,NineBoundary] using
    same_eight_seventeen_non_nine_exit_ports P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hBoundary hPhaseB notNine

#print axioms literal_same_eight_seventeen_non_nine_exit_ports
end P196.Research.EightSeventeenExitPortsAudit
