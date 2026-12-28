import OneDoubleNineFutureStep
namespace P196.Research.OneDoubleNineFutureStepAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem audit_future_one_double_nine_step_unrestricted_low
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=1)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    (q (i+1)=8 ∨ q (i+1)=17) ∧
    carry q (i+1)=0 ∧ nextColumns q L (i+1)=9 ∧
    nextColumns (nextColumns q L) (L+1) (i+1)=9 ∧
    carry (nextColumns q L) (i+1)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1 :=
  P196.Research.OneDoubleNineFutureStep.future_one_double_nine_step_unrestricted_low q L i hq hB hg hB0 hC0 hsmall hi hqi hBi hCi hBl hCl hBh hCh
#print axioms audit_future_one_double_nine_step_unrestricted_low
end P196.Research.OneDoubleNineFutureStepAudit
