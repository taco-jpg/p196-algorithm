import ComplementaryFutureZeroTwoStep
namespace P196.Research.ComplementaryFutureZeroTwoStepAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem audit_future_zero_polarity_two_step (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hql : carry q i=1) (hqh : carry q (L-i)=0)
    (hBi : nextColumns q L i=9) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=1) :
    q (i+1)≠2 ∧ (q (i+1)=1 → q (i+2)≠1) ∧
    (q (i+1)=7 → q (i+2)=2 ∨ q (i+2)=11) :=
  P196.Research.ComplementaryFutureZeroTwoStep.future_zero_polarity_two_step q L i hq hB hi hg hB0 hC0 hsmall hqi hql hqh hBi hBl hCl
#print axioms audit_future_zero_polarity_two_step
end P196.Research.ComplementaryFutureZeroTwoStepAudit
