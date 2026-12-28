import OneZeroLowFutureExclusions
namespace P196.Research.OneZeroLowFutureExclusionsAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem audit_future_one_zero_low_exclusions (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=1) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0) :
    q (i+1)≠2 ∧ q (i+1)≠7 ∧ q (i+1)≠11 ∧ q (i+1)≠16 :=
  P196.Research.OneZeroLowFutureExclusions.future_one_zero_low_exclusions q L i hq hB hi hg hB0 hC0 hsmall hqi hql hBi hBl hCl
#print axioms audit_future_one_zero_low_exclusions
end P196.Research.OneZeroLowFutureExclusionsAudit
