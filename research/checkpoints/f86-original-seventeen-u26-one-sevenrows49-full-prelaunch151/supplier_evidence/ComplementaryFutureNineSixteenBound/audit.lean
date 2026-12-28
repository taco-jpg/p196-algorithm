import ComplementaryFutureNineSixteenBound
namespace P196.Research.ComplementaryFutureNineSixteenBoundAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem audit_future_nine_sixteen_next_bound (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hqn : q (i+1)=16) (hql : carry q i=1)
    (hBi : nextColumns q L i=0) (hBl : carry (nextColumns q L) i=0) :
    q (i+2)≤11 :=
  P196.Research.ComplementaryFutureNineSixteenBound.future_nine_sixteen_next_bound q L i hq hB hi hg hB0 hC0 hsmall hqi hqn hql hBi hBl
#print axioms audit_future_nine_sixteen_next_bound
end P196.Research.ComplementaryFutureNineSixteenBoundAudit
