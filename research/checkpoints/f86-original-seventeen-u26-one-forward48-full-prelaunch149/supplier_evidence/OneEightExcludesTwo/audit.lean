import OneEightExcludesTwo
namespace P196.Research.OneEightExcludesTwoAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem audit_future_one_eight_excludes_two
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=1) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (h8 : q (i+1)=8) :
    q (i+2)≠2 :=
  P196.Research.OneEightExcludesTwo.future_one_eight_excludes_two q L i hq hB hg hB0 hC0 hsmall hi hqi hql hBi hBl hCl h8
#print axioms audit_future_one_eight_excludes_two
end P196.Research.OneEightExcludesTwoAudit
