import OneSixNineFutureExclusion
namespace P196.Research.OneSixNineFutureExclusionAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem audit_future_one_six_excludes_nine (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=1) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0) :
    q (i+1)=6 → q (i+2)≠9 :=
  P196.Research.OneSixNineFutureExclusion.future_one_six_excludes_nine q L i hq hB hi hg hB0 hC0 hsmall hqi hql hBi hBl hCl
#print axioms audit_future_one_six_excludes_nine
end P196.Research.OneSixNineFutureExclusionAudit
