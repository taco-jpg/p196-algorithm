import SixFifteenFutureReturn
namespace P196.Research.SixFifteenFutureReturnAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem literal_future_six_fifteen_returns_three_twelve
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=6 ∨ q i=15)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=0)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=0) :
    (q (i+1)=3 ∨ q (i+1)=12) ∧
    nextColumns q L (i+1)=9 ∧
    nextColumns (nextColumns q L) (L+1) (i+1)=9 ∧
    carry (nextColumns q L) (i+2)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=1 ∧
    carry (nextColumns q L) ((L+1)-(i+2))=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=0 := by
  exact P196.Research.SixFifteenFutureReturn.future_six_fifteen_returns_three_twelve q L i hq hB hg hB0 hC0 hsmall hi hqi hBl hCl hBh hCh

#print axioms literal_future_six_fifteen_returns_three_twelve
end P196.Research.SixFifteenFutureReturnAudit
