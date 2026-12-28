import DoubleNineFutureReturnOne
namespace P196.Research.DoubleNineFutureReturnOneAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.DoubleNineFutureReturnOne
set_option autoImplicit false
set_option Elab.async false

theorem literal_future_double_nine_return_one
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hi : i+1<L) (hqi : q i=8 ∨ q i=17) (hql : carry q i=0)
    (hNext : q (i+1)=1)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    ((q i=8 ∧ carry q (i+1)=0) ∨ (q i=17 ∧ carry q (i+1)=1)) ∧
    nextColumns q L (i+1)=9 ∧
    nextColumns (nextColumns q L) (L+1) (i+1)=9 ∧
    carry (nextColumns q L) (i+1)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1 :=
  future_double_nine_return_one q L i hq hB hg hB0 hC0 hi hqi hql hNext hBi hCi hBl hCl hBh hCh

theorem literal_future_one_double_nine_two_step
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=1) (hTwo : q (i+2)=1)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    (q (i+1)=8 ∨ q (i+1)=17) ∧ carry q (i+1)=0 ∧
    ((q (i+1)=8 ∧ carry q (i+2)=0) ∨ (q (i+1)=17 ∧ carry q (i+2)=1)) ∧
    nextColumns q L (i+2)=9 ∧
    nextColumns (nextColumns q L) (L+1) (i+2)=9 ∧
    carry (nextColumns q L) (i+2)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+3))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+3))=1 :=
  future_one_double_nine_two_step q L i hq hB hg hB0 hC0 hsmall hi hqi hTwo hBi hCi hBl hCl hBh hCh

#print axioms literal_future_double_nine_return_one
#print axioms literal_future_one_double_nine_two_step
end P196.Research.DoubleNineFutureReturnOneAudit
