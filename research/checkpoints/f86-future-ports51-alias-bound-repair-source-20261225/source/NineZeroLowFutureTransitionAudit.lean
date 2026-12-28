import NineZeroLowFutureTransition
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hqi : q i=10) (hqnext : q (i+1)=9)
    (hBl : carry (nextColumns q L) (i+1)=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    carry q (i+1)=1 ∧
    nextColumns q L (i+1)=carry q (L-(i+1)) ∧
    nextColumns (nextColumns q L) (L+1) (i+1)≤3 ∧
    carry (nextColumns q L) (i+2)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 :=
  P196.Research.NineZeroLowFutureTransition.future_ten_nine_zero_low_entry q L i hq hB hi hg hB0 hqi hqnext hBl hCl

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hql : carry q i=1)
    (hBl : carry (nextColumns q L) (i+1)=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0) :
    carry q (i+1)=1 ∧
    q (i+1)≠3 ∧ q (i+1)≠8 ∧ q (i+1)≠12 ∧ q (i+1)≠17 ∧
    (q (i+1)=9 →
      carry q (i+2)=1 ∧
      carry q (L-(i+2))=carry q (L-(i+1)) ∧
      carry (nextColumns q L) (i+2)=0 ∧
      carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 ∧
      ((carry q (L-(i+1))=0 ∧
        nextColumns q L (i+1)=9 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=9 ∧
        carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
        carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1) ∨
       (carry q (L-(i+1))=1 ∧
        nextColumns q L (i+1)=0 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=
          carry (nextColumns q L) ((L+1)-(i+2))))) :=
  P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support q L i hq hB hi hg hB0 hC0 hsmall hqi hql hBl hCl

