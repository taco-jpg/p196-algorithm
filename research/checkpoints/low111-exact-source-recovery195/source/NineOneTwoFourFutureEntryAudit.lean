import NineOneTwoFourFutureEntry
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_nine_one_two_four_future_entry
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hql : carry q i=1)
    (hBl : carry (nextColumns q L) (i+1)=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0)
    (hnext : q (i+1)=1 ∨ q (i+1)=2 ∨ q (i+1)=4) :
    carry q (i+1)=1 ∧ carry q (L-(i+1))=0 ∧
    nextColumns q L (i+1)=q (i+1)+10 ∧
    nextColumns (nextColumns q L) (L+1) (i+1)=
      2*q (i+1)+carry (nextColumns q L) ((L+1)-(i+2)) ∧
    ((q (i+1)=1 ∧ nextColumns (nextColumns q L) (L+1) (i+1)=
        2+carry (nextColumns q L) ((L+1)-(i+2))) ∨
     (q (i+1)=2 ∧ carry (nextColumns q L) ((L+1)-(i+2))=0 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=4) ∨
     (q (i+1)=4 ∧ carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
        carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=9)) ∧
    carry q (i+2)=0 ∧ carry (nextColumns q L) (i+2)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 := by
  exact P196.Research.NineOneTwoFourFutureEntry.same_nine_one_two_four_future_entry
    q L i hq hB hi hg hB0 hC0 hsmall hqi hql hBl hCl hnext

#print axioms P196.Research.NineOneTwoFourFutureEntry.same_nine_one_two_four_future_entry
#print axioms literal_same_nine_one_two_four_future_entry
