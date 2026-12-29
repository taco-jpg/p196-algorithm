import SixElevenFutureSupport

namespace P196.Research.SixElevenFutureSupportAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SixElevenFutureSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_six_eleven_future_successor_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j,j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (qSix : q i=6) (qLow : carry q i=1)
    (bEleven : nextColumns q L i=11) (bLow : carry (nextColumns q L) i=0) :
    (((carry q (i + 1)) = 0) ∧
    (((carry (nextColumns q L) (i + 1)) = 1) ∧
    (((carry (nextColumns (nextColumns q L) (L + 1)) (i + 1)) = 0) ∧
    (((nextColumns q L (i + 1)) = (((q (i + 1)) % 10) + ((6 + (((q (i + 1)) + (carry q (L - ((i + 1) + 1)))) / 10)) % 10))) ∧
    ((((q (i + 1)) ≠ 1) ∧
    (((q (i + 1)) ≠ 2) ∧
    (((q (i + 1)) ≠ 6) ∧
    (((q (i + 1)) ≠ 7) ∧
    (((q (i + 1)) ≠ 10) ∧
    (((q (i + 1)) ≠ 11) ∧
    (((q (i + 1)) ≠ 15) ∧
    ((q (i + 1)) ≠ 16)))))))) ∧
    ((((nextColumns q L (i + 1)) ≠ 7) ∧
    (((nextColumns q L (i + 1)) ≠ 8) ∧
    (((nextColumns q L (i + 1)) ≠ 12) ∧
    ((nextColumns q L (i + 1)) ≠ 13)))) ∧
    ((((nextColumns q L (i + 1)) = 9) ∨
    ((nextColumns q L (i + 1)) = 14)) →
    (((carry (nextColumns q L) ((L + 1) - ((i + 1) + 1))) = 1) ∨
    (((nextColumns (nextColumns q L) (L + 1) (i + 1)) = 9) ∧
    ((carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - ((i + 1) + 1))) = 1)))))))))) := by
  exact same_six_eleven_future_successor_support
    q L i hq hB hi hg hB0 hC0 hsmall qSix qLow bEleven bLow

#check same_six_eleven_future_successor_support
#print axioms same_six_eleven_future_successor_support
#check literal_same_six_eleven_future_successor_support
#print axioms literal_same_six_eleven_future_successor_support

end P196.Research.SixElevenFutureSupportAudit
