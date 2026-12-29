import NineSevenNineFutureExclusion

namespace P196.Research.NineSevenNineFutureExclusionLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_nine_seven_nine_impossible
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ s, s<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) s≤9)
    (qNine : q i=9) (qLow : carry q i=1)
    (bLow : carry (nextColumns q L) (i+1)=0)
    (qSeven : q (i+1)=7) (qReturn : q (i+2)=9) : False :=
  P196.Research.NineSevenNineFutureExclusion.same_nine_seven_nine_impossible
    q L i hq hB hi hg hB0 hC0 hsmall qNine qLow bLow qSeven qReturn

#check literal_same_nine_seven_nine_impossible
#print axioms literal_same_nine_seven_nine_impossible
end P196.Research.NineSevenNineFutureExclusionLiteralAudit
