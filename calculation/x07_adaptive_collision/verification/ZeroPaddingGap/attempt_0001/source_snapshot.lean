import P196.X07AdaptiveZeros.Local

/-! Transport the existing tracked-gap update through equal actual carries.
The right-endpoint bound is retained so natural subtraction commutes with
the inserted width. No overflow or boundary carry is selected independently. -/
namespace X07AdaptiveZeros.ZeroPaddingGap

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem gapStep_of_carry_transport
    (q Q : Nat → Nat) (L lo hi d : Nat)
    (hwidth : carry Q (L+2*d)=carry q L)
    (hleft : carry Q lo=carry q lo)
    (hright : carry Q (L+2*d-(hi+d))=carry q (L-hi))
    (hbound : carry q (L-hi)≤hi) :
    gapStep Q (L+2*d) (lo,hi+d)=
      ((gapStep q L (lo,hi)).1,(gapStep q L (lo,hi)).2+d) := by
  by_cases hg : carry q L=0
  · simp only [gapStep,hwidth,hg,if_true,hleft,hright]
    apply Prod.ext
    · rfl
    · simp only
      omega
  · simp only [gapStep,hwidth,hg,if_false]

#print axioms gapStep_of_carry_transport

end X07AdaptiveZeros.ZeroPaddingGap
