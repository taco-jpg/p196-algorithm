import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases

set_option autoImplicit false
set_option Elab.async false

example
    (b a : Nat → Nat) (B A : Nat)
    (hb : Admissible B b) (ha : Admissible A a)
    (hBA : nextWidth b B = A)
    (hba : ∀ i, i < A → nextColumns b B i = a i)
    (hW : 4 ≤ nextWidth a A)
    (h0 : nextColumns a A 0 = 10)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9) :
    TwoIncomingCases b a B A := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases.two_incoming_ten_five_nine_nine_cases b a B A hb ha hBA hba hW h0 h1 h2 h3
