import P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn

namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn.Audit

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn

set_option autoImplicit false
set_option Elab.async false

example
    (v c b a : Nat → Nat) (V C B A : Nat)
    (hv : Admissible V v) (hc : Admissible C c)
    (hb : Admissible B b) (ha : Admissible A a)
    (hVC : nextWidth v V = C)
    (hvc : ∀ i, i < C → nextColumns v V i = c i)
    (hCB : nextWidth c C = B)
    (hcb : ∀ i, i < B → nextColumns c C i = b i)
    (hBA : nextWidth b B = A)
    (hba : ∀ i, i < A → nextColumns b B i = a i)
    (hW : 4 ≤ nextWidth a A)
    (h0 : nextColumns a A 0 = 10)
    (h1 : nextColumns a A 1 = 14)
    (h2 : nextColumns a A 2 = 0)
    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 18) :
    FourIncomingReturn v c b a V C B A := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn.four_incoming_ten_fourteen_zero_return v c b a V C B A hv hc hb ha hVC hvc hCB hcb hBA hba hW h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn.four_incoming_ten_fourteen_zero_return

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn.Audit
