import IncomingTwentyoneRepair
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false

example
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 23 ≤ W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP20 : P 20 = 4) (hPl21 : carry P 21 = 0)
    (hP21lo : 1 ≤ P 21) :
    4 ≤ U 21 ∧ U 21 ≠ 4 ∧ (U 21 = 5 → U 22 ≤ 11) := P196.Research.Fourteen62IncomingRepair.incoming_twentyone_bounds P U W hP hW hGrowP hPU hP20 hPl21 hP21lo
#print axioms P196.Research.Fourteen62IncomingRepair.incoming_twentyone_bounds
