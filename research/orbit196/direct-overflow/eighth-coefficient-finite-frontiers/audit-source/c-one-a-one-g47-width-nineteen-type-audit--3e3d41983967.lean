import P196.Direct196Overflow.COneAOneG47WidthNineteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG47PairedHistory
set_option autoImplicit false

example (t n H J : Nat) (d h j : Nat → Nat)
    (history : G47PairedHistoryAt t n H J d h j) :
    G47PairedHistoryAt t n H J d h j ∧ 19≤n ∧ 31≤t :=
  Direct196Overflow.COneAOneG47WidthNineteen.actual_g47_width_clock t n H J d h j history
#print axioms Direct196Overflow.COneAOneG47WidthNineteen.actual_g47_width_clock
