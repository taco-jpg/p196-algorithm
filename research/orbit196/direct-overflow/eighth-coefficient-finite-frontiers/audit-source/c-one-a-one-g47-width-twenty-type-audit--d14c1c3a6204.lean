import P196.Direct196Overflow.COneAOneG47WidthTwenty
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47WidthTwenty
set_option autoImplicit false
example (t n H J : Nat) (d h j : Nat → Nat)
    (history : G47PairedHistoryAt t n H J d h j) :
    G47PairedHistoryAt t n H J d h j ∧ 20≤n ∧ 33≤t :=
  Direct196Overflow.COneAOneG47WidthTwenty.actual_g47_width_clock t n H J d h j history
#print axioms Direct196Overflow.COneAOneG47WidthTwenty.actual_g47_width_clock
