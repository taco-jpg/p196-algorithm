import P196.Direct196Nongrowth.Earlier100U18RankRestriction
set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier100U18RankRestriction

-- Full literal nine-input audit.
example (t W : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hW : 5 ≤ W)
    (hd : Canonical (orbit 196 t) d W)
    (h0 : columnSum d W 0 = 11)
    (h1 : columnSum d W 1 = 7)
    (h2 : columnSum d W 2 = 18) :
    (columnSum d W 3 = 0 →
      columnSum d W 4 ≤ 3 ∨ columnSum d W 4 = 10 ∨
        columnSum d W 4 = 11 ∨ columnSum d W 4 = 12) ∧
    (columnSum d W 3 = 9 → columnSum d W 4 ≤ 12) :=
  actual196_u18_fourth_fifth_restriction t W d ht hW hd h0 h1 h2

#print axioms actual196_u18_fourth_fifth_restriction
