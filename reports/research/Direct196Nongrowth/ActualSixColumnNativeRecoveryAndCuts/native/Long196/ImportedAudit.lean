import P196.Sprint.Agent02.Long196
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge CarryHistory SevenColumnProjection
open SevenColumn.Certificate Agent124.PrefixK Agent124.PrefixR Agent124.LeadOne Agent124.PrefixL
open Agent124.Forward Sprint.Agent02
example {k : Nat} (hk : 0 < k) {R : List Nat → Option Nat} (rows : RowsClosed k R)
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hkL : k ≤ L)
    (t r : Nat) (hend : R (wordPrefix (iterPairs q L t).2 k) = some r) : t ≤ r :=
  rank_long hk rows q L ha hkL t r hend
example : orbit 196 50 = N50 := orbit196_50
example : value d50 24 = N50 := value50
example : Canonical N50 d50 24 := canonical50
example {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 24)
    {R : List Nat → Option Nat} (rows : RowsClosed k R)
    (e : List Nat × Nat) (he : entryOK k R e = true) (hb : e.2 ≤ 49)
    (T : Nat) (hP : PalStartsL e.1 (orbit 196 T)) : False :=
  no_196_of_entry_long hk1 hk rows e he hb T hP
#print axioms Sprint.Agent02.rank_long
#print axioms Sprint.Agent02.orbit196_50
#print axioms Sprint.Agent02.value50
#print axioms Sprint.Agent02.canonical50
#print axioms Sprint.Agent02.no_196_of_entry_long
