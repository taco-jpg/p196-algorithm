import P196.Direct196Overflow.AZeroFourteenPrefixRoom

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow.AZeroFourteenPrefixRoom
open Direct196Overflow
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (W m k : Nat)
    (_ha : Admissible W q)
    (_hp : wordPrefix q (m+3) = [7,7] ++ List.replicate (m+1) 0)
    (_hk : k < W) (_h14 : q k = 14), m+3 ≤ k ∧ k+(m+3) < W :=
  @Direct196Overflow.AZeroFourteenPrefixRoom.sevens_zero_fourteen_room

#print axioms Direct196Overflow.AZeroFourteenPrefixRoom.sevens_zero_fourteen_room

example : ∀ (t L m k : Nat) (f g : Nat → Nat)
    (_hg : Canonical (orbit 196 (t-3)) g (L-1))
    (_hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f)
    (_hk : k < L-1) (_h14 : columnSum g (L-1) k = 14), m+3 ≤ k ∧ k+(m+3) < L-1 :=
  @Direct196Overflow.AZeroFourteenPrefixRoom.earlier_history_fourteen_room

#print axioms Direct196Overflow.AZeroFourteenPrefixRoom.earlier_history_fourteen_room

example : ∀ (q : Nat → Nat) (W m k v : Nat)
    (_ha : Admissible W q)
    (_hp : wordPrefix q (m+3) = [7,7] ++ List.replicate (m+1) 0)
    (_hk : k < W) (_hv : q k = v) (_hv7 : v ≠ 7) (_hv0 : v ≠ 0), m+3 ≤ k ∧ k+(m+3) < W :=
  @Direct196Overflow.AZeroFourteenPrefixRoom.sevens_zero_nonprefix_room

#print axioms Direct196Overflow.AZeroFourteenPrefixRoom.sevens_zero_nonprefix_room

example : ∀ (t L m k v : Nat) (f g : Nat → Nat)
    (_hg : Canonical (orbit 196 (t-3)) g (L-1))
    (_hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f)
    (_hk : k < L-1) (_hv : columnSum g (L-1) k = v)
    (_hv7 : v ≠ 7) (_hv0 : v ≠ 0), m+3 ≤ k ∧ k+(m+3) < L-1 :=
  @Direct196Overflow.AZeroFourteenPrefixRoom.earlier_history_nonprefix_room

#print axioms Direct196Overflow.AZeroFourteenPrefixRoom.earlier_history_nonprefix_room
