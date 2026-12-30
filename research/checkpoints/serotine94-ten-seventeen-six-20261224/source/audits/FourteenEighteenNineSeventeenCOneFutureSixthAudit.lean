import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureSixth
set_option autoImplicit false
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FourteenEighteenNineSeventeenSevenOlder
open Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureSixth
#check (fifth_chain_reflected_one :
  ∀ (R Q P N A B C : Nat), R ≤ 1 → A ≤ 1 → B ≤ 1 → C ≤ 1 →
    Q = R % 10 + (R + A) % 10 →
    P = (Q + 1) % 10 + (Q + B) % 10 →
    N = (P + 1) % 10 + (P + C) % 10 →
    (N = 7 ∨ N = 16) → A = 1)
#check (physical_c_one_future_sixth_impossible :
  ∀ (s r q p n m k h : Nat → Nat) (LS LR LQ LP LN LM LK LH : Nat),
    FourteenEighteenNineSeventeenSevenOlderData s r q p n m k h
      LS LR LQ LP LN LM LK LH →
    s 2 = 16 → s 3 = 0 → carry s 4 = 0 → s 4 ≤ 1 →
    carry s (LS - 4) = 0 → carry s 5 = 0 → s 5 ≤ 1 →
    carry s (LS - 5) = 0 → False)
#print axioms fifth_chain_reflected_one
#print axioms physical_c_one_future_sixth_impossible
