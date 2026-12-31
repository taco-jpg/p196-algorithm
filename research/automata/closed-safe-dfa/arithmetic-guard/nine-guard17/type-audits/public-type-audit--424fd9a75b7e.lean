import P196.OriginalArithmeticGuard.OriginalNineInterior

namespace P196.OriginalArithmeticGuard.OriginalNineInterior.ImportedPublicTypes
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
set_option autoImplicit false
set_option Elab.async false

example : ∀ (overflow low high : Nat),
  State :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.nineState

example : ∀ (low high : Nat),
  Nat :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.nineDigit

example : ∀ (digit : Nat) (left right : List Nat)
    (c : Option Nat) (n : Nat),
  Agent107.FoldedTransducer.Word :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.blockWord

example : ∀ {s t : State}
    (hs : s.low ≤ 1) (he : Transition s 9 t),
  t = nineState s.overflow s.low s.high :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.nine_edge_state

example : ∀ (b low high : Nat) (hl : low ≤ 1) (hh : high ≤ 1),
  Transition (nineState b low high) 9 (nineState b low high) ∧
      emit (nineState b low high) 9 high = nineDigit low high :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.nine_loop

example : ∀ (low high : Nat) (hl : low ≤ 1) (hh : high ≤ 1),
  (low = 0 ∧ high = 0 ∧ nineDigit low high = 18) ∨
    (low ≠ high ∧ nineDigit low high = 9) ∨
    (low = 1 ∧ high = 1 ∧ nineDigit low high = 0) :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.nine_digit_cases

example : ∀ (b low high n : Nat) (hl : low ≤ 1) (hh : high ≤ 1),
  PairPath (nineState b low high) (List.replicate n 9)
      (List.replicate n (nineDigit low high)) (nineState b low high) :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.nine_path

example : ∀ (b low high n : Nat)
    (hb : b ≤ 1) (hl : low ≤ 1) (hh : high ≤ 1)
    (left right left' right' : List Nat) (c : Option Nat) (t : State)
    (hp : PairPath (initial b) left left' (nineState b low high))
    (hq : PairPath (nineState b low high) right right' t)
    (ht : Terminal t c),
  Ready (blockWord 9 left right c n) ∧
      stepWord (blockWord 9 left right c n) =
        blockWord (nineDigit low high) left'
          (right' ++ (terminalExtra t c).toList) (terminalCenter t c) n :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.nine_transfer

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i < L / 2) (hfirst : q i = 9),
  actualState L q (i + 1) =
      nineState (carry q L) (actualState L q i).low (actualState L q i).high :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.actual_nine_state

example : ∀ (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (i : Nat) (hi : i < width w / 2) (hfirst : columns w i = 9),
  actualState (width w) (columns w) (i + 1) =
      nineState (carry (columns w) (width w))
        (actualState (width w) (columns w) i).low
        (actualState (width w) (columns w) i).high :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.ready_nine_state

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i < L / 2)
    (hfirst : q i = 9) (n : Nat),
  Ready (blockWord 9 (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) ∧
    stepWord (blockWord 9 (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) =
      blockWord (nineDigit (actualState L q i).low (actualState L q i).high)
        (outputWindow L q 0 (i + 1))
        (outputWindow L q (i + 1) (L / 2 - (i + 1)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
        (terminalCenter (actualState L q (L / 2)) (inputCenter L q)) n :=
  P196.OriginalArithmeticGuard.OriginalNineInterior.actual_nine_insertion

#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.nine_edge_state
#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.nine_loop
#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.nine_digit_cases
#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.nine_path
#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.nine_transfer
#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.actual_nine_state
#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.ready_nine_state
#print axioms P196.OriginalArithmeticGuard.OriginalNineInterior.actual_nine_insertion

end P196.OriginalArithmeticGuard.OriginalNineInterior.ImportedPublicTypes
