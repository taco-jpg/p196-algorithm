import P196.OriginalArithmeticGuard.OriginalScalarInterior

namespace P196.OriginalArithmeticGuard.OriginalScalarInteriorTypes

open P196.OriginalArithmeticGuard.OriginalScalarInterior
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The remaining original coefficient labels; 9 and 18 use existing rules. -/

example (digit : Nat) :
    Prop := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.ScalarLabel digit

example (digit : Nat) :
    Nat := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.scalarBit digit

example (digit : Nat) :
    Nat := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.scalarDigit digit

example (overflow digit : Nat) :
    State := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.scalarState overflow digit

example (digit : Nat) (hd : ScalarLabel digit) :
    ScalarLabel (scalarDigit digit) := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_label_next digit hd

example (b digit : Nat) (hd : ScalarLabel digit) :
    Transition (scalarState b digit) digit (scalarState b digit) ∧
      emit (scalarState b digit) digit (scalarBit digit) = scalarDigit digit := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_loop b digit hd

example {s t u : State} (digit : Nat)
    (hd : ScalarLabel digit) (hs : s.low ≤ 1)
    (hfirst : Transition s digit t) (hsecond : Transition t digit u) :
    t = scalarState s.overflow digit := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.two_scalar_state digit hd hs hfirst hsecond

example (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (digit : Nat) (hd : ScalarLabel digit)
    (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = digit) (hsecond : q (i + 1) = digit) :
    actualState L q (i + 1) = scalarState (carry q L) digit := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.actual_two_scalar L q ha digit hd i hi hfirst hsecond

example (b digit n : Nat) (hd : ScalarLabel digit) :
    PairPath (scalarState b digit) (List.replicate n digit)
      (List.replicate n (scalarDigit digit)) (scalarState b digit) := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_path b digit n hd

example (b digit n : Nat) (hb : b ≤ 1)
    (hd : ScalarLabel digit)
    (left right left' right' : List Nat) (center : Option Nat) (t : State)
    (hp : PairPath (initial b) left left' (scalarState b digit))
    (hq : PairPath (scalarState b digit) right right' t)
    (ht : Terminal t center) :
    Ready (blockWord digit left right center n) ∧
      stepWord (blockWord digit left right center n) =
        blockWord (scalarDigit digit) left'
          (right' ++ (terminalExtra t center).toList)
          (terminalCenter t center) n := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_transfer b digit n hb hd left right left' right' center t hp hq ht

example (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (digit : Nat) (hd : ScalarLabel digit)
    (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = digit) (hsecond : q (i + 1) = digit) (n : Nat) :
    Ready (blockWord digit (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) ∧
      stepWord (blockWord digit (inputWindow q 0 (i + 1))
        (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) =
        blockWord (scalarDigit digit) (outputWindow L q 0 (i + 1))
          (outputWindow L q (i + 1) (L / 2 - (i + 1)) ++
            (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
          (terminalCenter (actualState L q (L / 2)) (inputCenter L q)) n := by
  exact P196.OriginalArithmeticGuard.OriginalScalarInterior.actual_scalar_insertion L q ha digit hd i hi hfirst hsecond n

#print axioms P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_label_next
#print axioms P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_loop
#print axioms P196.OriginalArithmeticGuard.OriginalScalarInterior.two_scalar_state
#print axioms P196.OriginalArithmeticGuard.OriginalScalarInterior.actual_two_scalar
#print axioms P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_path
#print axioms P196.OriginalArithmeticGuard.OriginalScalarInterior.scalar_transfer
#print axioms P196.OriginalArithmeticGuard.OriginalScalarInterior.actual_scalar_insertion

end P196.OriginalArithmeticGuard.OriginalScalarInteriorTypes
