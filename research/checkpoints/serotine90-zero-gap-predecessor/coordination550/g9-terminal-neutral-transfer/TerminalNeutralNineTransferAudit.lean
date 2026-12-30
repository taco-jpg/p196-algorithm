import P196.Direct196Nongrowth.TerminalNeutralNineTransfer

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalNeutralNineTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g : Nat → Nat) (N i : Nat)
    (hg : Admissible N g) (hPositive : 0 < i) (hi : i < N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hPrevious : g (i - 1) = 9) (hNine : g i = 9)
    (hState : TerminalNeutralNineState g N i)
    (hLow : nextColumns (nextColumns (nextColumns g N) (N + 1))
      (N + 1) i ≤ 9) :
    TerminalNeutralNineState g N i ∧
    (let e := nextColumns g N
     let b := nextColumns e (N + 1)
     e i = 9 ∧ b i = 9 ∧
     carry e (N - i) = 0 ∧ carry b (N - i) = 1 ∧
     TerminalNeutralNineState g N (i + 1)) := by
  exact physical_terminal_neutral_nine_step g N i hg hPositive hi hcG hcE hcB hPrevious hNine hState hLow

example
    (g : Nat → Nat) (N i : Nat)
    (hg : Admissible N g) (hPositive : 0 < i) (hi : i < N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hPrevious : g (i - 1) = 9) (hNine : g i = 9)
    (hState : (let e := nextColumns g N
       let b := nextColumns e (N + 1)
       carry g i = 0 ∧ carry g (N - i) = 1 ∧ carry e i = 1 ∧ carry b i = 0))
    (hLow : nextColumns (nextColumns (nextColumns g N) (N + 1))
      (N + 1) i ≤ 9) :
    (let e := nextColumns g N
       let b := nextColumns e (N + 1)
       carry g i = 0 ∧ carry g (N - i) = 1 ∧ carry e i = 1 ∧ carry b i = 0) ∧
    (let e := nextColumns g N
     let b := nextColumns e (N + 1)
     e i = 9 ∧ b i = 9 ∧
     carry e (N - i) = 0 ∧ carry b (N - i) = 1 ∧
     (let e := nextColumns g N
       let b := nextColumns e (N + 1)
       carry g (i + 1) = 0 ∧ carry g (N - (i + 1)) = 1 ∧
       carry e (i + 1) = 1 ∧ carry b (i + 1) = 0)) := by
  exact physical_terminal_neutral_nine_step g N i hg hPositive hi hcG hcE hcB hPrevious hNine hState hLow

#print axioms P196.Direct196Nongrowth.TerminalNeutralNineTransfer.physical_terminal_neutral_nine_step
