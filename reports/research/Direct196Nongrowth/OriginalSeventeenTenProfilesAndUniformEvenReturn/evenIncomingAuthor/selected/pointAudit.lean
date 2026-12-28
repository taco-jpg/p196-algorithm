import P196.Direct196Nongrowth.EvenExitIncomingSmallReturn

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth.EvenExitIncomingSmallReturn

example
    (p u : Nat → Nat) (N j : Nat)
    (hp : Admissible N p) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hRoom : 0 < j ∧ j + 2 < N)
    (hPrevious : p j = 9) (hLower : carry p (j + 1) = 0)
    (hBack : backCarry p N j = 1)
    (hNextBack : backCarry p N (j + 1) = 1)
    (hReturn : P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn u (N + 1) j) :
    IncomingSmallReturn p u N j := by
  exact P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.even_exit_incoming_small_return p u N j hp hGrow hMap hRoom hPrevious hLower hBack hNextBack hReturn

#print axioms P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.even_exit_incoming_small_return
