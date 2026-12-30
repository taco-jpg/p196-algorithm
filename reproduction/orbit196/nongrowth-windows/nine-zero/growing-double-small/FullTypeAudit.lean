import P196.Orbit196.NongrowthWindows.NineZero.GrowingDoubleSmall

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth

example (e d u : Nat → Nat) (N i : Nat)
    (he : Admissible N e) (hd : Admissible (N+1) d)
    (hu : Admissible (N+1) u) (hi : i+1<N)
    (hEGrow : carry e N=1) (hDNG : carry d (N+1)=0)
    (hED : nextColumns e N (i+1)=d (i+1))
    (hDU : nextColumns d (N+1) (i+1)=u (i+1))
    (hENine : e i=9) (hEBack : backCarry e N i=0)
    (hDLow : carry d (i+1)=0)
    (hDBack : backCarry d (N+1) (i+1)=0)
    (hUBack : backCarry u (N+1) (i+1)=0) : False := by
  exact @P196.Direct196Nongrowth.GrowingNineZeroDoubleSmall.growing_nine_zero_double_small_impossible e d u N i he hd hu hi hEGrow hDNG hED hDU hENine hEBack hDLow hDBack hUBack

#print axioms P196.Direct196Nongrowth.GrowingNineZeroDoubleSmall.growing_nine_zero_double_small_impossible
