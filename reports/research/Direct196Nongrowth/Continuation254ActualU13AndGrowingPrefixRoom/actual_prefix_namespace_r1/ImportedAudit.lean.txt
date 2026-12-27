import P196.Direct196Nongrowth.ElevenSixFourteenActualGrowingSeventeenZeroRoom
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open DecimalZeroGap
open P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6≤L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]=[1,7,15,11,6,14])
    (f a : Nat → Nat) (F A : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A) (v : Nat)
    (hRoom : v+2<A) (hSeventeen : columnSum a A (v+1)=17)
    (hZero : columnSum a A (v+2)=0) :
    columnSum f F v=7 ∧ columnSum f F (v+1)=9 ∧ columnSum f F (v+2)=10 ∧
    carry (columnSum f F) (v+1)=0 ∧ carry (columnSum f F) (v+2)=0 ∧
    carry (columnSum f F) (v+3)=1 ∧
    backCarry (columnSum f F) F v=0 ∧ backCarry (columnSum f F) F (v+1)=1 ∧
    backCarry (columnSum f F) F (v+2)=1 ∧
    v+2<F ∧ 5≤v ∧ v+7<F ∧
    (columnSum a A v=11 → 6≤v ∧
      columnSum f F (v-1)=4+9*carry (columnSum f F) v ∧
      backCarry (columnSum f F) F (v-1)=carry (columnSum f F) v) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenActualGrowingSeventeenZeroRoom.actual196_eleven_six_growing_seventeen_zero_room t d L hd hL hp f a F A hf ha v hRoom hSeventeen hZero

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenActualGrowingSeventeenZeroRoom.actual196_eleven_six_growing_seventeen_zero_room
