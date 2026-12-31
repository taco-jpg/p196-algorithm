import P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn
import P196.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded

/-! SOURCE_ONLY_UNCOMPILED.
The existing late110 history supplies the SAME canonical S row at t-3.
Its own width is at least ten and its own clock is at least ninety-nine.
The separate pending S exclusion therefore applies under the original
102 <= t entrance guard. No inverse table or inherited proof is repeated.
-/
namespace Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

theorem actual_four_fourteen_fourteen_fifteen_eleven_late_impossible
    (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 102≤t)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[4,14,14,15,11]) : False := by
  have history :=
    _root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn.actual_four_fourteen_fourteen_fifteen_eleven_late_history
      t L d room late can head
  unfold _root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn.FourFourteenFourteenFifteenElevenLateEarlierAt at history
  rcases history with ⟨_,_,_,_,y,z,s,K,R,N,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    canS,_,_,wideS,clockS,_,_,_,headS,_⟩
  exact
    _root_.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded.actual_five_twelve_ten_twelve_nine_impossible
      (t-3) N s (by omega) (by omega) canS headS

end Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded
#print axioms Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded.actual_four_fourteen_fourteen_fifteen_eleven_late_impossible
