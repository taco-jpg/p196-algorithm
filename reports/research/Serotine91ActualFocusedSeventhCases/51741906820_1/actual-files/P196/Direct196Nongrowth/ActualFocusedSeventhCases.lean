import P196.Direct196Nongrowth.Future0001000SeventhBridge
import P196.Direct196Nongrowth.ActualTenNineEighthBridge
import P196.Direct196Nongrowth.ActualElevenEighthBridge

/-!
A single current-row consequence of the five previously stated case endpoints.
The five-prefix membership remains an explicit hypothesis. The supplied
canonical digits, width, original 0001000 clock and palindrome time are unchanged.
-/
namespace P196.Direct196Nongrowth.ActualFocusedSeventhCases
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem actual196_0001000_current_seven
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000SeventhBridge.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 6 ∈
      [[1,7,15,10,9,8],[1,7,15,10,9,9],[1,7,15,11,4,5],[1,7,15,11,4,6],[1,7,15,11,4,7]]) :
    wordPrefix (columnSum d L) 7 ∈ [
      [1,7,15,10,9,8,3],
      [1,7,15,10,9,9,0],
      [1,7,15,10,9,9,1],
      [1,7,15,10,9,9,4],
      [1,7,15,10,9,9,8],
      [1,7,15,10,9,9,9],
      [1,7,15,11,4,5,3],
      [1,7,15,11,4,5,4],
      [1,7,15,11,4,5,5],
      [1,7,15,11,4,5,6],
      [1,7,15,11,4,5,9],
      [1,7,15,11,4,5,12],
      [1,7,15,11,4,5,13],
      [1,7,15,11,4,6,5],
      [1,7,15,11,4,6,6],
      [1,7,15,11,4,6,7],
      [1,7,15,11,4,6,8],
      [1,7,15,11,4,6,9]] := by
  have hseven : wordPrefix (columnSum d L) 7 =
      wordPrefix (columnSum d L) 6 ++ [columnSum d L 6] := by rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hcurrent
  rcases hcurrent with htenEight | htenNine | helevenFive | helevenSix | helevenSeven
  · have hvalue := Future0001000SeventhBridge.actual196_0001000_ten_eight_seventh
      t d L hd hL hclock hpal htenEight
    rw [hseven,htenEight,hvalue]
    simp
  · have hvalue := ActualTenNineEighthBridge.actual196_0001000_ten_nine_seventh
      t d L hd hL hclock hpal htenNine
    rw [hseven,htenNine]
    simpa using hvalue
  · have hvalue := ActualElevenEighthBridge.actual196_0001000_eleven_five_seventh
      t d L hd hL hclock hpal helevenFive
    rw [hseven,helevenFive]
    simpa using hvalue
  · have hvalue := ActualElevenEighthBridge.actual196_0001000_eleven_six_seventh
      t d L hd hL hclock hpal helevenSix
    rw [hseven,helevenSix]
    simpa using hvalue
  · exact False.elim
      (Future0001000SeventhBridge.actual196_0001000_no_eleven_seven
        t d L hd hL hclock hpal helevenSeven)

#print axioms actual196_0001000_current_seven
end P196.Direct196Nongrowth.ActualFocusedSeventhCases
