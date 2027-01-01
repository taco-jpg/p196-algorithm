import P196.Actual196NongrowthAdjacency.FourteenTwoFiveSixExclusion
import P196.Actual196NongrowthAdjacency.FiveSevenSevenNineElevenNineGrowingHistory
import P196.Actual196NongrowthAdjacency.TenFourteenFifteenNineTwoNineHistory
import P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSelectedSevenHistory

/-! SOURCE_ONLY_UNCOMPILED.
Compose the exact actual histories with the six-column exclusion.
No predecessor is reselected and no additional clock or width premise is
introduced. Pending source dependencies require their original native gate.
-/
namespace P196.Actual196NongrowthAdjacency.SelectedSevenBranchExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.FourteenTwoFiveSixExclusion
open P196.Actual196NongrowthAdjacency.FiveSevenSevenNineElevenNineGrowingHistory
open P196.Actual196NongrowthAdjacency.TenFourteenFifteenNineTwoNineHistory
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSelectedSevenHistory
set_option autoImplicit false
set_option Elab.async false

theorem actual_five_seven_seven_nine_eleven_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,9,11,9]) : False := by
  have history := actual_five_seven_seven_nine_eleven_nine_growing_history
    t W d room can word
  rcases history with
    ⟨_positive,_currentRoom,e,K,ce,_oneMore,_sourceRoom,_width,_columns,_mode,
      _head,_tail,wide,_currentWide,a,b,c,u,v,w,
      aBit,bBit,cBit,uBit,vBit,_wBit,source,_low,_high⟩
  exact actual_fourteen_two_five_six_impossible (t-1) K a b c u v e
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ce source

theorem actual_ten_fourteen_fifteen_nine_two_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,15,9,2,9]) : False := by
  have history := actual_ten_fourteen_fifteen_nine_two_nine_history t W d room can word
  rcases history with
    ⟨_can,_room,_positive,_wide,_word,e,ce,_ad,_mode,_width,_columns,_raw,source⟩
  exact actual_five_seven_seven_nine_eleven_nine_impossible (t-1) W e (by omega) ce source

theorem selected_seven_earlier_history_impossible
    (t W : Nat) (d : Nat → Nat)
    (history : SelectedSevenEarlierHistory t W d) : False := by
  rcases history with
    ⟨_earlier,_can,_room,_clock,_wide,_word,p,q,r,s,M,a,
      _canP,_canQ,_canR,canS,_adP,_adQ,_adR,_adS,roomM,_widthM,_aBound,
      _modeP,_modeQ,_modeR,_modeS,_widthP,_widthQ,_widthR,_widthS,
      _mapP,_mapQ,_mapR,_mapS,_wordP,_wordQ,_wordR,_wordS,
      _pL6,_pH6,_qL6,_qH6,_rL6,_rH6,_lowS,_highS,_aOne,selected⟩
  exact actual_ten_fourteen_fifteen_nine_two_nine_impossible (t-4) M s roomM canS selected

theorem actual_ten_twelve_twelve_nine_three_seven_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,12,12,9,3,7]) : False := by
  exact selected_seven_earlier_history_impossible t W d
    (actual_ten_twelve_twelve_nine_three_selected_seven_history t W d room can word)

#print axioms actual_five_seven_seven_nine_eleven_nine_impossible
#print axioms actual_ten_fourteen_fifteen_nine_two_nine_impossible
#print axioms selected_seven_earlier_history_impossible
#print axioms actual_ten_twelve_twelve_nine_three_seven_impossible
end P196.Actual196NongrowthAdjacency.SelectedSevenBranchExclusion
