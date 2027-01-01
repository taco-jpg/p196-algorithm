import P196.Direct196Overflow.COneAOneG47PairedHistory

/-!
SOURCE_ONLY_UNCOMPILED.
The supplied G47/H/J history alone excludes widths13 through19 by
its reflected-column equalities, odd-center restriction 和 opposite central carry cuts.
The entire history is retained; the stronger clock permits longer
actual predecessor chains without adding caller premises.
-/
namespace Direct196Overflow.COneAOneG47WidthTwenty
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG47PairedHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem actual_g47_width_clock
    (t n H J : Nat) (d h j : Nat → Nat)
    (history : G47PairedHistoryAt t n H J d h j) :
    G47PairedHistoryAt t n H J d h j ∧ 20≤n ∧ 33≤t := by
  have observed := history
  rcases observed with
    ⟨canG,canH,canJ,nextH,nextJ,mapH,mapJ,headG,room,clock,headH,
      zeroH,exactH,oneJ,exactJ,j0,jSixCuts,jSeven,jEight,hSeven,hEight,
      gSeven,gEight,remaining⟩
  rcases remaining with
    ⟨_hLow7,_hFar7,_hLow8,_hFar8,_hLow9,_hFar9,
      _jLow8,_jFar7,_jFar8,jLow9,jFar9,_gLow7,_gLow8,_gLow9,_gFar7,_gFar8⟩
  have adG := canonical_admissible _ _ _ canG
  have adJ := canonical_admissible _ _ _ canJ
  have gFour : columnSum d n 4=16 :=
    congrArg (fun w : List Nat => w.getD 4 0) headG
  have gFive : columnSum d n 5=16 :=
    congrArg (fun w : List Nat => w.getD 5 0) headG
  have strongerRoom : 20≤n := by
    by_cases large : 20≤n
    · exact large
    have casesWidth : n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 := by omega
    rcases casesWidth with hn | hn | hn | hn | hn | hn | hn
    · have symmetric := adG.2.2.2.1 4 (by omega)
      rw [show n-1-4=8 by omega,gFour,gEight] at symmetric
      omega
    · have symmetric := adG.2.2.2.1 5 (by omega)
      rw [show n-1-5=8 by omega,gFive,gEight] at symmetric
      omega
    · have symmetric := adJ.2.2.2.1 6 (by omega)
      rw [show J-1-6=7 by omega,jSeven] at symmetric
      rcases jSixCuts with ⟨six,_⟩ | ⟨fifteen,_⟩ <;> omega
    · have symmetric := adG.2.2.2.1 7 (by omega)
      rw [show n-1-7=8 by omega,gSeven,gEight] at symmetric
      omega
    · have symmetric := adJ.2.2.2.1 7 (by omega)
      rw [show J-1-7=8 by omega,jSeven,jEight] at symmetric
      omega
    · have center := adJ.2.2.2.2 8 (by omega) (by omega)
      rw [jEight] at center
      omega
    · have sameCut : J-9=9 := by omega
      rw [sameCut,jLow9] at jFar9
      omega
  obtain ⟨u,U,canU,lowerBound,upperBound⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique canG canU
  have strongerClock : 33≤t := by omega
  exact ⟨history,strongerRoom,strongerClock⟩

#print axioms actual_g47_width_clock
end Direct196Overflow.COneAOneG47WidthTwenty
