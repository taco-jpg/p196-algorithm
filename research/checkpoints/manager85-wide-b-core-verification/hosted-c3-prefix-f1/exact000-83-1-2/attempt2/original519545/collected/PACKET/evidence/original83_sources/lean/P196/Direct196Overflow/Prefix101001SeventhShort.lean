import P196.Direct196Overflow.Prefix101001SeventhShortSlices0
import P196.Direct196Overflow.Prefix101001SeventhShortSlices1
import P196.Direct196Overflow.Prefix101001SeventhShortSlices2
import P196.Direct196Overflow.Prefix101001SeventhShortSlices3
import P196.Direct196Overflow.Prefix101001SeventhShortSlices4
import P196.Direct196Overflow.Prefix101001SeventhShortSlices5
import P196.Direct196Overflow.Prefix101001SeventhShortSlices6
import P196.Direct196Overflow.Prefix101001SeventhShortSlices7
import P196.Direct196Overflow.Prefix101001SeventhShortSlices8
import P196.Direct196Overflow.Prefix101001SeventhShortSlices9

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR
open SevenColumn.Certificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem short0_checked : (symWords 0).all (shortOKC tree)=true := by
  decide +kernel

theorem short1_checked : (symWords 1).all (shortOKC tree)=true := by
  decide +kernel

theorem short2_checked : (symWords 2).all (shortOKC tree)=true := by
  decide +kernel

theorem short3_checked : (symWords 3).all (shortOKC tree)=true := by
  decide +kernel

theorem short4_checked : (symWords 4).all (shortOKC tree)=true := by
  decide +kernel

theorem short5_checked : (symWords 5).all (shortOKC tree)=true := by
  apply all_short_of_slices 5 (by decide)
  intro a ha
  have hc : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact short5_slice00
  · exact short5_slice01
  · exact short5_slice02
  · exact short5_slice03
  · exact short5_slice04
  · exact short5_slice05
  · exact short5_slice06
  · exact short5_slice07
  · exact short5_slice08
  · exact short5_slice09
  · exact short5_slice10
  · exact short5_slice11
  · exact short5_slice12
  · exact short5_slice13
  · exact short5_slice14
  · exact short5_slice15
  · exact short5_slice16
  · exact short5_slice17
  · exact short5_slice18

theorem short6_checked : (symWords 6).all (shortOKC tree)=true := by
  apply all_short_of_slices 6 (by decide)
  intro a ha
  have hc : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact short6_slice00
  · exact short6_slice01
  · exact short6_slice02
  · exact short6_slice03
  · exact short6_slice04
  · exact short6_slice05
  · exact short6_slice06
  · exact short6_slice07
  · exact short6_slice08
  · exact short6_slice09
  · exact short6_slice10
  · exact short6_slice11
  · exact short6_slice12
  · exact short6_slice13
  · exact short6_slice14
  · exact short6_slice15
  · exact short6_slice16
  · exact short6_slice17
  · exact short6_slice18

theorem short_closed : ShortClosed 7 (R tree) := by
  apply shortClosed_of_widths
  intro n hn
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact short0_checked
  · exact short1_checked
  · exact short2_checked
  · exact short3_checked
  · exact short4_checked
  · exact short5_checked
  · exact short6_checked

#print axioms short_closed
end Direct196Overflow.Prefix101001Seventh
