import P196.Direct196Overflow.Prefix101001SeventhData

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
  decide +kernel

theorem short6_checked : (symWords 6).all (shortOKC tree)=true := by
  decide +kernel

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
