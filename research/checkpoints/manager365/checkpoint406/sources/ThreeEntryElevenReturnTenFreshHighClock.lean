import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighHistory

/-!
SOURCE_ONLY_UNCOMPILED.
The retained fresh9 record already has actual width at least5.
The first three actual widths are3,3,4, so its actual clock is at least3.
This supplies the old high-history theorem's clock input without adding a
new first-hit premise, row, width, event or occurrence.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighClock

open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighHistory

set_option autoImplicit false
set_option Elab.async false

theorem same_ten_fresh_high_history_intrinsic
    (a s r W bit : Nat) (past : TenTwoPastAt s r W)
    (held : TenFreshNineFourthAt a s r W)
    (bitBound : bit<2) (third : ActualColumns a 2=11+bit) :
    TenFreshHighHistoryAt a s r W bit := by
  have room : 5≤ActualWidth a := held.1.1.2.1
  have clock : 3≤a := by
    apply Classical.byContradiction
    intro notLate
    have early : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases early with rfl | rfl | rfl
    · have initial : ActualWidth 0=3 := rfl
      omega
    · have initial : ActualWidth 1=3 := by decide
      omega
    · have initial : ActualWidth 2=4 := by decide
      omega
  exact same_ten_fresh_high_history a s r W bit past held clock bitBound third

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighClock
