import P196.CarrySwitchOriginalContactForward
import P196.CarrySwitchOriginalProfileGrowth

/-! Quantitative growth for every cofinal actual full Candidate cycle.
Finite actual windows are obtained from the existing supplied-reserve
forward theorem. No greatest-rank or low-switch premise is introduced.
The original width scheduler and already proved period arithmetic are reused.
SOURCE_ONLY_UNCOMPILED; the ContactForward dependency is pending original33. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth

open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes CommonWindow realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalContactForward (supplied_reserve_forward_window)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem actual_profile_common_windows
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (S T K : Nat) :
    ∃ n, T≤n ∧ CommonWindow q L threshold profileSuccessor c S K n := by
  let R : Nat := max T (max K 1+2*S)
  obtain ⟨n,hn,hControl,hCoordinates⟩ := hc R
  have hStart : Realizes q L threshold c (max K 1+2*S) n :=
    realizes_downward q L threshold c (max K 1+2*S) R n
      (Nat.le_max_right T (max K 1+2*S)) ⟨hControl,hCoordinates⟩
  have hLate : T≤n :=
    Nat.le_trans (Nat.le_max_left T (max K 1+2*S)) hn
  exact ⟨n,hLate,supplied_reserve_forward_window
    q L threshold ha c K S n hStart⟩

theorem actual_profile_growth_count_bounds
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (t : Nat) :
    t≤4*profileGrowthCount c t+4 ∧
      2*profileGrowthCount c t≤t+3 := by
  obtain ⟨n,_hn,hWindow⟩ :=
    actual_profile_common_windows q L threshold ha c hc t 0 0
  have hDrift := common_window_width_drift q L threshold ha c t 0 n hWindow
  have hBounds := original_window_width_bounds q L n t ha
  omega

theorem actual_profile_period_growth
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c) :
    0<profileGrowthCount c p ∧
      profileGrowthCount c p % 2=0 ∧
      2*profileGrowthCount c p≤p ∧
      p≤4*profileGrowthCount c p ∧ 4≤p := by
  have hLong := actual_profile_growth_count_bounds
    q L threshold ha c hc (p*5)
  have hCount := profile_growth_count_period_mul c p 5 hReturn
  rw [hCount] at hLong
  obtain ⟨n,_hn,hWindow⟩ :=
    actual_profile_common_windows q L threshold ha c hc p 0 0
  have hEven := (common_window_period_drift
    q L threshold ha c p 0 n hWindow hReturn).2.1
  have hPositive : 0<profileGrowthCount c p := by omega
  have hUpper : 2*profileGrowthCount c p≤p := by omega
  have hLower : p≤4*profileGrowthCount c p := by omega
  exact ⟨hPositive,hEven,hUpper,hLower,by omega⟩

#print axioms actual_profile_common_windows
#print axioms actual_profile_growth_count_bounds
#print axioms actual_profile_period_growth

end N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth
