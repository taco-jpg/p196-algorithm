import P196.CarrySwitchOriginalActualCycleGrowth
namespace N152CarrySeparation.CarrySwitchOriginalActualCycleGrowthImportedPublicTypes
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (CommonWindow)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth (profileGrowthCount)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (S T K : Nat) :
    ∃ n, T≤n ∧ CommonWindow q L threshold profileSuccessor c S K n :=
  @N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth.actual_profile_common_windows q L threshold ha c hc S T K

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (t : Nat) :
    t≤4*profileGrowthCount c t+4 ∧
      2*profileGrowthCount c t≤t+3 :=
  @N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth.actual_profile_growth_count_bounds q L threshold ha c hc t

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c) :
    0<profileGrowthCount c p ∧
      profileGrowthCount c p % 2=0 ∧
      2*profileGrowthCount c p≤p ∧
      p≤4*profileGrowthCount c p ∧ 4≤p :=
  @N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth.actual_profile_period_growth q L threshold ha c hc p hp hReturn

#print axioms N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth.actual_profile_common_windows
#print axioms N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth.actual_profile_growth_count_bounds
#print axioms N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth.actual_profile_period_growth

end N152CarrySeparation.CarrySwitchOriginalActualCycleGrowthImportedPublicTypes
