import P196.CarrySwitchOriginalActualProfilePositiveRank

open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example :
  ((q : Nat → Nat) → (L threshold : Nat) →
    (ha : FoldedDecimal.Admissible L q) → (c : Candidate) →
    (hc : ActualProfile q L threshold c) →
    0 < N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c) :=
  @N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank.actual_profile_rank_pos

#print axioms N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank.actual_profile_rank_pos
