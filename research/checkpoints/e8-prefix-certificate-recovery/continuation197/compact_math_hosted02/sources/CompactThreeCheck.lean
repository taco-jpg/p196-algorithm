import CompactCompatibility

/-! Three compatible original compact laps, with literal closure only after
the third lap, give the original trial certificate at every positive reserve. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def compactThreeCheck (u : Nat) (C : List Nat) : Bool :=
  let r0 := compactRun u C 80
  let r1 := compactRun u r0.1 80
  let r2 := compactRun u r1.1 80
  r0.2 && r1.2 && r2.2 && decide (r2.1 = C)

/-- Three compatible laps with the original core returned at the end
satisfy the existing original trial predicate. -/
theorem compactThreeCheck_trial {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : compactThreeCheck u C = true) :
    trial (replaceCore u periodicDonor C) = true := by
  let r0 := compactRun u C 80
  let r1 := compactRun u r0.1 80
  let r2 := compactRun u r1.1 80
  change (r0.2 && r1.2 && r2.2 && decide (r2.1 = C)) = true at h
  have hc : r0.2 = true ∧ r1.2 = true ∧ r2.2 = true ∧ r2.1 = C := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  have h0 : Lap (replaceCore u periodicDonor C)
      (replaceCore u periodicDonor r0.1) :=
    compactRun_compatible_lap hu hc.1
  have h1 : Lap (replaceCore u periodicDonor r0.1)
      (replaceCore u periodicDonor r1.1) :=
    compactRun_compatible_lap hu hc.2.1
  have h2 : Lap (replaceCore u periodicDonor r1.1)
      (replaceCore u periodicDonor r2.1) :=
    compactRun_compatible_lap hu hc.2.2.1
  rw [hc.2.2.2] at h2
  exact (trial_laps (replaceCore u periodicDonor C)).mpr
    ⟨replaceCore u periodicDonor r0.1,
      replaceCore u periodicDonor r1.1, h0, h1, h2⟩

/-- The existing three-lap certificate supplies positivity, the original
Lychrel property, and the exact 240-step return at every reserve q ≥ 1. -/
theorem compactThreeCheck_seed {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : compactThreeCheck u C = true) (q : Nat) (hq : 1 ≤ q) :
    0 < val 10 (template 0 q (replaceCore u periodicDonor C)) ∧
    Lychrel 10 (val 10 (template 0 q (replaceCore u periodicDonor C))) ∧
    wordIter 240 (template 0 q (replaceCore u periodicDonor C)) =
      template 0 (q+3) (replaceCore u periodicDonor C) := by
  have ht := compactThreeCheck_trial hu h
  exact ⟨(trial_seed ht q hq).1, (trial_seed ht q hq).2,
    trial_actual ht q hq⟩

#print axioms compactThreeCheck_trial
#print axioms compactThreeCheck_seed
end Rec0Rotation
