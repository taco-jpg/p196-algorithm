import CompactArbitraryCycle
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactArbitraryCycle
set_option autoImplicit false
set_option Elab.async false

example (u k : Nat) (F : Nat → List Nat) :
    compactCycleCheck u k F = true ↔
      0 < k ∧ F k = F 0 ∧
        ∀ j, j < k →
          (compactRun u (F j) 80).2 = true ∧
          (compactRun u (F j) 80).1 = F (j+1) :=
  compactCycleCheck_iff u k F

example {u k : Nat} {F : Nat → List Nat}
    (hu : u ≤ 19) (h : compactCycleCheck u k F = true)
    (q : Nat) (hq : 1 ≤ q) :
    wordIter (80*k) (template 0 q (replaceCore u periodicDonor (F 0))) =
      template 0 (q+k) (replaceCore u periodicDonor (F 0)) :=
  compactCycleCheck_return hu h q hq

example {u k : Nat} {F : Nat → List Nat}
    (hu : u ≤ 19) (h : compactCycleCheck u k F = true)
    (q : Nat) (hq : 80*k ≤ q) :
    0 < val 10 (template 0 q (replaceCore u periodicDonor (F 0))) ∧
      Lychrel 10 (val 10 (template 0 q (replaceCore u periodicDonor (F 0)))) ∧
      wordIter (80*k) (template 0 q (replaceCore u periodicDonor (F 0))) =
        template 0 (q+k) (replaceCore u periodicDonor (F 0)) :=
  compactCycleCheck_seed hu h q hq

example {u k : Nat} {F : Nat → List Nat}
    (hu : u ≤ 19) (h : compactCycleCheck u k F = true) :
    ∃ N, 0 < N ∧ Lychrel 10 N :=
  compactCycleCheck_exists_lychrel hu h

#print axioms Rec0Rotation.CompactArbitraryCycle.compactCycleCheck_iff
#print axioms Rec0Rotation.CompactArbitraryCycle.compactCycleCheck_return
#print axioms Rec0Rotation.CompactArbitraryCycle.compactCycleCheck_seed
#print axioms Rec0Rotation.CompactArbitraryCycle.compactCycleCheck_exists_lychrel
