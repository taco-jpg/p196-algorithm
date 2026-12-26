import P196.Boundaries.UniformCaps.UniformCapGluing.RightDirect228Reference

/-! An exact observation from the bounded direct228 run.
Checkpoint Gitblob: ce57e6c918c4e7f4122308778de237d2de555e11
Checkpoint SHA256: af93e530a73b609aded96fef8ef10ae67f5921d526dd1846531b46ba3f136a0f
This file claims only the displayed finite observation, never domain exhaustion or P196. -/
namespace N76RightDirect228ObservedRun01
open N76UniformCapGluing N76RightDirect228Reference
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- This root was evaluated by rememberBest; it is not the possibly unexamined next orbitRoot. -/
def examinedBest : List Nat := [18,14,2,2,17,13,7,14,9,7,6,8,13,5,15,0,5]

theorem examined_best_rejected :
    rightRowsB 0 (proposedRows examinedBest) = false := by
  decide +kernel

#print axioms examined_best_rejected
end N76RightDirect228ObservedRun01
