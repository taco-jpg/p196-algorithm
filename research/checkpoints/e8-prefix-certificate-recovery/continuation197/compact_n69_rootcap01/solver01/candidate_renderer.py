"""Render the literal n69/r32 one-lap candidate using original CompactCheck.
No solver, arithmetic orbit, compiler, or provider execution occurs here.
"""
import json

def lean_candidate(candidate):
    coefficients = candidate["initial_coefficients"]
    if (len(coefficients) != 69 or
        any(type(x) is not int or not 0 <= x <= 18 for x in coefficients) or
        coefficients != list(reversed(coefficients))):
        raise ValueError("The fixed n69 candidate must be symmetric with coefficients0..18")
    literal = json.dumps(coefficients, separators=(",", ":"))
    return """import CompactCheck

/- Computational candidate only. Original strict compilation, same-object replay,
   and full imported type/axiom audit remain pending. No literal196 entry claim. -/
namespace Rec0Rotation.FixedRootCapCandidate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def candidateCore : List Nat := """ + literal + """

theorem witness : Rec0Rotation.compactCheck 0 candidateCore = true := by
  decide +kernel

theorem seed (q : Nat) (hq : 1 ≤ q) :
    0 < Agent120.Neutral.val 10
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) ∧
    Agent120.Neutral.Lychrel 10
      (Agent120.Neutral.val 10
        (P8UniversalPump.template 0 q
          (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore))) ∧
    P8UniversalPump.wordIter 80
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) =
    P8UniversalPump.template 0 (q+1)
      (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore) := by
  exact Rec0Rotation.compact_seed (u := 0) (C := candidateCore)
    (by decide) witness q hq

#print axioms witness
#print axioms seed
end Rec0Rotation.FixedRootCapCandidate
"""

def lean_candidate_audit():
    return """import Candidate

/- Imported full types; original candidate compilation must precede this audit. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.all true

open Rec0Rotation.FixedRootCapCandidate

example : Rec0Rotation.compactCheck 0 candidateCore = true := witness
example (q : Nat) (hq : 1 ≤ q) :
    0 < Agent120.Neutral.val 10
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) ∧
    Agent120.Neutral.Lychrel 10
      (Agent120.Neutral.val 10
        (P8UniversalPump.template 0 q
          (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore))) ∧
    P8UniversalPump.wordIter 80
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) =
    P8UniversalPump.template 0 (q+1)
      (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore) := seed q hq

#print Rec0Rotation.FixedRootCapCandidate.witness
#print Rec0Rotation.FixedRootCapCandidate.seed
#print axioms Rec0Rotation.FixedRootCapCandidate.witness
#print axioms Rec0Rotation.FixedRootCapCandidate.seed
"""
