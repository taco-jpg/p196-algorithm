import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_1.Phase04

namespace N228RootPrefix174131
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked8 : stepCheck (tableFrame 8) extra8 prefixes9 = true := by
  decide +kernel

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes8 extra8 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes9 extra9 Z
      (N228RootPrefix174139.step8 Q Z hE hOld)
  · exact transfer (tableFrame 8) extra8 prefixes9 Q Z
      (by decide) (by decide) (by decide) checked8 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked9 : stepCheck (tableFrame 9) extra9 prefixes10 = true := by
  decide +kernel

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes9 extra9 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes10 extra10 Z
      (N228RootPrefix174139.step9 Q Z hE hOld)
  · exact transfer (tableFrame 9) extra9 prefixes10 Q Z
      (by decide) (by decide) (by decide) checked9 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked10 : stepCheck (tableFrame 10) extra10 prefixes11 = true := by
  decide +kernel

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes10 extra10 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes11 extra11 Z
      (N228RootPrefix174139.step10 Q Z hE hOld)
  · exact transfer (tableFrame 10) extra10 prefixes11 Q Z
      (by decide) (by decide) (by decide) checked10 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked11 : stepCheck (tableFrame 11) extra11 prefixes12 = true := by
  decide +kernel

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes11 extra11 Q hp with hOld | hNew
  · exact N228RootPrefix174139.step11 Q Z hE hOld
  · exact transfer (tableFrame 11) extra11 prefixes12 Q Z
      (by decide) (by decide) (by decide) checked11 hNew hE

#print axioms checked8
#print axioms checked9
#print axioms checked10
#print axioms checked11
end N228RootPrefix174131
