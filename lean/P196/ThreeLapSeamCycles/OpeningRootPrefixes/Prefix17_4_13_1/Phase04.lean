import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_1.Phase00

namespace N228RootPrefix174131
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked4 : stepCheck (tableFrame 4) extra4 prefixes5 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes4 extra4 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes5 extra5 Z
      (N228RootPrefix174139.step4 Q Z hE hOld)
  · exact transfer (tableFrame 4) extra4 prefixes5 Q Z
      (by decide) (by decide) (by decide) checked4 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked5 : stepCheck (tableFrame 5) extra5 prefixes6 = true := by
  decide +kernel

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes5 extra5 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes6 extra6 Z
      (N228RootPrefix174139.step5 Q Z hE hOld)
  · exact transfer (tableFrame 5) extra5 prefixes6 Q Z
      (by decide) (by decide) (by decide) checked5 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked6 : stepCheck (tableFrame 6) extra6 prefixes7 = true := by
  decide +kernel

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes6 extra6 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes7 extra7 Z
      (N228RootPrefix174139.step6 Q Z hE hOld)
  · exact transfer (tableFrame 6) extra6 prefixes7 Q Z
      (by decide) (by decide) (by decide) checked6 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked7 : stepCheck (tableFrame 7) extra7 prefixes8 = true := by
  decide +kernel

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes7 extra7 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes8 extra8 Z
      (N228RootPrefix174139.step7 Q Z hE hOld)
  · exact transfer (tableFrame 7) extra7 prefixes8 Q Z
      (by decide) (by decide) (by decide) checked7 hNew hE

#print axioms checked4
#print axioms checked5
#print axioms checked6
#print axioms checked7
end N228RootPrefix174131
