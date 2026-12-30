import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_1.Data

namespace N228RootPrefix174131
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked0 : stepCheck (tableFrame 0) extra0 prefixes1 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes0 extra0 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes1 extra1 Z
      (N228RootPrefix174139.step0 Q Z hE hOld)
  · exact transfer (tableFrame 0) extra0 prefixes1 Q Z
      (by decide) (by decide) (by decide) checked0 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked1 : stepCheck (tableFrame 1) extra1 prefixes2 = true := by
  decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes1 extra1 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes2 extra2 Z
      (N228RootPrefix174139.step1 Q Z hE hOld)
  · exact transfer (tableFrame 1) extra1 prefixes2 Q Z
      (by decide) (by decide) (by decide) checked1 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked2 : stepCheck (tableFrame 2) extra2 prefixes3 = true := by
  decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes2 extra2 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes3 extra3 Z
      (N228RootPrefix174139.step2 Q Z hE hOld)
  · exact transfer (tableFrame 2) extra2 prefixes3 Q Z
      (by decide) (by decide) (by decide) checked2 hNew hE

/-- Only the new saved source rows are checked; old rows use the prior theorem. -/
theorem checked3 : stepCheck (tableFrame 3) extra3 prefixes4 = true := by
  decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z := by
  rcases prefix_union_cases N228RootPrefix174139.prefixes3 extra3 Q hp with hOld | hNew
  · exact prefix_union_left N228RootPrefix174139.prefixes4 extra4 Z
      (N228RootPrefix174139.step3 Q Z hE hOld)
  · exact transfer (tableFrame 3) extra3 prefixes4 Q Z
      (by decide) (by decide) (by decide) checked3 hNew hE

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
end N228RootPrefix174131
