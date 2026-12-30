import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_17.Phase04

namespace N228RootPrefix1741317
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem checked8 :
    stepCheck (tableFrame 8) prefixes8 prefixes9 = true := by
  decide +kernel

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z
    (by decide) (by decide) (by decide) checked8 hp hE

theorem checked9 :
    stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  decide +kernel

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z
    (by decide) (by decide) (by decide) checked9 hp hE

#print axioms checked8
#print axioms checked9
end N228RootPrefix1741317
