import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_15.Phase04

namespace N228RootPrefix1741315
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem checked8 : stepCheck (tableFrame 8) prefixes8 prefixes9 = true := by
  decide +kernel

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z
    (by decide) (by decide) (by decide) checked8 hp hE

theorem checked9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  decide +kernel

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z
    (by decide) (by decide) (by decide) checked9 hp hE

theorem checked10 : stepCheck (tableFrame 10) prefixes10 prefixes11 = true := by
  decide +kernel

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) prefixes10 prefixes11 Q Z
    (by decide) (by decide) (by decide) checked10 hp hE

theorem checked11 : stepCheck (tableFrame 11) prefixes11 prefixes12 = true := by
  decide +kernel

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) prefixes11 prefixes12 Q Z
    (by decide) (by decide) (by decide) checked11 hp hE

#print axioms checked8
#print axioms checked9
#print axioms checked10
#print axioms checked11
end N228RootPrefix1741315
