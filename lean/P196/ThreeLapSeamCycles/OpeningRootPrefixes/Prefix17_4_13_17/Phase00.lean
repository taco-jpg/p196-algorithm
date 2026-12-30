import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_17.Data
import P196.SeamPeriod152.CarrySeparation.ShortRenewalGate
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228RootPrefix1741317
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem checked0 :
    stepCheck (tableFrame 0) prefixes0 prefixes1 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z
    (by decide) (by decide) (by decide) checked0 hp hE

theorem checked1 :
    stepCheck (tableFrame 1) prefixes1 prefixes2 = true := by
  decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z
    (by decide) (by decide) (by decide) checked1 hp hE

theorem checked2 :
    stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z
    (by decide) (by decide) (by decide) checked2 hp hE

theorem checked3 :
    stepCheck (tableFrame 3) prefixes3 prefixes4 = true := by
  decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z
    (by decide) (by decide) (by decide) checked3 hp hE

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
end N228RootPrefix1741317
