import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_17.Phase00

namespace N228RootPrefix1741317
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem checked4 :
    stepCheck (tableFrame 4) prefixes4 prefixes5 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z
    (by decide) (by decide) (by decide) checked4 hp hE

theorem checked5 :
    stepCheck (tableFrame 5) prefixes5 prefixes6 = true := by
  decide +kernel

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z
    (by decide) (by decide) (by decide) checked5 hp hE

theorem checked6 :
    stepCheck (tableFrame 6) prefixes6 prefixes7 = true := by
  decide +kernel

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z
    (by decide) (by decide) (by decide) checked6 hp hE

theorem checked7 :
    stepCheck (tableFrame 7) prefixes7 prefixes8 = true := by
  decide +kernel

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) prefixes7 prefixes8 Q Z
    (by decide) (by decide) (by decide) checked7 hp hE

#print axioms checked4
#print axioms checked5
#print axioms checked6
#print axioms checked7
end N228RootPrefix1741317
