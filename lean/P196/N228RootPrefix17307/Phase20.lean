import P196.N228RootPrefix17307.Data

namespace N228RootPrefix17307
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem check20 : stepCheck (tableFrame 20) prefixes20 prefixes21 = true := by
  decide +kernel

theorem step20 (Q Z : List Nat) (hE : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  transfer (tableFrame 20) prefixes20 prefixes21 Q Z (by decide)
    (by decide) (by decide) check20 hp hE

theorem check21 : stepCheck (tableFrame 21) prefixes21 prefixes22 = true := by
  decide +kernel

theorem step21 (Q Z : List Nat) (hE : Accept (tableFrame 21) Q Z)
    (hp : HasPrefix prefixes21 Q) : HasPrefix prefixes22 Z :=
  transfer (tableFrame 21) prefixes21 prefixes22 Q Z (by decide)
    (by decide) (by decide) check21 hp hE

theorem check22 : stepCheck (tableFrame 22) prefixes22 prefixes23 = true := by
  decide +kernel

theorem step22 (Q Z : List Nat) (hE : Accept (tableFrame 22) Q Z)
    (hp : HasPrefix prefixes22 Q) : HasPrefix prefixes23 Z :=
  transfer (tableFrame 22) prefixes22 prefixes23 Q Z (by decide)
    (by decide) (by decide) check22 hp hE

#print axioms step22
end N228RootPrefix17307
