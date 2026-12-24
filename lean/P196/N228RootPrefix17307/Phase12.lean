import P196.N228RootPrefix17307.Data

namespace N228RootPrefix17307
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem check12 : stepCheck (tableFrame 12) prefixes12 prefixes13 = true := by
  decide +kernel

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) prefixes12 prefixes13 Q Z (by decide)
    (by decide) (by decide) check12 hp hE

theorem check13 : stepCheck (tableFrame 13) prefixes13 prefixes14 = true := by
  decide +kernel

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) prefixes13 prefixes14 Q Z (by decide)
    (by decide) (by decide) check13 hp hE

theorem check14 : stepCheck (tableFrame 14) prefixes14 prefixes15 = true := by
  decide +kernel

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) prefixes14 prefixes15 Q Z (by decide)
    (by decide) (by decide) check14 hp hE

theorem check15 : stepCheck (tableFrame 15) prefixes15 prefixes16 = true := by
  decide +kernel

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) prefixes15 prefixes16 Q Z (by decide)
    (by decide) (by decide) check15 hp hE

#print axioms step15
end N228RootPrefix17307
