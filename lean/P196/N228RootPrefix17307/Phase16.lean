import P196.N228RootPrefix17307.Data

namespace N228RootPrefix17307
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem check16 : stepCheck (tableFrame 16) prefixes16 prefixes17 = true := by
  decide +kernel

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  transfer (tableFrame 16) prefixes16 prefixes17 Q Z (by decide)
    (by decide) (by decide) check16 hp hE

theorem check17 : stepCheck (tableFrame 17) prefixes17 prefixes18 = true := by
  decide +kernel

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  transfer (tableFrame 17) prefixes17 prefixes18 Q Z (by decide)
    (by decide) (by decide) check17 hp hE

theorem check18 : stepCheck (tableFrame 18) prefixes18 prefixes19 = true := by
  decide +kernel

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  transfer (tableFrame 18) prefixes18 prefixes19 Q Z (by decide)
    (by decide) (by decide) check18 hp hE

theorem check19 : stepCheck (tableFrame 19) prefixes19 prefixes20 = true := by
  decide +kernel

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  transfer (tableFrame 19) prefixes19 prefixes20 Q Z (by decide)
    (by decide) (by decide) check19 hp hE

#print axioms step19
end N228RootPrefix17307
