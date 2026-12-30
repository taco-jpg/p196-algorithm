import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Data

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem check7_0 : stepCheck (tableFrame 7) (extendOne source7_0) prefixes8 = true := by
  decide +kernel

/-- Refresh with the actual fourth source coefficient before the moving border. -/
theorem step7_0 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix source7_0 Q) (hw : 4 ≤ Q.length) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) (extendOne source7_0) prefixes8 Q Z (by decide)
    (by decide) (by decide) check7_0
    (refresh source7_0 Q 4 hp (by decide) hw hE.1) hE

#print axioms step7_0
end N228RootPrefix1817
