import P196.ThreeLapSeamCycles.IndexedPrefixCertificate.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Data

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source7_3d0 : List (List Nat) := [[8,10,9]]

def indices7_3d0 : List (Nat × Nat) := [(75,76),(77,78),(79,80),(81,82),(83,84),(85,86),(87,88),(89,90),(91,92),(83,222),(223,224),(225,226),(227,228),(229,230),(231,232),(233,234),(235,236),(237,238),(239,240)]

theorem indexed7_3d0 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 (extendOne source7_3d0) indices7_3d0 = true := by
  decide +kernel

theorem check7_3d0 : stepCheck (tableFrame 7) (extendOne source7_3d0) prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 (extendOne source7_3d0)
    indices7_3d0 indexed7_3d0

#print axioms check7_3d0
end N228RootPrefix1817
