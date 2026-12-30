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

def source7_3d1 : List (List Nat) := [[8,10,10]]

def indices7_3d1 : List (Nat × Nat) := [(241,242),(243,244),(245,246),(247,248),(249,250),(251,252),(253,254),(255,256),(257,258),(249,259),(260,261),(262,263),(264,265),(266,267),(268,269),(270,271),(272,273),(274,275),(276,277)]

theorem indexed7_3d1 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 (extendOne source7_3d1) indices7_3d1 = true := by
  decide +kernel

theorem check7_3d1 : stepCheck (tableFrame 7) (extendOne source7_3d1) prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 (extendOne source7_3d1)
    indices7_3d1 indexed7_3d1

#print axioms check7_3d1
end N228RootPrefix1817
