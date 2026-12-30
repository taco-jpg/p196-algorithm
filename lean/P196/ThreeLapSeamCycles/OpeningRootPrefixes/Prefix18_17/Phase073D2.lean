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

def source7_3d2 : List (List Nat) := [[8,10,11]]

def indices7_3d2 : List (Nat × Nat) := [(278,279),(280,281),(282,283),(284,285),(286,287),(288,289),(290,291),(292,293),(294,295),(286,296),(297,298),(299,300),(301,302),(303,304),(305,306),(307,308),(309,310),(311,312),(313,314)]

theorem indexed7_3d2 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 (extendOne source7_3d2) indices7_3d2 = true := by
  decide +kernel

theorem check7_3d2 : stepCheck (tableFrame 7) (extendOne source7_3d2) prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 (extendOne source7_3d2)
    indices7_3d2 indexed7_3d2

#print axioms check7_3d2
end N228RootPrefix1817
