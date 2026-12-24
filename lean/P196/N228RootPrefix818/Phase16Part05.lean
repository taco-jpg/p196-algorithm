import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source16_20 : List (List Nat) := [[4,16,11],[4,16,12],[4,16,13],[4,16,14],[4,16,15],[4,16,16],[4,16,17],[4,16,18]]

def indices16_20 : List (Nat × Nat) := [(287,287),(288,288),(289,289),(290,290),(291,291),(292,292),(293,293),(294,294)]

theorem checked16_20 : stepCheck (tableFrame 16) source16_20 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17
    source16_20 indices16_20 (by decide +kernel)

#print axioms checked16_20

end N228RootPrefix818
