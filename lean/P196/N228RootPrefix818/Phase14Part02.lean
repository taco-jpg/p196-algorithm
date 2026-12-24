import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source14_8 : List (List Nat) := [[13,7,0],[13,7,1],[13,7,2],[13,7,3],[13,7,4],[13,7,5],[13,7,6],[13,7,7],[13,7,8],[13,7,9],[13,7,10],[14,10,0],[14,10,1]]

def indices14_8 : List (Nat × Nat) := [(75,75),(76,76),(77,77),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,85),(76,76),(86,86),(87,87)]

theorem checked14_8 : stepCheck (tableFrame 14) source14_8 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15
    source14_8 indices14_8 (by decide +kernel)

#print axioms checked14_8

end N228RootPrefix818
