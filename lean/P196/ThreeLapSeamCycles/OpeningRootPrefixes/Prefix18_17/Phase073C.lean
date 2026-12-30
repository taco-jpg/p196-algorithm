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

def source7_3c : List (List Nat) := [[8,10,6],[8,10,7],[8,10,8]]

def indices7_3c : List (Nat × Nat) := [(111,112),(113,114),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126),(127,128),(129,139),(130,131),(132,133),(134,135),(136,137),(138,139),(140,141),(142,143),(144,145),(146,147),(148,149),(150,151),(152,153),(154,155),(156,157),(158,159),(160,161),(162,163),(164,165),(166,176),(167,168),(169,170),(171,172),(173,174),(175,176),(177,178),(179,180),(181,182),(183,184),(185,186),(187,188),(189,190),(191,192),(193,194),(195,196),(197,198),(199,200),(201,202),(203,213),(204,205),(206,207),(208,209),(210,211),(212,213),(214,215),(216,217),(218,219),(220,221)]

theorem indexed7_3c : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 (extendOne source7_3c) indices7_3c = true := by
  decide +kernel

theorem check7_3c : stepCheck (tableFrame 7) (extendOne source7_3c) prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 (extendOne source7_3c)
    indices7_3c indexed7_3c

#print axioms check7_3c
end N228RootPrefix1817
