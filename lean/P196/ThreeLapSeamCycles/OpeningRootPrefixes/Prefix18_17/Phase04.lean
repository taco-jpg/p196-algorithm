import P196.ThreeLapSeamCycles.IndexedPrefixCertificate.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Data
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase05
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase06

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def indices4 : List (Nat × Nat) := [(27,27),(28,28),(29,29),(30,30),(5,5),(6,6),(7,7),(8,8),(0,1),(2,2),(3,3),(4,4),(9,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(17,18),(19,19),(20,20),(21,21)]

theorem indexed4 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 prefixes4 indices4 = true := by
  decide +kernel

theorem check4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 prefixes4
    indices4 indexed4

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z (by decide)
    (by decide) (by decide) check4 hp hE

#print axioms step4
end N228RootPrefix1817
