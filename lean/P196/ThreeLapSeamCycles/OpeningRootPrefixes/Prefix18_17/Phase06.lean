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

def indices6 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,12),(13,13),(14,14),(15,15),(16,16),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(22,22),(23,23),(24,24),(25,25),(21,22),(31,31),(32,32),(33,33),(34,34),(35,35),(26,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(38,38),(39,39),(40,40),(41,41),(37,42),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(43,44),(45,45)]

theorem indexed6 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 prefixes6 indices6 = true := by
  decide +kernel

theorem check6 : stepCheck (tableFrame 6) prefixes6 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 prefixes6
    indices6 indexed6

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z (by decide)
    (by decide) (by decide) check6 hp hE

#print axioms step6
end N228RootPrefix1817
