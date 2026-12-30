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

def source7_3b : List (List Nat) := [[8,10,2],[8,10,3],[8,10,4]]

def indices7_3b : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,28),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,65),(56,57),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73),(74,75),(76,77),(78,79),(80,81),(82,83),(84,85),(86,87),(88,89),(90,91),(92,102),(93,94),(95,96),(97,98),(99,100),(101,102),(103,104),(105,106),(107,108),(109,110)]

theorem indexed7_3b : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 (extendOne source7_3b) indices7_3b = true := by
  decide +kernel

theorem check7_3b : stepCheck (tableFrame 7) (extendOne source7_3b) prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 (extendOne source7_3b)
    indices7_3b indexed7_3b

#print axioms check7_3b
end N228RootPrefix1817
