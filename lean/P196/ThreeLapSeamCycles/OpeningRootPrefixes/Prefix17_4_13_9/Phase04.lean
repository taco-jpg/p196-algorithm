import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_9.Phase00

namespace N228RootPrefix174139
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def indices4 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(9,10),(4,4),(5,5),(6,6),(7,7),(8,8)]

theorem indexed4 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 prefixes4 indices4 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 4)
    prefixes4 prefixes5 indices4 Q Z
    (by decide) (by decide) (by decide) indexed4 hp hE

def indices5 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21)]

theorem indexed5 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 prefixes5 indices5 = true := by
  decide +kernel

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 5)
    prefixes5 prefixes6 indices5 Q Z
    (by decide) (by decide) (by decide) indexed5 hp hE

def indices6 : List (Nat × Nat) := [(5,5),(6,6),(7,8),(0,0),(1,1),(2,2),(3,3),(4,4),(9,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(17,17),(18,18),(19,19),(20,20)]

theorem indexed6 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 prefixes6 indices6 = true := by
  decide +kernel

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 6)
    prefixes6 prefixes7 indices6 Q Z
    (by decide) (by decide) (by decide) indexed6 hp hE

def indices7 : List (Nat × Nat) := [(9,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(1,2),(3,4),(5,6),(7,8),(0,31),(32,33),(34,35),(36,37),(38,39),(40,41)]

theorem indexed7 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 prefixes7 indices7 = true := by
  decide +kernel

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 7)
    prefixes7 prefixes8 indices7 Q Z
    (by decide) (by decide) (by decide) indexed7 hp hE

#print axioms step7
end N228RootPrefix174139
