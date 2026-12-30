import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14.Phase00

namespace N228RootPrefix1741314
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def low4Indices : List (Nat × Nat) := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)]

theorem low4_checked : N228IndexedPrefixCertificate.check
    (tableFrame 4) N228RootPrefix174133.prefixes5 low4 low4Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 4) N228RootPrefix174133.prefixes5
      [[2,4,8,16,9],[2,4,8,16,10],[2,4,8,16,11],[2,4,8,16,12],[2,4,8,16,13],[2,4,8,16,14],[2,4,8,16,15],[2,4,8,16,16]] [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] = true := by
    decide +kernel
  exact h0

theorem low4_transfer (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix low4 Q) : HasPrefix N228RootPrefix174133.prefixes5 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 4)
    low4 N228RootPrefix174133.prefixes5 low4Indices Q Z
    (by decide) (by decide) (by decide) low4_checked hp hE

def middle4Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,6)]

theorem middle4_checked : N228IndexedPrefixCertificate.check
    (tableFrame 4) middle5 middle4 middle4Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 4) middle5
      [[2,4,8,16,17],[2,4,8,16,18],[2,4,9,9,1],[2,4,9,9,2],[2,4,9,17,18],[2,4,9,18,9]] [(0,0),(1,1),(2,2),(3,3),(4,4),(5,6)] = true := by
    decide +kernel
  exact h0

theorem middle4_transfer (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix middle4 Q) : HasPrefix middle5 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 4)
    middle4 middle5 middle4Indices Q Z
    (by decide) (by decide) (by decide) middle4_checked hp hE

def middle5Indices : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13)]

theorem middle5_checked : N228IndexedPrefixCertificate.check
    (tableFrame 5) middle6 middle5 middle5Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 5) middle6
      [[3,6,12,15,15],[3,6,12,15,16],[3,6,13,18,10],[3,6,13,18,11],[3,6,14,7,17],[3,6,14,8,8],[3,6,14,8,9]] [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13)] = true := by
    decide +kernel
  exact h0

theorem middle5_transfer (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix middle5 Q) : HasPrefix middle6 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 5)
    middle5 middle6 middle5Indices Q Z
    (by decide) (by decide) (by decide) middle5_checked hp hE

def middle6Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,14)]

theorem middle6_checked : N228IndexedPrefixCertificate.check
    (tableFrame 6) middle7 middle6 middle6Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 6) middle7
      [[7,13,5,12,11],[7,13,5,12,12],[7,13,5,12,13],[7,13,5,12,14],[7,13,7,18,1],[7,13,7,18,2],[7,13,7,18,3],[7,13,7,18,4],[7,13,8,16,14],[7,13,8,16,15],[7,13,8,17,16],[7,13,8,17,17],[7,13,8,17,18],[7,13,8,18,9]] [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,14)] = true := by
    decide +kernel
  exact h0

theorem middle6_transfer (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix middle6 Q) : HasPrefix middle7 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 6)
    middle6 middle7 middle6Indices Q Z
    (by decide) (by decide) (by decide) middle6_checked hp hE

def middle7Indices : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(27,28),(26,29)]

theorem middle7_checked : N228IndexedPrefixCertificate.check
    (tableFrame 7) middle8 middle7 middle7Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 7) middle8
      [[8,11,9,8,5],[8,11,9,8,6],[8,11,9,8,7],[8,11,9,8,8],[8,11,11,16,10],[8,11,11,16,11],[8,11,11,16,12],[8,11,11,16,13],[8,11,12,15,12],[8,11,12,15,13],[8,11,12,16,15],[8,11,12,16,16],[8,11,12,16,17],[8,11,12,17,8],[8,11,12,17,9]] [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(27,28),(26,29)] = true := by
    decide +kernel
  exact h0

theorem middle7_transfer (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix middle7 Q) : HasPrefix middle8 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 7)
    middle7 middle8 middle7Indices Q Z
    (by decide) (by decide) (by decide) middle7_checked hp hE

def high4Indices : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)]

theorem high4_checked : N228IndexedPrefixCertificate.check
    (tableFrame 4) high5 high4 high4Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 4) high5
      [[2,4,9,18,0],[2,4,9,18,1],[2,4,9,18,2],[2,4,9,18,3],[2,4,9,18,4],[2,4,9,18,5],[2,4,9,18,6],[2,4,9,18,7],[2,4,9,18,8],[2,4,9,18,9],[2,4,9,18,10],[2,4,9,18,11],[2,4,9,18,12],[2,4,9,18,13],[2,4,9,18,14],[2,4,9,18,15]] [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] = true := by
    decide +kernel
  exact h0

theorem high4_transfer (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix high4 Q) : HasPrefix high5 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 4)
    high4 high5 high4Indices Q Z
    (by decide) (by decide) (by decide) high4_checked hp hE

def high5Indices : List (Nat × Nat) := [(0,1),(2,12),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18)]

theorem high5_checked : N228IndexedPrefixCertificate.check
    (tableFrame 5) high6 high5 high5Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 5) high6
      [[3,6,14,8,8],[3,6,14,8,9],[3,6,14,8,10],[3,6,14,8,11],[3,6,14,8,12],[3,6,14,8,13],[3,6,14,8,14],[3,6,14,8,15],[3,6,14,8,16],[3,6,14,8,17]] [(0,1),(2,12),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18)] = true := by
    decide +kernel
  exact h0

theorem high5_transfer (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix high5 Q) : HasPrefix high6 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 5)
    high5 high6 high5Indices Q Z
    (by decide) (by decide) (by decide) high5_checked hp hE

def high6Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(3,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)]

theorem high6_checked : N228IndexedPrefixCertificate.check
    (tableFrame 6) high7 high6 high6Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 6) high7
      [[7,13,8,17,16],[7,13,8,17,17],[7,13,8,17,18],[7,13,8,18,0],[7,13,8,18,1],[7,13,8,18,2],[7,13,8,18,3],[7,13,8,18,4],[7,13,8,18,5],[7,13,8,18,6],[7,13,8,18,7],[7,13,8,18,8],[7,13,8,18,9],[7,13,8,18,10],[7,13,8,18,11],[7,13,8,18,12],[7,13,8,18,13],[7,13,8,18,14],[7,13,8,18,15]] [(0,0),(1,1),(2,2),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(3,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)] = true := by
    decide +kernel
  exact h0

theorem high6_transfer (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix high6 Q) : HasPrefix high7 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 6)
    high6 high7 high6Indices Q Z
    (by decide) (by decide) (by decide) high6_checked hp hE

def high7Indices : List (Nat × Nat) := [(0,1),(2,3),(4,5),(7,8),(6,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25)]

theorem high7_checked : N228IndexedPrefixCertificate.check
    (tableFrame 7) high8 high7 high7Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 7) high8
      [[8,11,12,16,15],[8,11,12,16,16],[8,11,12,16,17],[8,11,12,17,8],[8,11,12,17,9],[8,11,12,17,10],[8,11,12,17,11],[8,11,12,17,12],[8,11,12,17,13],[8,11,12,17,14],[8,11,12,17,15],[8,11,12,17,16],[8,11,12,17,17]] [(0,1),(2,3),(4,5),(7,8),(6,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25)] = true := by
    decide +kernel
  exact h0

theorem high7_transfer (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix high7 Q) : HasPrefix high8 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 7)
    high7 high8 high7Indices Q Z
    (by decide) (by decide) (by decide) high7_checked hp hE

#print axioms high7_transfer
end N228RootPrefix1741314
