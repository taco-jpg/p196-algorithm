import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14.Data

namespace N228RootPrefix1741314
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def low0Indices : List (Nat × Nat) := [(0,0),(1,1)]

theorem low0_checked : N228IndexedPrefixCertificate.check
    (tableFrame 0) low1 low0 low0Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 0) low1
      [[17,4,13,14,11],[17,4,13,14,12]] [(0,0),(1,1)] = true := by
    decide +kernel
  exact h0

theorem low0_transfer (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix low0 Q) : HasPrefix low1 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    low0 low1 low0Indices Q Z
    (by decide) (by decide) (by decide) low0_checked hp hE

def low1Indices : List (Nat × Nat) := [(0,1),(2,3)]

theorem low1_checked : N228IndexedPrefixCertificate.check
    (tableFrame 1) low2 low1 low1Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 1) low2
      [[12,12,8,9,7],[12,12,8,9,8]] [(0,1),(2,3)] = true := by
    decide +kernel
  exact h0

theorem low1_transfer (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix low1 Q) : HasPrefix low2 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 1)
    low1 low2 low1Indices Q Z
    (by decide) (by decide) (by decide) low1_checked hp hE

def low2Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3)]

theorem low2_checked : N228IndexedPrefixCertificate.check
    (tableFrame 2) low3 low2 low2Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 2) low3
      [[6,5,17,18,14],[6,5,17,18,15],[6,5,17,18,16],[6,5,17,18,17]] [(0,0),(1,1),(2,2),(3,3)] = true := by
    decide +kernel
  exact h0

theorem low2_transfer (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix low2 Q) : HasPrefix low3 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 2)
    low2 low3 low2Indices Q Z
    (by decide) (by decide) (by decide) low2_checked hp hE

def low3Indices : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7)]

theorem low3_checked : N228IndexedPrefixCertificate.check
    (tableFrame 3) low4 low3 low3Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 3) low4
      [[10,11,13,17,14],[10,11,13,17,15],[10,11,13,17,16],[10,11,13,17,17]] [(0,1),(2,3),(4,5),(6,7)] = true := by
    decide +kernel
  exact h0

theorem low3_transfer (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix low3 Q) : HasPrefix low4 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 3)
    low3 low4 low3Indices Q Z
    (by decide) (by decide) (by decide) low3_checked hp hE

def middle0Indices : List (Nat × Nat) := [(0,0)]

theorem middle0_checked : N228IndexedPrefixCertificate.check
    (tableFrame 0) middle1 middle0 middle0Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 0) middle1
      [[17,4,13,14,13]] [(0,0)] = true := by
    decide +kernel
  exact h0

theorem middle0_transfer (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix middle0 Q) : HasPrefix middle1 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    middle0 middle1 middle0Indices Q Z
    (by decide) (by decide) (by decide) middle0_checked hp hE

def middle1Indices : List (Nat × Nat) := [(0,1)]

theorem middle1_checked : N228IndexedPrefixCertificate.check
    (tableFrame 1) middle2 middle1 middle1Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 1) middle2
      [[12,12,8,9,9]] [(0,1)] = true := by
    decide +kernel
  exact h0

theorem middle1_transfer (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix middle1 Q) : HasPrefix middle2 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 1)
    middle1 middle2 middle1Indices Q Z
    (by decide) (by decide) (by decide) middle1_checked hp hE

def middle2Indices : List (Nat × Nat) := [(0,0),(1,2)]

theorem middle2_checked : N228IndexedPrefixCertificate.check
    (tableFrame 2) middle3 middle2 middle2Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 2) middle3
      [[6,5,17,18,18],[6,5,18,9,9]] [(0,0),(1,2)] = true := by
    decide +kernel
  exact h0

theorem middle2_transfer (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix middle2 Q) : HasPrefix middle3 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 2)
    middle2 middle3 middle2Indices Q Z
    (by decide) (by decide) (by decide) middle2_checked hp hE

def middle3Indices : List (Nat × Nat) := [(0,1),(4,5),(2,3)]

theorem middle3_checked : N228IndexedPrefixCertificate.check
    (tableFrame 3) middle4 middle3 middle3Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 3) middle4
      [[10,11,13,17,18],[10,11,14,8,9],[10,11,14,9,0]] [(0,1),(4,5),(2,3)] = true := by
    decide +kernel
  exact h0

theorem middle3_transfer (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix middle3 Q) : HasPrefix middle4 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 3)
    middle3 middle4 middle3Indices Q Z
    (by decide) (by decide) (by decide) middle3_checked hp hE

def high0Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3)]

theorem high0_checked : N228IndexedPrefixCertificate.check
    (tableFrame 0) high1 high0 high0Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 0) high1
      [[17,4,13,14,14],[17,4,13,14,15],[17,4,13,14,16],[17,4,13,14,17]] [(0,0),(1,1),(2,2),(3,3)] = true := by
    decide +kernel
  exact h0

theorem high0_transfer (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix high0 Q) : HasPrefix high1 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    high0 high1 high0Indices Q Z
    (by decide) (by decide) (by decide) high0_checked hp hE

def high1Indices : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7)]

theorem high1_checked : N228IndexedPrefixCertificate.check
    (tableFrame 1) high2 high1 high1Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 1) high2
      [[12,12,8,9,10],[12,12,8,9,11],[12,12,8,9,12],[12,12,8,9,13]] [(0,1),(2,3),(4,5),(6,7)] = true := by
    decide +kernel
  exact h0

theorem high1_transfer (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix high1 Q) : HasPrefix high2 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 1)
    high1 high2 high1Indices Q Z
    (by decide) (by decide) (by decide) high1_checked hp hE

def high2Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)]

theorem high2_checked : N228IndexedPrefixCertificate.check
    (tableFrame 2) high3 high2 high2Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 2) high3
      [[6,5,18,9,0],[6,5,18,9,1],[6,5,18,9,2],[6,5,18,9,3],[6,5,18,9,4],[6,5,18,9,5],[6,5,18,9,6],[6,5,18,9,7]] [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] = true := by
    decide +kernel
  exact h0

theorem high2_transfer (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix high2 Q) : HasPrefix high3 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 2)
    high2 high3 high2Indices Q Z
    (by decide) (by decide) (by decide) high2_checked hp hE

def high3Indices : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15)]

theorem high3_checked : N228IndexedPrefixCertificate.check
    (tableFrame 3) high4 high3 high3Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 3) high4
      [[10,11,14,8,10],[10,11,14,8,11],[10,11,14,8,12],[10,11,14,8,13],[10,11,14,8,14],[10,11,14,8,15],[10,11,14,8,16],[10,11,14,8,17]] [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15)] = true := by
    decide +kernel
  exact h0

theorem high3_transfer (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix high3 Q) : HasPrefix high4 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 3)
    high3 high4 high3Indices Q Z
    (by decide) (by decide) (by decide) high3_checked hp hE

#print axioms high3_transfer
end N228RootPrefix1741314
