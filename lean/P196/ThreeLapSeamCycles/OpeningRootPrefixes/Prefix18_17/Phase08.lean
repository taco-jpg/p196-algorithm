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

def source8_00 : List (List Nat) := [[0,5,0],[0,5,1],[0,5,2],[0,5,3],[0,5,4],[0,5,5],[0,5,6],[0,5,7],[0,5,8],[0,5,9],[0,5,10],[0,5,11],[0,5,12],[0,5,13],[0,5,14],[0,5,15],[0,5,16],[0,5,17],[0,5,18],[0,6,0],[0,6,1],[0,6,2],[0,6,3],[0,6,4],[0,6,5],[0,6,6],[0,6,7],[0,6,8],[0,6,9],[0,6,10],[0,6,11],[0,6,12]]

def indices8_00 : List (Nat × Nat) := [(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3)]

theorem indexed8_00 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_00 indices8_00 = true := by
  decide +kernel

theorem check8_00 : stepCheck (tableFrame 8) source8_00 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_00
    indices8_00 indexed8_00

def source8_01 : List (List Nat) := [[0,6,13],[0,6,14],[0,6,15],[0,6,16],[0,6,17],[0,7,0],[0,7,1],[0,7,2],[0,7,3],[0,7,4],[0,7,5],[0,7,6],[0,7,7],[0,7,8],[0,7,9],[0,7,10],[0,7,11],[0,7,12],[0,7,13],[0,7,14],[0,7,15],[0,7,16],[0,7,17],[0,7,18],[0,8,0],[0,8,1],[0,8,2],[0,8,3],[0,8,4],[0,8,5],[0,8,6],[0,8,7]]

def indices8_01 : List (Nat × Nat) := [(3,3),(3,3),(3,3),(3,3),(3,3),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5)]

theorem indexed8_01 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_01 indices8_01 = true := by
  decide +kernel

theorem check8_01 : stepCheck (tableFrame 8) source8_01 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_01
    indices8_01 indexed8_01

def source8_02 : List (List Nat) := [[0,8,8],[0,8,9],[0,8,10],[0,8,11],[0,8,12],[0,8,13],[0,8,14],[0,8,15],[0,8,16],[0,8,17],[0,9,0],[0,9,1],[0,9,2],[0,9,3],[0,9,4],[0,9,5],[0,9,6],[0,9,7],[0,9,8],[0,9,9],[0,9,10],[0,9,11],[0,9,12],[0,9,13],[0,9,14],[0,9,15],[0,9,16],[0,9,17],[0,9,18],[0,10,0],[0,10,1],[0,10,2]]

def indices8_02 : List (Nat × Nat) := [(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(7,7),(0,0),(0,0),(0,0)]

theorem indexed8_02 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_02 indices8_02 = true := by
  decide +kernel

theorem check8_02 : stepCheck (tableFrame 8) source8_02 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_02
    indices8_02 indexed8_02

def source8_03 : List (List Nat) := [[0,10,3],[0,10,4],[0,10,5],[0,10,6],[0,10,7],[0,10,8],[0,10,9],[0,10,10],[0,10,11],[0,10,12],[0,10,13],[0,10,14],[0,10,15],[0,10,16],[0,10,17],[0,13,0],[0,13,1],[0,13,2],[0,13,3],[0,13,4],[0,13,5],[0,13,6],[0,13,7],[0,13,8],[0,13,9],[0,13,10],[0,13,11],[0,13,12],[0,13,13],[0,13,14],[0,13,15],[0,13,16]]

def indices8_03 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)]

theorem indexed8_03 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_03 indices8_03 = true := by
  decide +kernel

theorem check8_03 : stepCheck (tableFrame 8) source8_03 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_03
    indices8_03 indexed8_03

def source8_04 : List (List Nat) := [[0,13,17],[0,13,18],[0,14,0],[0,14,1],[0,14,2],[0,14,3],[0,14,4],[0,14,5],[0,14,6],[0,14,7],[0,14,8],[0,14,9],[0,14,10],[0,14,11],[0,14,12],[0,14,13],[0,14,14],[0,14,15],[0,14,16],[0,14,17],[0,15,0],[0,15,1],[0,15,2],[0,15,3],[0,15,4],[0,15,5],[0,15,6],[0,15,7],[0,15,8],[0,15,9],[0,15,10],[0,15,11]]

def indices8_04 : List (Nat × Nat) := [(1,1),(1,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3)]

theorem indexed8_04 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_04 indices8_04 = true := by
  decide +kernel

theorem check8_04 : stepCheck (tableFrame 8) source8_04 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_04
    indices8_04 indexed8_04

def source8_05 : List (List Nat) := [[0,15,12],[0,15,13],[0,15,14],[0,15,15],[0,15,16],[0,15,17],[0,15,18],[0,16,0],[0,16,1],[0,16,2],[0,16,3],[0,16,4],[0,16,5],[0,16,6],[0,16,7],[0,16,8],[0,16,9],[0,16,10],[0,16,11],[0,16,12],[0,16,13],[0,16,14],[0,16,15],[0,16,16],[0,16,17],[0,17,0],[0,17,1],[0,17,2],[0,17,3],[0,17,4],[0,17,5],[0,17,6]]

def indices8_05 : List (Nat × Nat) := [(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5)]

theorem indexed8_05 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_05 indices8_05 = true := by
  decide +kernel

theorem check8_05 : stepCheck (tableFrame 8) source8_05 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_05
    indices8_05 indexed8_05

def source8_06 : List (List Nat) := [[0,17,7],[0,17,8],[0,17,9],[0,17,10],[0,17,11],[0,17,12],[0,17,13],[0,17,14],[0,17,15],[0,17,16],[0,17,17],[0,17,18],[0,18,0],[0,18,1],[0,18,2],[0,18,3],[0,18,4],[0,18,5],[0,18,6],[0,18,7],[0,18,8],[0,18,9],[0,18,10],[0,18,11],[0,18,12],[0,18,13],[0,18,14],[0,18,15],[0,18,16],[0,18,17],[1,0,0],[1,0,1]]

def indices8_06 : List (Nat × Nat) := [(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(8,8),(8,8)]

theorem indexed8_06 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_06 indices8_06 = true := by
  decide +kernel

theorem check8_06 : stepCheck (tableFrame 8) source8_06 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_06
    indices8_06 indexed8_06

def source8_07 : List (List Nat) := [[1,0,2],[1,0,3],[1,0,4],[1,0,5],[1,0,6],[1,0,7],[1,0,8],[1,0,9],[1,0,10],[1,0,11],[1,0,12],[1,0,13],[1,0,14],[1,0,15],[1,0,16],[1,0,17],[1,0,18],[1,1,1],[1,1,2],[1,1,3],[1,1,4],[1,1,5],[1,1,6],[1,1,7],[1,1,8],[1,1,9],[1,1,10],[1,1,11],[1,1,12],[1,1,13],[1,1,14],[1,1,15]]

def indices8_07 : List (Nat × Nat) := [(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(8,8),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9),(9,9)]

theorem indexed8_07 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_07 indices8_07 = true := by
  decide +kernel

theorem check8_07 : stepCheck (tableFrame 8) source8_07 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_07
    indices8_07 indexed8_07

def source8_08 : List (List Nat) := [[1,1,16],[1,1,17],[1,1,18],[1,2,0],[1,2,1],[1,2,2],[1,2,3],[1,2,4],[1,2,5],[1,2,6],[1,2,7],[1,2,8],[1,2,9],[1,2,10],[1,2,11],[1,2,12],[1,2,13],[1,2,14],[1,2,15],[1,2,16],[1,2,17],[1,2,18],[1,3,1],[1,3,2],[1,3,3],[1,3,4],[1,3,5],[1,3,6],[1,3,7],[1,3,8],[1,3,9],[1,3,10]]

def indices8_08 : List (Nat × Nat) := [(9,9),(9,9),(9,9),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(11,11),(11,11),(11,11),(11,11),(11,11),(11,11),(11,11),(11,11),(11,11),(11,11)]

theorem indexed8_08 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_08 indices8_08 = true := by
  decide +kernel

theorem check8_08 : stepCheck (tableFrame 8) source8_08 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_08
    indices8_08 indexed8_08

def source8_09 : List (List Nat) := [[1,3,11],[1,3,12],[1,3,13],[1,3,14],[1,3,15],[1,3,16],[1,3,17],[1,3,18],[1,4,0],[1,4,1],[1,4,2],[1,4,3],[1,4,4],[1,4,5],[1,4,6],[1,4,7],[1,4,8],[1,4,9],[1,4,10],[1,4,11],[1,4,12],[1,4,13],[1,4,14],[1,4,15],[1,4,16],[1,4,17],[1,4,18]]

def indices8_09 : List (Nat × Nat) := [(11,11),(11,11),(11,11),(11,11),(11,11),(11,11),(11,11),(11,11),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12),(12,12)]

theorem indexed8_09 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_09 indices8_09 = true := by
  decide +kernel

theorem check8_09 : stepCheck (tableFrame 8) source8_09 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_09
    indices8_09 indexed8_09

theorem check8 : stepCheck (tableFrame 8) prefixes8 prefixes9 = true := by
  have hs : prefixes8 = source8_00 ++ source8_01 ++ source8_02 ++ source8_03 ++ source8_04 ++ source8_05 ++ source8_06 ++ source8_07 ++ source8_08 ++ source8_09 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (check8_00) check8_01) check8_02) check8_03) check8_04) check8_05) check8_06) check8_07) check8_08) check8_09

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z (by decide)
    (by decide) (by decide) check8 hp hE

theorem check9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  decide +kernel

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z (by decide)
    (by decide) (by decide) check9 hp hE

#print axioms step9
end N228RootPrefix1817
