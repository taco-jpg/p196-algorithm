import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Core

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem joinHohcd {ps qs : List P} {us vs : List Trace}
    (a : testRow starts [7,14,7,2,3] ps us = true)
    (b : testRow starts [7,14,7,2,3] qs vs = true) :
    testRow starts [7,14,7,2,3] (ps ++ qs) (us ++ vs) = true := by
  induction ps generalizing us with
  | nil =>
    cases us with
    | nil => exact b
    | cons => simp [testRow] at a
  | cons v ws ih =>
    cases us with
    | nil => simp [testRow] at a
    | cons u rest =>
      rcases u with ⟨w,ms⟩
      simp only [List.cons_append, testRow, Bool.and_eq_true] at a ⊢
      exact ⟨a.1, ih a.2⟩

def bannedHohcd0 : List P := [[], [1], [2], [3], [4], [5], [6], [7]]
def directHohcd0 : List Trace := [
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[10,3], some 8⟩, .f ⟨[1,4,11], none⟩, .f ⟨[2,9,3], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[3,9,7], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[5,9,7], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[7,9,7], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[9,9,7], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[11,9,7], none⟩, .f ⟨[2,1,17], some 14⟩, .f ⟨[4,3,15], some 10⟩, .f ⟨[8,7,11], some 2⟩, .f ⟨[16,15,2], some 6⟩, .f ⟨[7,13,8,8], none⟩, .f ⟨[15,6,17,16], none⟩, .f ⟨[6,12,14,15], some 14⟩, .f ⟨[13,5,10,12], some 10⟩, .f ⟨[4,9,6,4,4], none⟩]),
  (⟨[6,13], none⟩, [.r ⟨[13], none⟩, .f ⟨[15,8,15,4,7,7], none⟩, .f ⟨[6,14,14,10,11,14], some 14⟩, .f ⟨[13,9,10,2,4,10], some 10⟩, .f ⟨[4,4,1,3,6,5,2], none⟩]),
  (⟨[7], some 18⟩, [.r ⟨[], some 18⟩, .f ⟨[15,8,15,4,7], some 16⟩, .f ⟨[6,14,14,10,11,14], none⟩, .f ⟨[13,9,10,2,4,10], none⟩, .f ⟨[4,4,1,3,6,5], some 2⟩])]

theorem directHohcd0_checked :
    testRow starts [7,14,7,2,3] bannedHohcd0 directHohcd0 = true := by
  decide +kernel

def bannedHohcd1 : List P := [[8], [9], [10], [13], [15], [16], [17], [18]]
def directHohcd1 : List Trace := [
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[9,7,0], some 10⟩, .f ⟨[15,8,15,4,6,18,14,1], some 0⟩, .f ⟨[6,14,14,10,10,15,14,6,1], none⟩, .f ⟨[13,9,10,2,2,12,9,13,2], none⟩, .f ⟨[4,4,1,3,4,5,3,4,6], some 4⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[10,9,3], some 8⟩, .f ⟨[1,0,13,11], none⟩, .f ⟨[2,1,7,4], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[1,1,4], some 8⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[4,4,4], some 8⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[6,6,4], some 8⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[7,7,4], some 8⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[8,8,4], some 8⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[9,9,4], some 8⟩])]

theorem directHohcd1_checked :
    testRow starts [7,14,7,2,3] bannedHohcd1 directHohcd1 = true := by
  decide +kernel

def bannedHohcd2 : List P := [[1,7], [2,2], [4,4], [6,10], [8,9], [9,16], [10,6], [13,0]]
def directHohcd2 : List Trace := [
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[2,15,9,7], none⟩, .f ⟨[5,10,9,15], none⟩, .f ⟨[11,1,0,12], none⟩, .f ⟨[2,3,1,3], some 6⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[4,5,9,7], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[8,9,9,7], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩, .f ⟨[15,8,15,4,6,8,8,12], some 8⟩, .f ⟨[6,14,14,10,10,14,16,11,11], none⟩, .f ⟨[13,9,10,2,2,10,14,4,4], none⟩, .f ⟨[4,4,1,3,4,3,6,9,8], some 8⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩, .f ⟨[15,8,15,4,6,14,1], some 0⟩, .f ⟨[6,14,14,10,10,11,6,1], none⟩, .f ⟨[13,9,10,2,2,3,13,2], none⟩, .f ⟨[4,4,1,3,4,5,7,6], some 4⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[15,8,15,4,6,14], none⟩, .f ⟨[6,14,14,10,10,11], some 10⟩, .f ⟨[13,9,10,2,2,4], some 2⟩, .f ⟨[4,4,1,3,4,6,6], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[1,7,16,3], some 8⟩, .f ⟨[2,15,12,7], some 16⟩, .f ⟨[5,11,5,16], some 12⟩, .f ⟨[11,2,12,13], some 6⟩, .f ⟨[2,4,5,7,10], none⟩, .f ⟨[4,8,10,15,1], none⟩, .f ⟨[8,17,1,11,3], none⟩, .f ⟨[17,14,4,2,7], none⟩, .f ⟨[8,13,9,6,9], some 14⟩, .f ⟨[17,6,9,14,9], some 8⟩, .f ⟨[8,14,16,4,4,18], none⟩, .f ⟨[17,9,13,9,9,17], none⟩, .f ⟨[8,8,4,4,0,8], some 16⟩, .f ⟨[16,16,8,8,0,17], some 12⟩, .f ⟨[7,14,15,16,8,8,11], none⟩, .f ⟨[15,9,12,13,17,17,3], none⟩, .f ⟨[6,6,3,7,12,16,11], some 6⟩, .f ⟨[12,12,6,15,5,14,3], some 14⟩, .f ⟨[3,6,9,12,11,10,8,8], none⟩, .f ⟨[6,13,9,5,4,1,17,16], none⟩, .f ⟨[13,6,9,11,8,3,15,14], none⟩, .f ⟨[4,10,16,1,10,11,9,11], some 10⟩, .f ⟨[9,1,13,4,1,4,0,4], some 2⟩, .f ⟨[18,3,6,9,2,8,0,8], some 4⟩, .f ⟨[9,12,9,15,11,10,8,8,12], none⟩, .f ⟨[10,2,3,6,8,3,9,16,11], some 6⟩, .f ⟨[1,3,5,9,14,11,13,6,9,8], none⟩, .f ⟨[2,6,11,9,9,4,7,13,18,16], none⟩, .f ⟨[4,13,2,9,9,9,15,7,18,14], none⟩, .f ⟨[9,6,6,9,9,9,10,16,17,10], none⟩, .f ⟨[18,12,13,9,9,9,1,14,16,2], none⟩, .f ⟨[9,12,7,3,9,9,11,6,12,9], some 4⟩, .f ⟨[10,2,10,10,13,9,1,8,9,2,14], none⟩, .f ⟨[1,3,3,2,5,3,11,9,17,11,7], some 10⟩, .f ⟨[2,6,6,4,10,7,3,0,16,3,16], some 0⟩, .f ⟨[4,12,12,9,0,15,6,1,12,8,12], some 2⟩, .f ⟨[9,5,5,9,2,10,13,3,4,18,4], some 6⟩, .f ⟨[18,10,10,18,5,1,7,7,9,16,9], some 12⟩, .f ⟨[9,10,2,10,14,6,8,14,17,6,7,3], none⟩, .f ⟨[10,0,3,3,6,11,14,13,13,14,13,10], some 6⟩, .f ⟨[1,1,3,6,9,8,7,9,8,9,9,5,7], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[4,4,10,3], some 8⟩, .f ⟨[8,9,0,7], some 16⟩, .f ⟨[16,18,0,15], some 12⟩, .f ⟨[7,16,9,6,9], none⟩, .f ⟨[15,12,9,13,18], none⟩, .f ⟨[6,9,3,4,13], some 18⟩, .f ⟨[12,18,6,9,7], some 18⟩, .f ⟨[3,12,15,15,16,16], none⟩, .f ⟨[7,5,12,12,14,14], none⟩, .f ⟨[14,11,5,6,10,10], none⟩, .f ⟨[5,7,7,11,7,2], some 2⟩, .f ⟨[10,14,15,2,15,4], some 4⟩, .f ⟨[1,6,11,8,8,10,8], none⟩, .f ⟨[2,13,2,17,17,0,17], none⟩, .f ⟨[5,6,6,15,15,2,15], none⟩, .f ⟨[10,12,13,11,11,6,11], none⟩, .f ⟨[1,4,7,6,4,8,8], some 4⟩])]

theorem directHohcd2_checked :
    testRow starts [7,14,7,2,3] bannedHohcd2 directHohcd2 = true := by
  decide +kernel

def bannedHohcd3 : List P := [[1,7,11], [2,2,6], [4,4,13], [5,10,7], [6,10,4], [7,16,14], [8,9,7], [15,8,15]]
def directHohcd3 : List Trace := [
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[2,15,3,0,8], none⟩, .f ⟨[5,10,7,0,16], none⟩, .f ⟨[11,0,15,1,13], none⟩, .f ⟨[2,2,6,7,5], some 8⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[14], some 16⟩, .f ⟨[15,8,15,4,7,9], some 14⟩, .f ⟨[6,14,14,10,11,17,4], none⟩, .f ⟨[13,9,10,2,4,15,9], none⟩, .f ⟨[4,4,1,3,6,10,6], some 0⟩, .f ⟨[8,8,2,6,13,0,13], some 0⟩, .f ⟨[16,16,4,13,6,2,6], some 2⟩, .f ⟨[7,14,11,8,10,8,8,8], none⟩, .f ⟨[15,9,3,18,0,17,16,16], none⟩, .f ⟨[6,5,13,12,9,8,15,14], some 14⟩, .f ⟨[12,11,7,5,9,18,11,10], some 10⟩, .f ⟨[3,5,9,12,15,8,11,3,2], none⟩, .f ⟨[6,11,9,5,11,18,2,7,4], none⟩, .f ⟨[13,2,9,12,3,17,5,14,8], none⟩, .f ⟨[4,6,12,2,6,11,13,10,13], some 16⟩, .f ⟨[8,13,4,5,13,3,8,2,8], some 14⟩, .f ⟨[17,6,9,11,6,7,16,4,17], some 8⟩, .f ⟨[8,14,16,1,8,13,14,11,12,16], none⟩, .f ⟨[17,9,13,3,17,7,10,4,6,14], none⟩, .f ⟨[8,8,4,7,11,15,8,5,10,11], some 10⟩, .f ⟨[16,16,8,15,3,11,17,11,1,4], some 2⟩, .f ⟨[7,14,15,14,9,5,10,10,3,5,6], none⟩, .f ⟨[15,9,12,9,9,12,1,1,7,10,12], none⟩, .f ⟨[6,6,3,3,0,3,4,2,8,8,4], some 6⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[8,9,7,0,8], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩, .f ⟨[15,8,15,4,6,8], none⟩, .f ⟨[6,14,14,10,10,14], some 16⟩, .f ⟨[13,9,10,2,2,10], some 14⟩, .f ⟨[4,4,1,3,4,3,6], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩, .f ⟨[15,8,15,4,6,8,12], some 8⟩, .f ⟨[6,14,14,10,10,14,11,11], none⟩, .f ⟨[13,9,10,2,2,10,4,4], none⟩, .f ⟨[4,4,1,3,4,3,5,8], some 8⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩, .f ⟨[15,8,15,4,6,12,2], none⟩, .f ⟨[6,14,14,10,10,9,5], some 4⟩, .f ⟨[13,9,10,2,1,9,11], some 8⟩, .f ⟨[4,4,1,3,3,11,1,10], none⟩, .f ⟨[8,8,2,6,7,2,4,1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩, .f ⟨[15,8,15,4,6,1], some 0⟩, .f ⟨[6,14,14,10,10,7,1], none⟩, .f ⟨[13,9,10,2,1,15,2], none⟩, .f ⟨[4,4,1,3,3,7,8], some 4⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩, .f ⟨[15,8,15,4,6,8,14,18,14], none⟩, .f ⟨[6,14,14,10,10,14,13,14,14], some 10⟩, .f ⟨[13,9,10,2,2,10,8,10,10], some 2⟩, .f ⟨[4,4,1,3,4,3,9,9,2,3], none⟩])]

theorem directHohcd3_checked :
    testRow starts [7,14,7,2,3] bannedHohcd3 directHohcd3 = true := by
  decide +kernel

def bannedHohcd4 : List P := [[4,4,13,9], [7,16,14,6], [8,9,9,15], [16,18,14,1], [17,9,9,10], [6,14,14,10,11,16], [17,9,9,10,9,8], [11,0,15]]
def directHohcd4 : List Trace := [
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[8,9,7,0,0,8], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[15,13,9,14,9,7], none⟩, .f ⟨[6,10,4,5,4,17], some 14⟩, .f ⟨[13,0,9,10,9,15], some 10⟩, .f ⟨[4,4,10,0,1,6,7], none⟩, .f ⟨[8,9,0,1,2,12,14], none⟩, .f ⟨[16,18,0,2,5,5,10], none⟩, .f ⟨[7,16,9,2,7,10,6], some 2⟩, .f ⟨[15,12,9,5,15,0,13], some 4⟩, .f ⟨[6,9,2,15,11,6,4,8], none⟩, .f ⟨[12,18,5,11,3,13,8,16], none⟩, .f ⟨[3,12,14,7,5,7,12,15], some 14⟩, .f ⟨[7,5,9,15,10,15,5,12], some 10⟩, .f ⟨[14,11,9,11,2,11,12,5], some 2⟩, .f ⟨[5,7,2,2,4,4,5,8,7], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩, .f ⟨[15,8,15,4,6,8,8], none⟩, .f ⟨[6,14,14,10,10,14,16], some 16⟩, .f ⟨[13,9,10,2,2,10,14], some 14⟩, .f ⟨[4,4,1,3,4,3,6,10], none⟩, .f ⟨[8,8,2,6,8,6,13,1], none⟩, .f ⟨[16,16,4,12,16,13,6,3], none⟩, .f ⟨[7,14,11,7,10,11,10,9], some 6⟩, .f ⟨[15,9,3,16,1,4,1,9], some 14⟩, .f ⟨[6,5,13,10,8,5,5,11,4], none⟩, .f ⟨[12,11,7,1,17,10,11,2,9], none⟩, .f ⟨[3,5,9,8,9,9,3,4,11], some 18⟩, .f ⟨[6,10,18,16,18,18,6,9,3], some 18⟩, .f ⟨[13,1,18,14,18,17,13,18,7], some 16⟩, .f ⟨[4,5,10,14,14,17,12,13,16,14], none⟩, .f ⟨[8,11,1,10,10,16,6,8,14,10], none⟩, .f ⟨[17,2,4,1,2,13,13,17,9,2], none⟩, .f ⟨[8,10,6,5,3,6,8,12,7,12], some 4⟩, .f ⟨[17,0,13,10,6,12,17,4,16,4], some 10⟩, .f ⟨[8,8,4,5,7,9,11,12,11,11,5], none⟩, .f ⟨[16,16,8,10,15,9,3,6,4,3,11], none⟩, .f ⟨[7,14,15,9,7,5,13,9,10,7,5], some 4⟩, .f ⟨[15,9,11,9,15,11,7,0,1,15,10], some 8⟩, .f ⟨[6,6,2,2,6,8,9,7,1,7,7,9], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[15,8,15,4,6], some 0⟩, .f ⟨[6,14,14,10,10,6], none⟩, .f ⟨[13,9,10,2,1,13], none⟩, .f ⟨[4,4,1,3,3,5], some 8⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[8,8,0,1,1,4], some 8⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩, .f ⟨[15,8,15,4,7,13], some 10⟩, .f ⟨[6,14,14,10,11,11,5], none⟩, .f ⟨[13,9,10,2,4,3,11], none⟩, .f ⟨[4,4,1,3,6,7,5], some 4⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩, .f ⟨[15,8,15,4,6], none⟩, .f ⟨[6,14,14,10,10], some 12⟩, .f ⟨[13,9,10,2,2], some 6⟩, .f ⟨[4,4,1,3,4,8], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[2,2,6,6,4], some 8⟩])]

theorem directHohcd4_checked :
    testRow starts [7,14,7,2,3] bannedHohcd4 directHohcd4 = true := by
  decide +kernel

def bannedHohcd5 : List P := [[12], [11,0], [8,9,9,15,4,4], [10,6,14], [13,7], [18,7], [6,10,4,4,6], [11]]
def directHohcd5 : List Trace := [
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[3,3,4], some 8⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[2,2,10,3], some 8⟩, .f ⟨[4,5,0,7], some 16⟩, .f ⟨[8,10,0,15], some 12⟩, .f ⟨[17,0,2,11], some 6⟩, .f ⟨[8,8,2,4,8], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[], none⟩, .f ⟨[15,8,15,4,6], none⟩, .f ⟨[6,14,14,10,10], some 12⟩, .f ⟨[13,9,10,2,2], some 6⟩, .f ⟨[4,4,1,3,4,8], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[], some 14⟩, .f ⟨[15,8,15,4,7], some 8⟩, .f ⟨[6,14,14,10,11,15], none⟩, .f ⟨[13,9,10,2,4,12], none⟩, .f ⟨[4,4,1,3,6,7], some 6⟩]),
  (⟨[13,7], none⟩, [.r ⟨[], none⟩, .f ⟨[15,8,15,4,6], none⟩, .f ⟨[6,14,14,10,10], some 12⟩, .f ⟨[13,9,10,2,2], some 6⟩, .f ⟨[4,4,1,3,4,8], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[15,8,15,4,6], some 0⟩, .f ⟨[6,14,14,10,10,6], none⟩, .f ⟨[13,9,10,2,1,13], none⟩, .f ⟨[4,4,1,3,3,5], some 8⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[], some 4⟩, .f ⟨[15,8,15,4,6], some 8⟩, .f ⟨[6,14,14,10,10,14], none⟩, .f ⟨[13,9,10,2,2,10], none⟩, .f ⟨[4,4,1,3,4,3], some 2⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[2,2,4], some 8⟩])]

theorem directHohcd5_checked :
    testRow starts [7,14,7,2,3] bannedHohcd5 directHohcd5 = true := by
  decide +kernel

def bannedHohcd6 : List P := [[5,2], [15,13,9,13]]
def directHohcd6 : List Trace := [
  (⟨[7,14,7,2,3,9,13], none⟩, [.l ⟨[9,13], none⟩, .f ⟨[10,5,9,7], none⟩, .f ⟨[1,6,14,16], some 14⟩, .f ⟨[2,13,9,14], some 10⟩, .f ⟨[5,7,0,10], some 2⟩, .f ⟨[10,14,1,0], some 6⟩, .f ⟨[1,6,6,1,6], none⟩]),
  (⟨[15,13,9,13,2], none⟩, [.r ⟨[2], none⟩, .f ⟨[15,8,15,4,6,4], none⟩, .f ⟨[6,14,14,10,10,10], some 8⟩, .f ⟨[13,9,10,2,2,1], some 18⟩, .f ⟨[4,4,1,3,4,3,10], none⟩, .f ⟨[8,8,2,6,8,7,1], none⟩])]

theorem directHohcd6_checked :
    testRow starts [7,14,7,2,3] bannedHohcd6 directHohcd6 = true := by
  decide +kernel

def bannedHohcd : List P := bannedHohcd0 ++ bannedHohcd1 ++ bannedHohcd2 ++ bannedHohcd3 ++ bannedHohcd4 ++ bannedHohcd5 ++ bannedHohcd6
def directHohcd : List Trace := directHohcd0 ++ directHohcd1 ++ directHohcd2 ++ directHohcd3 ++ directHohcd4 ++ directHohcd5 ++ directHohcd6

theorem directHohcd_checked :
    testRow starts [7,14,7,2,3] bannedHohcd directHohcd = true :=
  (joinHohcd (joinHohcd (joinHohcd (joinHohcd (joinHohcd (joinHohcd directHohcd0_checked directHohcd1_checked) directHohcd2_checked) directHohcd3_checked) directHohcd4_checked) directHohcd5_checked) directHohcd6_checked)

end Fusion196.FortySix
