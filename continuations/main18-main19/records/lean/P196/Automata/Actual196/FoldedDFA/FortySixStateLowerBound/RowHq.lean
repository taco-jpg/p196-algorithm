import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Core

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem joinHq {ps qs : List P} {us vs : List Trace}
    (a : testRow starts [7,16] ps us = true)
    (b : testRow starts [7,16] qs vs = true) :
    testRow starts [7,16] (ps ++ qs) (us ++ vs) = true := by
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

def bannedHq0 : List P := [[], [1], [2], [3], [4], [5], [6], [7]]
def directHq0 : List Trace := [
  (⟨[4,11], some 14⟩, [.r ⟨[4,11], some 14⟩, .f ⟨[15,12,10,3], some 10⟩, .f ⟨[6,9,4,4,4], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[3,8,13,2], none⟩, .f ⟨[6,17,6,5], none⟩, .f ⟨[13,14,13,10], none⟩, .f ⟨[4,9,9,5], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[2,6,14], some 16⟩, .f ⟨[15,12,5,13,9], some 14⟩, .f ⟨[6,9,8,9,4,5], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[7,8,13,2], none⟩, .f ⟨[14,17,6,5], none⟩, .f ⟨[5,13,14,11], some 10⟩, .f ⟨[11,7,10,4], some 2⟩, .f ⟨[2,9,8,5,6], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[4,13,9], some 14⟩, .f ⟨[15,12,10,7,0], some 10⟩, .f ⟨[6,9,4,8,7,1], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[10,7,4], none⟩, .f ⟨[15,13,1,15,8], none⟩, .f ⟨[6,10,5,7,14], some 16⟩, .f ⟨[13,0,11,15,9], some 14⟩, .f ⟨[4,4,2,8,6,5], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[13,8,13,2], none⟩, .f ⟨[4,12,12,6], some 4⟩, .f ⟨[9,5,5,13], some 8⟩, .f ⟨[18,10,11,6], some 18⟩, .f ⟨[9,10,3,8,15], none⟩, .f ⟨[10,0,4,11,14], some 12⟩, .f ⟨[1,1,4,6,7,8], none⟩]),
  (⟨[7], some 18⟩, [.r ⟨[], some 18⟩, .r ⟨[16], some 18⟩, .f ⟨[15,13,14], some 18⟩, .f ⟨[6,10,9,14], none⟩, .f ⟨[13,1,0,10], none⟩, .f ⟨[4,5,1,1], some 2⟩])]

theorem directHq0_checked :
    testRow starts [7,16] bannedHq0 directHq0 = true := by
  decide +kernel

def bannedHq1 : List P := [[8], [9], [10], [13], [15], [16], [17], [18]]
def directHq1 : List Trace := [
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[9,7,0], some 10⟩, .f ⟨[15,12,9,15,1], some 0⟩, .f ⟨[6,9,3,6,7,1], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[10,4,11,7], some 2⟩, .f ⟨[1,5,6,9,9], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩, .f ⟨[15,12,14,9], some 10⟩, .f ⟨[6,9,8,5,1], none⟩]),
  (⟨[13,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[15,12,15], none⟩, .f ⟨[6,9,9], some 12⟩, .f ⟨[13,9,9], some 4⟩, .f ⟨[4,3,9,14], none⟩, .f ⟨[8,7,9,9], none⟩]),
  (⟨[15], some 16⟩, [.r ⟨[], some 16⟩, .f ⟨[15,13], some 14⟩, .f ⟨[6,10,9], none⟩, .f ⟨[13,1,0], none⟩, .f ⟨[4,5,1], some 0⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[18,14,1], some 0⟩, .f ⟨[15,13,18,9,3], some 0⟩, .f ⟨[6,10,13,8,13,3], none⟩, .f ⟨[13,1,7,18,6,7], none⟩, .f ⟨[4,5,8,16,15,13], some 14⟩, .f ⟨[8,10,17,13,12,8], some 10⟩, .f ⟨[17,1,16,8,5,18], some 0⟩, .f ⟨[8,9,8,15,13,14,9], none⟩, .f ⟨[16,18,17,11,8,10,0], none⟩, .f ⟨[7,16,17,10,10,9,1], some 0⟩, .f ⟨[15,13,16,2,1,9,3], some 0⟩, .f ⟨[6,10,11,9,3,10,12,3], none⟩, .f ⟨[13,1,3,9,8,1,5,7], none⟩, .f ⟨[4,5,4,12,17,9,6,12], some 14⟩, .f ⟨[8,10,9,5,15,9,14,5], some 10⟩, .f ⟨[17,0,9,12,11,0,9,12], some 0⟩, .f ⟨[8,8,10,2,5,2,10,2,3], none⟩, .f ⟨[16,17,0,5,10,5,0,5,6], none⟩, .f ⟨[7,15,8,5,6,6,5,5,11], some 12⟩, .f ⟨[15,10,17,10,12,12,10,11,3], some 6⟩, .f ⟨[6,7,9,9,4,6,4,3,5,9], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,9,10,9,8], none⟩, .f ⟨[15,13,0,0,1,9,17], none⟩, .f ⟨[6,10,4,0,1,11,7], some 16⟩, .f ⟨[13,0,9,0,3,2,16], some 12⟩, .f ⟨[4,4,9,9,3,5,9,10], none⟩, .f ⟨[8,8,18,18,6,11,9,1], none⟩, .f ⟨[16,17,17,17,14,2,9,3], none⟩, .f ⟨[7,15,16,16,13,7,11,12], some 6⟩, .f ⟨[15,11,14,14,7,16,3,5], some 14⟩, .f ⟨[6,8,7,10,12,14,10,8,10], none⟩, .f ⟨[12,16,15,1,6,10,1,18,1], none⟩, .f ⟨[3,10,13,7,7,7,2,10,10], some 2⟩, .f ⟨[7,1,7,15,14,14,5,1,1], some 6⟩, .f ⟨[14,2,15,11,10,9,11,2,2], some 12⟩, .f ⟨[5,7,8,8,3,1,2,4,4,5], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩, .f ⟨[15,12,15], some 0⟩, .f ⟨[6,9,9,6], none⟩])]

theorem directHq1_checked :
    testRow starts [7,16] bannedHq1 directHq1 = true := by
  decide +kernel

def bannedHq2 : List P := [[2,2], [4,4], [6,10], [8,9], [9,16], [10,6], [13,0], [1,7,11]]
def directHq2 : List Trace := [
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[6,14], some 16⟩, .f ⟨[15,12,14,9], some 14⟩, .f ⟨[6,9,8,5,5], none⟩]),
  (⟨[4,4,9,17,11,11], none⟩, [.r ⟨[9,17,11,11], none⟩, .f ⟨[15,13,0,16,4,4], none⟩, .f ⟨[6,10,4,7,11,8], some 8⟩, .f ⟨[13,0,9,15,2,17], some 16⟩, .f ⟨[4,4,10,5,8,10,15], none⟩, .f ⟨[8,9,0,11,17,1,12], none⟩, .f ⟨[16,18,1,3,15,4,5], none⟩, .f ⟨[7,16,10,4,9,10,9], some 10⟩, .f ⟨[15,13,1,10,9,1,0], some 2⟩, .f ⟨[6,10,5,2,0,11,1,2], none⟩, .f ⟨[13,0,11,4,1,2,3,4], none⟩, .f ⟨[4,4,2,6,5,3,5,7], some 8⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩, .f ⟨[15,12,9,8,12], some 8⟩, .f ⟨[6,9,2,18,11,11], none⟩, .f ⟨[12,18,5,17,4,4], none⟩, .f ⟨[3,12,14,13,12,8], some 8⟩, .f ⟨[7,5,10,8,5,17], some 16⟩, .f ⟨[14,11,0,17,11,15], some 14⟩, .f ⟨[5,7,2,8,10,8,11], none⟩, .f ⟨[10,14,4,17,0,18,3], none⟩, .f ⟨[1,6,9,12,8,9,12], some 6⟩, .f ⟨[2,13,9,4,18,9,4], some 14⟩, .f ⟨[5,6,9,10,16,9,10], some 8⟩, .f ⟨[10,13,9,1,14,0,1], some 18⟩, .f ⟨[1,5,3,11,6,5,1,10], none⟩, .f ⟨[2,10,7,2,13,10,3,1], none⟩, .f ⟨[5,0,15,5,7,1,7,2], none⟩, .f ⟨[10,1,10,11,14,2,14,4], none⟩, .f ⟨[1,2,2,3,7,7,7,9], some 8⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩, .f ⟨[15,12,15,1], some 0⟩, .f ⟨[6,9,9,7,1], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[10,6,12,11,7], some 2⟩, .f ⟨[1,7,9,5,9,9], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩, .f ⟨[15,13,10], some 10⟩, .f ⟨[6,10,5,2], none⟩, .f ⟨[13,0,11,4], none⟩, .f ⟨[4,4,2,6], some 8⟩]),
  (⟨[13,0,9,8,12], some 8⟩, [.r ⟨[9,8,12], some 8⟩, .f ⟨[15,12,9,18,4], some 18⟩, .f ⟨[6,9,3,9,13,13], none⟩, .f ⟨[12,18,7,9,7,8], none⟩, .f ⟨[3,12,16,16,16,15], some 16⟩, .f ⟨[7,5,14,14,14,12], some 14⟩, .f ⟨[14,11,9,10,10,6], some 10⟩, .f ⟨[5,7,2,1,2,7,7], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩, .f ⟨[15,13,2], none⟩, .f ⟨[6,10,6], some 4⟩, .f ⟨[13,0,13], some 8⟩, .f ⟨[4,4,4,12], none⟩, .f ⟨[8,8,9,5], none⟩])]

theorem directHq2_checked :
    testRow starts [7,16] bannedHq2 directHq2 = true := by
  decide +kernel

def bannedHq3 : List P := [[2,2,6], [5,10,7], [6,10,4], [7,16,14], [8,9,7], [15,8,15], [16,18,14], [4,4,13,9]]
def directHq3 : List Trace := [
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[14], some 16⟩, .f ⟨[15,13,10], some 14⟩, .f ⟨[6,10,5,6], none⟩, .f ⟨[13,0,11,12], none⟩, .f ⟨[4,4,2,5], some 6⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩, .f ⟨[15,12,9], none⟩, .f ⟨[6,9,3], some 0⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩, .f ⟨[15,12,9,12], some 8⟩, .f ⟨[6,9,3,3,11], none⟩, .f ⟨[12,18,6,7,3], none⟩, .f ⟨[3,12,15,13,10], some 6⟩, .f ⟨[7,5,12,8,1], some 14⟩, .f ⟨[14,11,4,17,3], some 8⟩, .f ⟨[5,7,6,12,11,11], none⟩, .f ⟨[10,14,13,5,4,4], none⟩, .f ⟨[1,6,9,9,9,8], some 8⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩, .f ⟨[15,12,13,2], none⟩, .f ⟨[6,9,7,6], some 4⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩, .f ⟨[15,12,2], some 0⟩, .f ⟨[6,9,5,2], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[6,14,14,11,11,7], some 2⟩, .f ⟨[13,9,10,4,3,15], some 4⟩, .f ⟨[4,4,1,5,7,9,10], none⟩, .f ⟨[8,8,2,10,15,9,1], none⟩, .f ⟨[16,16,5,1,11,9,3], none⟩, .f ⟨[7,14,12,6,3,1,13], some 6⟩, .f ⟨[15,9,5,13,6,3,6], some 14⟩, .f ⟨[6,5,15,9,10,9,9,11], none⟩, .f ⟨[12,11,11,0,2,0,0,4], none⟩, .f ⟨[3,5,4,2,2,2,0,4], some 8⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩, .f ⟨[15,12,3], some 0⟩, .f ⟨[6,9,6,3], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩, .f ⟨[15,13], some 10⟩, .f ⟨[6,10,5], none⟩, .f ⟨[13,0,11], none⟩, .f ⟨[4,4,2], some 4⟩])]

theorem directHq3_checked :
    testRow starts [7,16] bannedHq3 directHq3 = true := by
  decide +kernel

def bannedHq4 : List P := [[7,16,14,6], [8,9,7,0], [8,9,9,15], [16,18,14,1], [17,9,9,10], [6,14,14,10,11,16], [17,9,9,10,9,8], [11,0,15]]
def directHq4 : List Trace := [
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩, .f ⟨[15,12,3], none⟩, .f ⟨[6,9,6], some 6⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩, .f ⟨[15,13], some 2⟩, .f ⟨[6,10,6], none⟩, .f ⟨[13,0,13], none⟩, .f ⟨[4,4,4], some 8⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[17,9,9,11,9,13,2], none⟩, .f ⟨[8,8,0,2,2,4,6], some 4⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[15,12], some 2⟩, .f ⟨[6,9,5], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩, .f ⟨[15,12,9,17], none⟩, .f ⟨[6,9,3,8], some 16⟩, .f ⟨[12,18,6,17], some 12⟩, .f ⟨[3,12,15,14,11], none⟩, .f ⟨[7,5,12,10,4], none⟩, .f ⟨[14,11,5,1,9], none⟩, .f ⟨[5,7,7,6,10], some 18⟩, .f ⟨[10,14,14,13,1], some 18⟩, .f ⟨[1,6,10,9,5,10], none⟩, .f ⟨[2,13,0,9,12,1], none⟩, .f ⟨[5,6,2,9,4,3], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[13,9,10,2,4,14,9,13,2], none⟩, .f ⟨[4,4,1,3,6,9,5,4,6], some 4⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩, .f ⟨[15,13], none⟩, .f ⟨[6,10], some 8⟩, .f ⟨[13,0], some 18⟩, .f ⟨[4,4,9], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[2,2,6,11,11,7], some 2⟩, .f ⟨[4,4,13,3,3,15], some 4⟩, .f ⟨[8,9,6,7,7,10], some 10⟩, .f ⟨[16,18,12,14,15,1], some 2⟩, .f ⟨[7,16,12,8,11,7,3], none⟩, .l ⟨[12,8,11,7,3], none⟩, .f ⟨[2,2,6,9,11,10,9,10], some 6⟩, .f ⟨[4,4,13,9,3,2,0,1], some 14⟩, .f ⟨[8,9,6,9,7,4,0,3], some 8⟩])]

theorem directHq4_checked :
    testRow starts [7,16] bannedHq4 directHq4 = true := by
  decide +kernel

def bannedHq5 : List P := [[11,0], [7,14,7,2,3], [8,9,9,15,4,4], [10,6,14], [13,7], [18,7], [5,10], [6,10,4,4,6]]
def directHq5 : List Trace := [
  (⟨[11,0,15,8], none⟩, [.r ⟨[15,8], none⟩, .f ⟨[15,13,11,17], none⟩, .f ⟨[6,10,6,10], some 16⟩, .f ⟨[13,0,14,1], some 14⟩, .f ⟨[4,4,5,6,6], none⟩]),
  (⟨[7,14,7,2,3,9,13], none⟩, [.r ⟨[9,13], none⟩, .f ⟨[15,13,0,8], none⟩, .f ⟨[6,10,4,8], some 16⟩, .f ⟨[13,0,9,17], some 12⟩, .f ⟨[4,4,10,7,11], none⟩, .f ⟨[8,9,0,16,3], none⟩, .f ⟨[16,18,1,12,7], none⟩, .f ⟨[7,16,10,4,10], some 14⟩, .f ⟨[15,13,1,10,1], some 10⟩, .f ⟨[6,10,5,2,2,2], none⟩, .f ⟨[13,0,11,4,4,4], none⟩, .f ⟨[4,4,2,6,8,8], some 8⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[], none⟩, .f ⟨[15,13], none⟩, .f ⟨[6,10], some 8⟩, .f ⟨[13,0], some 18⟩, .f ⟨[4,4,9], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[], some 14⟩, .f ⟨[15,13], some 10⟩, .f ⟨[6,10,5], none⟩, .f ⟨[13,0,11], none⟩, .f ⟨[4,4,2], some 4⟩]),
  (⟨[13,7], none⟩, [.r ⟨[], none⟩, .f ⟨[15,13], none⟩, .f ⟨[6,10], some 8⟩, .f ⟨[13,0], some 18⟩, .f ⟨[4,4,9], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[15,12], some 2⟩, .f ⟨[6,9,5], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[7,4], none⟩, .f ⟨[15,12,15,8], none⟩, .f ⟨[6,9,9,14], some 16⟩, .f ⟨[13,9,9,9], some 14⟩, .f ⟨[4,4,0,0,5], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[], some 4⟩, .f ⟨[15,12], some 10⟩, .f ⟨[6,9,4], none⟩])]

theorem directHq5_checked :
    testRow starts [7,16] bannedHq5 directHq5 = true := by
  decide +kernel

def bannedHq6 : List P := [[11], [5,2], [15,13,9,13]]
def directHq6 : List Trace := [
  (⟨[11,0,15,8], none⟩, [.r ⟨[0,15,8], none⟩, .f ⟨[15,12,2,10,17], none⟩, .f ⟨[6,9,5,3,9], some 16⟩, .f ⟨[12,18,10,7,9], some 12⟩, .f ⟨[3,12,10,8,17,2], none⟩, .f ⟨[7,5,1,18,14,5], none⟩, .f ⟨[14,10,3,17,9,11], none⟩, .f ⟨[5,6,4,11,8,2], some 4⟩, .f ⟨[10,12,9,2,17,4], some 8⟩, .f ⟨[1,4,2,12,10,12,12], none⟩, .f ⟨[2,8,5,5,2,6,6], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[14,6,1], none⟩, .f ⟨[10,5,8,13,2], none⟩, .f ⟨[1,6,13,12,6], some 4⟩, .f ⟨[2,13,7,5,13], some 8⟩, .f ⟨[5,6,15,11,6], some 18⟩, .f ⟨[10,13,11,3,14], some 16⟩, .f ⟨[1,5,6,5,8,12], none⟩, .f ⟨[2,10,12,10,17,5], none⟩, .f ⟨[5,1,6,2,15,11], none⟩, .f ⟨[10,2,12,5,11,4], none⟩, .f ⟨[1,3,5,8,7,6], some 8⟩]),
  (⟨[15,13,9,13,2], none⟩, [.r ⟨[2], none⟩, .f ⟨[15,12,5], none⟩, .f ⟨[6,9,8], some 10⟩, .f ⟨[12,18,17], some 0⟩, .f ⟨[3,12,17,8], none⟩, .f ⟨[7,5,15,17], none⟩, .f ⟨[14,11,11,16], none⟩, .f ⟨[5,7,4,9], some 14⟩, .f ⟨[10,14,9,9], some 8⟩, .f ⟨[1,6,4,9,18], none⟩, .f ⟨[2,12,9,9,17], none⟩, .f ⟨[5,5,0,0,16], none⟩, .f ⟨[10,10,0,1,13], none⟩, .f ⟨[1,2,1,1,5], some 8⟩])]

theorem directHq6_checked :
    testRow starts [7,16] bannedHq6 directHq6 = true := by
  decide +kernel

def bannedHq : List P := bannedHq0 ++ bannedHq1 ++ bannedHq2 ++ bannedHq3 ++ bannedHq4 ++ bannedHq5 ++ bannedHq6
def directHq : List Trace := directHq0 ++ directHq1 ++ directHq2 ++ directHq3 ++ directHq4 ++ directHq5 ++ directHq6

theorem directHq_checked :
    testRow starts [7,16] bannedHq directHq = true :=
  (joinHq (joinHq (joinHq (joinHq (joinHq (joinHq directHq0_checked directHq1_checked) directHq2_checked) directHq3_checked) directHq4_checked) directHq5_checked) directHq6_checked)

end Fusion196.FortySix
