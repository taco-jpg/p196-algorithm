import P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02

namespace P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion

example : ∀ (w : Word) (hw : w ∈ fibre39)
    (h : ThirdModElevenImage w),
    w ∈ survivors8 := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_mem

example : ∀ (w : Word) (hw : w ∈ survivors8),
    ThirdModElevenImage w := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivor_has_third_history

example : ∀ (w : Word) (hw : w ∈ fibre39),
    ThirdModElevenImage w ↔ w ∈ survivors8 := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_iff

example : ∀ (w : Word) (hw : w ∈ fibre39),
    ThirdHistoryDomain w ↔ w ∈ survivors8 := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_domain_fibre_iff

example : ∀ (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ fibre39),
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ survivors8 := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.literal196_fibre_restriction

example : ∀ (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 8 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ fibre39),
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ survivors8 := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.canonical_fibre_restriction

example : ∀ (w : Word),
    Prop := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenReady

example : ∀ (w : Word) (h : ModElevenReady w),
    ModElevenReady (stepWord w) := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.mod_eleven_ready_step

example : ∀ (w : Word),
    List Word := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.validPredecessors

example : ∀ (p w : Word),
    p ∈ validPredecessors w ↔ ModElevenReady p ∧ stepWord p = w := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.valid_predecessors_exact

example : Nat → Word → Prop := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenHistory

example : Nat → Word → Bool := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.historyCheck

example : ∀ (n : Nat) (w : Word),
    historyCheck n w = true ↔ ModElevenHistory n w := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_check_exact

example : ∀ (n : Nat) (w : Word) (h : ModElevenHistory n w),
    ModElevenReady w := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_ready

example : ∀ (n : Nat) (w : Word)
    (h : ModElevenHistory n w),
    ModElevenHistory n (stepWord w) := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_forward_closed

example : ∀ (n L : Nat) (q : Nat → Nat)
    (ha : Admissible L q)
    (h : ModElevenHistory n (foldPrefix L q)),
    ModElevenHistory n
      (foldPrefix (nextWidth q L) (nextColumns q L)) := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_original_forward_closed

example : ∀ (n : Nat) (w : Word)
    (h : ModElevenHistory (n + 3) w),
    ThirdModElevenImage w := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_supplies_third

example : ∀ (n : Nat) (w : Word) (ps : List Word)
    (hcover : (predecessors w).all
      (fun p => decide (V p % 11 = 0 → p ∈ ps)) = true)
    (hchildren : ∀ p, p ∈ ps → historyCheck n p = false),
    historyCheck (n + 1) w = false := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_false_from_parent_cover

example : ∀ (n : Nat) (p w : Word) (hp : ModElevenReady p)
    (he : stepWord p = w) (hh : historyCheck n p = true),
    historyCheck (n + 1) w = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_true_from_parent

example : (predecessors ⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_000

example : (predecessors ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_001

example : (predecessors ⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_002

example : (predecessors ⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_003

example : (predecessors ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_004

example : (predecessors ⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_005

example : (predecessors ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_006

example : (predecessors ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_007

example : (predecessors ⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_008

example : (predecessors ⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_009

example : (predecessors ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_010

example : (predecessors ⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_011

example : (predecessors ⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_012

example : (predecessors ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_013

example : (predecessors ⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_014

example : (predecessors ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_015

example : (predecessors ⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_016

example : (predecessors ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_017

example : (predecessors ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_018

example : (predecessors ⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_019

example : (predecessors ⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_020

example : (predecessors ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_021

example : (predecessors ⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_022

end P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
