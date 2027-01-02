import P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart03

namespace P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion

example : (predecessors ⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_023

example : (predecessors ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_024

example : (predecessors ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_025

example : (predecessors ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_026

example : (predecessors ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩, ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩, ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩, ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩, ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩, ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩, ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩, ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩, ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩, ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩, ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩, ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_027

example : (predecessors ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_028

example : (predecessors ⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_029

example : (predecessors ⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_030

example : (predecessors ⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_031

example : (predecessors ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_032

example : (predecessors ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_033

example : (predecessors ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_034

example : (predecessors ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_035

example : (predecessors ⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_036

example : (predecessors ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_037

example : (predecessors ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_038

example : (predecessors ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_039

example : (predecessors ⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_040

example : (predecessors ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_041

example : (predecessors ⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_042

example : (predecessors ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_043

example : (predecessors ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_044

example : (predecessors ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_045

example : (predecessors ⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_046

example : (predecessors ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_047

example : (predecessors ⟨[6, 4, 10, 9, 3, 14, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_048

example : (predecessors ⟨[12, 9, 0, 9, 8, 9, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 9, 3, 14, 13], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_049

example : (predecessors ⟨[6, 4, 10, 4, 4, 9, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_050

example : (predecessors ⟨[12, 9, 0, 9, 8, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 4, 4, 9, 4], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_051

example : (predecessors ⟨[12, 9, 0, 9, 8, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_052

example : (predecessors ⟨[3, 2, 5, 4, 7, 2, 2], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_053

example : (predecessors ⟨[6, 4, 10, 8, 14, 4, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 4, 7, 2, 2], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_054

example : (predecessors ⟨[12, 9, 0, 18, 8, 9, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 14, 4, 4], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_055

example : (predecessors ⟨[12, 9, 0, 18, 8, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_056

example : (predecessors ⟨[1, 11, 2, 2, 3, 12, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_057

example : (predecessors ⟨[3, 2, 5, 4, 7, 4, 9], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 2, 2, 3, 12, 4], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_058

example : (predecessors ⟨[6, 4, 10, 8, 14, 8, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 4, 7, 4, 9], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_059

example : (predecessors ⟨[12, 9, 0, 18, 8, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 14, 8, 18], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_060

example : (predecessors ⟨[6, 4, 10, 8, 18, 18, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_061

example : (predecessors ⟨[12, 9, 0, 18, 17, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 18, 18, 13], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_062

example : (predecessors ⟨[12, 9, 0, 18, 17, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_063

example : (predecessors ⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩, ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩, ⟨[12, 9, 0, 9, 8, 9, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 8, 9, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 17, 18, 8], none⟩, ⟨[12, 9, 0, 18, 17, 18, 17], none⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_064

example : (predecessors ⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_065

example : (predecessors ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_066

example : (predecessors ⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_067

example : (predecessors ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_068

example : (predecessors ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_069

example : (predecessors ⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_070

example : (predecessors ⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_071

example : (predecessors ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_072

example : (predecessors ⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_073

example : (predecessors ⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_074

example : (predecessors ⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_075

example : (predecessors ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_076

example : (predecessors ⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_077

example : (predecessors ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_078

example : (predecessors ⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_079

example : (predecessors ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_080

example : (predecessors ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_081

example : (predecessors ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩, ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩, ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩, ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩, ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩, ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩, ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩, ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩, ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩, ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩, ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩, ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩, ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩, ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩, ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩, ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩, ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩, ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩] : List Word))) = true := @P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_082

end P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
