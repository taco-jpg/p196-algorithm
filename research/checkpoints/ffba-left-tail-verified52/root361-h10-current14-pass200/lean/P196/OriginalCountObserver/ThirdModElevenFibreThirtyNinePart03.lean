import P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02

namespace P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000


theorem h10_parent_cover_023 :
    (predecessors ⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_023

theorem h10_parent_cover_024 :
    (predecessors ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_024

theorem h10_parent_cover_025 :
    (predecessors ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_025

theorem h10_parent_cover_026 :
    (predecessors ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_026

theorem h10_parent_cover_027 :
    (predecessors ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩, ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩, ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩, ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩, ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩, ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩, ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩, ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩, ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩, ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩, ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩, ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_027

theorem h10_parent_cover_028 :
    (predecessors ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_028

theorem h10_parent_cover_029 :
    (predecessors ⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_029

theorem h10_parent_cover_030 :
    (predecessors ⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_030

theorem h10_parent_cover_031 :
    (predecessors ⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_031

theorem h10_parent_cover_032 :
    (predecessors ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_032

theorem h10_parent_cover_033 :
    (predecessors ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_033

theorem h10_parent_cover_034 :
    (predecessors ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_034

theorem h10_parent_cover_035 :
    (predecessors ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_035

theorem h10_parent_cover_036 :
    (predecessors ⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_036

theorem h10_parent_cover_037 :
    (predecessors ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_037

theorem h10_parent_cover_038 :
    (predecessors ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_038

theorem h10_parent_cover_039 :
    (predecessors ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_039

theorem h10_parent_cover_040 :
    (predecessors ⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_040

theorem h10_parent_cover_041 :
    (predecessors ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_041

theorem h10_parent_cover_042 :
    (predecessors ⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_042

theorem h10_parent_cover_043 :
    (predecessors ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_043

theorem h10_parent_cover_044 :
    (predecessors ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_044

theorem h10_parent_cover_045 :
    (predecessors ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_045

theorem h10_parent_cover_046 :
    (predecessors ⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_046

theorem h10_parent_cover_047 :
    (predecessors ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_047

theorem h10_parent_cover_048 :
    (predecessors ⟨[6, 4, 10, 9, 3, 14, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_048

theorem h10_parent_cover_049 :
    (predecessors ⟨[12, 9, 0, 9, 8, 9, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 9, 3, 14, 13], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_049

theorem h10_parent_cover_050 :
    (predecessors ⟨[6, 4, 10, 4, 4, 9, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_050

theorem h10_parent_cover_051 :
    (predecessors ⟨[12, 9, 0, 9, 8, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 4, 4, 9, 4], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_051

theorem h10_parent_cover_052 :
    (predecessors ⟨[12, 9, 0, 9, 8, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_052

theorem h10_parent_cover_053 :
    (predecessors ⟨[3, 2, 5, 4, 7, 2, 2], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_053

theorem h10_parent_cover_054 :
    (predecessors ⟨[6, 4, 10, 8, 14, 4, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 4, 7, 2, 2], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_054

theorem h10_parent_cover_055 :
    (predecessors ⟨[12, 9, 0, 18, 8, 9, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 14, 4, 4], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_055

theorem h10_parent_cover_056 :
    (predecessors ⟨[12, 9, 0, 18, 8, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_056

theorem h10_parent_cover_057 :
    (predecessors ⟨[1, 11, 2, 2, 3, 12, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_057

theorem h10_parent_cover_058 :
    (predecessors ⟨[3, 2, 5, 4, 7, 4, 9], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 2, 2, 3, 12, 4], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_058

theorem h10_parent_cover_059 :
    (predecessors ⟨[6, 4, 10, 8, 14, 8, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 4, 7, 4, 9], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_059

theorem h10_parent_cover_060 :
    (predecessors ⟨[12, 9, 0, 18, 8, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 14, 8, 18], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_060

theorem h10_parent_cover_061 :
    (predecessors ⟨[6, 4, 10, 8, 18, 18, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_061

theorem h10_parent_cover_062 :
    (predecessors ⟨[12, 9, 0, 18, 17, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 18, 18, 13], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_062

theorem h10_parent_cover_063 :
    (predecessors ⟨[12, 9, 0, 18, 17, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_063

theorem h10_parent_cover_064 :
    (predecessors ⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩, ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩, ⟨[12, 9, 0, 9, 8, 9, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 8, 9, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 17, 18, 8], none⟩, ⟨[12, 9, 0, 18, 17, 18, 17], none⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_064

theorem h10_parent_cover_065 :
    (predecessors ⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_065

theorem h10_parent_cover_066 :
    (predecessors ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_066

theorem h10_parent_cover_067 :
    (predecessors ⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_067

theorem h10_parent_cover_068 :
    (predecessors ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_068

theorem h10_parent_cover_069 :
    (predecessors ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_069

theorem h10_parent_cover_070 :
    (predecessors ⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_070

theorem h10_parent_cover_071 :
    (predecessors ⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_071

theorem h10_parent_cover_072 :
    (predecessors ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_072

theorem h10_parent_cover_073 :
    (predecessors ⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_073

theorem h10_parent_cover_074 :
    (predecessors ⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_074

theorem h10_parent_cover_075 :
    (predecessors ⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_075

theorem h10_parent_cover_076 :
    (predecessors ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_076

theorem h10_parent_cover_077 :
    (predecessors ⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_077

theorem h10_parent_cover_078 :
    (predecessors ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_078

theorem h10_parent_cover_079 :
    (predecessors ⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_079

theorem h10_parent_cover_080 :
    (predecessors ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_080

theorem h10_parent_cover_081 :
    (predecessors ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_081

theorem h10_parent_cover_082 :
    (predecessors ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩, ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩, ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩, ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩, ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩, ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩, ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩, ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩, ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩, ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩, ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩, ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩, ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩, ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩, ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩, ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩, ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩, ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_082

end P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
