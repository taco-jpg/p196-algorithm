import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0000
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0001
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0002
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0003
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0004
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0005
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0006
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0007
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0008
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0009
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0010
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0011
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0012
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0013
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0014
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0015
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0016
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0017
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0018
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0019
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0020
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0021
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0022
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0023
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0024
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0025
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0026
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0027
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0028
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0029
import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Block0030

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open StagedCertificate

private theorem transition_mask_fast_certificate :
    ∀ s : Fin originalStates, transitionMaskRow s.val := by
  intro s
  change transitionMaskRow s.val
  have hs : s.val < 7877 := s.isLt
  by_cases hcut0 : s.val < 3840
  · by_cases hcut1 : s.val < 1792
    · by_cases hcut2 : s.val < 768
      · by_cases hcut3 : s.val < 256
        · have hi : s.val - 0 < 256 := by omega
          have heq : 0 + (s.val - 0) = s.val := by omega
          simpa only [heq] using (transition_mask_block_0000 ⟨s.val - 0, hi⟩)
        · by_cases hcut4 : s.val < 512
          · have hi : s.val - 256 < 256 := by omega
            have heq : 256 + (s.val - 256) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0001 ⟨s.val - 256, hi⟩)
          · have hi : s.val - 512 < 256 := by omega
            have heq : 512 + (s.val - 512) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0002 ⟨s.val - 512, hi⟩)
      · by_cases hcut5 : s.val < 1280
        · by_cases hcut6 : s.val < 1024
          · have hi : s.val - 768 < 256 := by omega
            have heq : 768 + (s.val - 768) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0003 ⟨s.val - 768, hi⟩)
          · have hi : s.val - 1024 < 256 := by omega
            have heq : 1024 + (s.val - 1024) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0004 ⟨s.val - 1024, hi⟩)
        · by_cases hcut7 : s.val < 1536
          · have hi : s.val - 1280 < 256 := by omega
            have heq : 1280 + (s.val - 1280) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0005 ⟨s.val - 1280, hi⟩)
          · have hi : s.val - 1536 < 256 := by omega
            have heq : 1536 + (s.val - 1536) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0006 ⟨s.val - 1536, hi⟩)
    · by_cases hcut8 : s.val < 2816
      · by_cases hcut9 : s.val < 2304
        · by_cases hcut10 : s.val < 2048
          · have hi : s.val - 1792 < 256 := by omega
            have heq : 1792 + (s.val - 1792) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0007 ⟨s.val - 1792, hi⟩)
          · have hi : s.val - 2048 < 256 := by omega
            have heq : 2048 + (s.val - 2048) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0008 ⟨s.val - 2048, hi⟩)
        · by_cases hcut11 : s.val < 2560
          · have hi : s.val - 2304 < 256 := by omega
            have heq : 2304 + (s.val - 2304) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0009 ⟨s.val - 2304, hi⟩)
          · have hi : s.val - 2560 < 256 := by omega
            have heq : 2560 + (s.val - 2560) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0010 ⟨s.val - 2560, hi⟩)
      · by_cases hcut12 : s.val < 3328
        · by_cases hcut13 : s.val < 3072
          · have hi : s.val - 2816 < 256 := by omega
            have heq : 2816 + (s.val - 2816) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0011 ⟨s.val - 2816, hi⟩)
          · have hi : s.val - 3072 < 256 := by omega
            have heq : 3072 + (s.val - 3072) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0012 ⟨s.val - 3072, hi⟩)
        · by_cases hcut14 : s.val < 3584
          · have hi : s.val - 3328 < 256 := by omega
            have heq : 3328 + (s.val - 3328) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0013 ⟨s.val - 3328, hi⟩)
          · have hi : s.val - 3584 < 256 := by omega
            have heq : 3584 + (s.val - 3584) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0014 ⟨s.val - 3584, hi⟩)
  · by_cases hcut15 : s.val < 5888
    · by_cases hcut16 : s.val < 4864
      · by_cases hcut17 : s.val < 4352
        · by_cases hcut18 : s.val < 4096
          · have hi : s.val - 3840 < 256 := by omega
            have heq : 3840 + (s.val - 3840) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0015 ⟨s.val - 3840, hi⟩)
          · have hi : s.val - 4096 < 256 := by omega
            have heq : 4096 + (s.val - 4096) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0016 ⟨s.val - 4096, hi⟩)
        · by_cases hcut19 : s.val < 4608
          · have hi : s.val - 4352 < 256 := by omega
            have heq : 4352 + (s.val - 4352) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0017 ⟨s.val - 4352, hi⟩)
          · have hi : s.val - 4608 < 256 := by omega
            have heq : 4608 + (s.val - 4608) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0018 ⟨s.val - 4608, hi⟩)
      · by_cases hcut20 : s.val < 5376
        · by_cases hcut21 : s.val < 5120
          · have hi : s.val - 4864 < 256 := by omega
            have heq : 4864 + (s.val - 4864) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0019 ⟨s.val - 4864, hi⟩)
          · have hi : s.val - 5120 < 256 := by omega
            have heq : 5120 + (s.val - 5120) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0020 ⟨s.val - 5120, hi⟩)
        · by_cases hcut22 : s.val < 5632
          · have hi : s.val - 5376 < 256 := by omega
            have heq : 5376 + (s.val - 5376) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0021 ⟨s.val - 5376, hi⟩)
          · have hi : s.val - 5632 < 256 := by omega
            have heq : 5632 + (s.val - 5632) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0022 ⟨s.val - 5632, hi⟩)
    · by_cases hcut23 : s.val < 6912
      · by_cases hcut24 : s.val < 6400
        · by_cases hcut25 : s.val < 6144
          · have hi : s.val - 5888 < 256 := by omega
            have heq : 5888 + (s.val - 5888) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0023 ⟨s.val - 5888, hi⟩)
          · have hi : s.val - 6144 < 256 := by omega
            have heq : 6144 + (s.val - 6144) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0024 ⟨s.val - 6144, hi⟩)
        · by_cases hcut26 : s.val < 6656
          · have hi : s.val - 6400 < 256 := by omega
            have heq : 6400 + (s.val - 6400) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0025 ⟨s.val - 6400, hi⟩)
          · have hi : s.val - 6656 < 256 := by omega
            have heq : 6656 + (s.val - 6656) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0026 ⟨s.val - 6656, hi⟩)
      · by_cases hcut27 : s.val < 7424
        · by_cases hcut28 : s.val < 7168
          · have hi : s.val - 6912 < 256 := by omega
            have heq : 6912 + (s.val - 6912) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0027 ⟨s.val - 6912, hi⟩)
          · have hi : s.val - 7168 < 256 := by omega
            have heq : 7168 + (s.val - 7168) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0028 ⟨s.val - 7168, hi⟩)
        · by_cases hcut29 : s.val < 7680
          · have hi : s.val - 7424 < 256 := by omega
            have heq : 7424 + (s.val - 7424) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0029 ⟨s.val - 7424, hi⟩)
          · have hi : s.val - 7680 < 197 := by omega
            have heq : 7680 + (s.val - 7680) = s.val := by omega
            simpa only [heq] using (transition_mask_block_0030 ⟨s.val - 7680, hi⟩)

theorem transition_mask_certificate :
    ∀ s : Fin originalStates,
      mapState s.val < quotientStates ∧
      originalOutput s.val = quotientOutput (mapState s.val) ∧
      ∀ a : Fin 19,
        originalStep s.val a < originalStates ∧
        mapState (originalStep s.val a) = quotientStep (mapState s.val) a := by
  intro s
  simpa only [transitionMaskRow, fastMapState_eq, fastOriginalOutput_eq,
    fastQuotientOutput_eq, fastOriginalStep_eq, fastQuotientStep_eq] using
      (transition_mask_fast_certificate s)

private theorem run_equivalence (s : Nat) (hs : s < originalStates)
    (xs : List (Fin 19)) :
    originalRun s xs < originalStates ∧
    mapState (originalRun s xs) = quotientRun (mapState s) xs := by
  induction xs generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | cons a xs ih =>
      have ht := (transition_mask_certificate ⟨s, hs⟩).2.2 a
      have hr := ih (s := originalStep s a) ht.1
      refine ⟨hr.1, ?_⟩
      change mapState (originalRun (originalStep s a) xs) =
        quotientRun (quotientStep (mapState s) a) xs
      rw [hr.2, ht.2]

/-- Exact agreement of all eleven terminal bits after every finite input word.
In particular, None and Some 0 are kept as different output slots. -/
theorem quotient_language_eq (xs : List (Fin 19)) :
    originalOutput (originalRun 0 xs) =
      quotientOutput (quotientRun (mapState 0) xs) := by
  have hr := run_equivalence 0 (by decide) xs
  have hm := (transition_mask_certificate ⟨originalRun 0 xs, hr.1⟩).2.1
  simpa only [hr.2] using hm

#print axioms transition_mask_certificate
#print axioms quotient_language_eq

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
