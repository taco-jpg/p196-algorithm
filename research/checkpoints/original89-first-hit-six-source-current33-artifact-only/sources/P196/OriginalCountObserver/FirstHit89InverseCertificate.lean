import P196.OriginalCountObserver.FirstHit89QueryData
import P196.OriginalCountObserver.FirstHit89PrefixFamily

namespace P196.OriginalCountObserver.FirstHit89FibreCertificate

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.StageThirtyThreeInverseCertificate
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89PrefixFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

private theorem letter_cases (a : Fin 19) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by
  revert a
  decide +kernel

private theorem supported0 : Supported nextFast compactInitial 0 (carrierValues reach0) := by
  apply supported_zero_lookup
  decide +kernel

private theorem support1_0 :
    (0 = 0 → 0 < 0) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 0 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_1 :
    (0 = 0 → 0 < 1) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 1 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_2 :
    (0 = 0 → 0 < 2) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 2 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_3 :
    (0 = 0 → 0 < 3) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 3 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_4 :
    (0 = 0 → 0 < 4) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 4 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_5 :
    (0 = 0 → 0 < 5) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 5 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_6 :
    (0 = 0 → 0 < 6) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 6 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_7 :
    (0 = 0 → 0 < 7) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 7 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_8 :
    (0 = 0 → 0 < 8) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 8 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_9 :
    (0 = 0 → 0 < 9) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 9 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_10 :
    (0 = 0 → 0 < 10) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 10 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_11 :
    (0 = 0 → 0 < 11) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 11 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_12 :
    (0 = 0 → 0 < 12) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 12 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_13 :
    (0 = 0 → 0 < 13) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 13 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_14 :
    (0 = 0 → 0 < 14) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 14 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_15 :
    (0 = 0 → 0 < 15) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 15 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_16 :
    (0 = 0 → 0 < 16) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 16 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_17 :
    (0 = 0 → 0 < 17) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 17 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem support1_18 :
    (0 = 0 → 0 < 18) →
      ∀ s, s ∈ carrierValues reach0 →
      ∀ t, t ∈ nextFast 18 s → carrierFind reach1 (code t) = some t := by
  decide +kernel

private theorem supported1 : Supported nextFast compactInitial 1 (carrierValues reach1) := by
  apply supported_succ_lookup reach0 reach1 0 supported0
  intro a ha
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact support1_0 ha
  · exact support1_1 ha
  · exact support1_2 ha
  · exact support1_3 ha
  · exact support1_4 ha
  · exact support1_5 ha
  · exact support1_6 ha
  · exact support1_7 ha
  · exact support1_8 ha
  · exact support1_9 ha
  · exact support1_10 ha
  · exact support1_11 ha
  · exact support1_12 ha
  · exact support1_13 ha
  · exact support1_14 ha
  · exact support1_15 ha
  · exact support1_16 ha
  · exact support1_17 ha
  · exact support1_18 ha

private theorem support2_0 :
    (1 = 0 → 0 < 0) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 0 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_1 :
    (1 = 0 → 0 < 1) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 1 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_2 :
    (1 = 0 → 0 < 2) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 2 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_3 :
    (1 = 0 → 0 < 3) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 3 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_4 :
    (1 = 0 → 0 < 4) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 4 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_5 :
    (1 = 0 → 0 < 5) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 5 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_6 :
    (1 = 0 → 0 < 6) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 6 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_7 :
    (1 = 0 → 0 < 7) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 7 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_8 :
    (1 = 0 → 0 < 8) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 8 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_9 :
    (1 = 0 → 0 < 9) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 9 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_10 :
    (1 = 0 → 0 < 10) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 10 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_11 :
    (1 = 0 → 0 < 11) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 11 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_12 :
    (1 = 0 → 0 < 12) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 12 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_13 :
    (1 = 0 → 0 < 13) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 13 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_14 :
    (1 = 0 → 0 < 14) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 14 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_15 :
    (1 = 0 → 0 < 15) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 15 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_16 :
    (1 = 0 → 0 < 16) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 16 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_17 :
    (1 = 0 → 0 < 17) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 17 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem support2_18 :
    (1 = 0 → 0 < 18) →
      ∀ s, s ∈ carrierValues reach1 →
      ∀ t, t ∈ nextFast 18 s → carrierFind reach2 (code t) = some t := by
  decide +kernel

private theorem supported2 : Supported nextFast compactInitial 2 (carrierValues reach2) := by
  apply supported_succ_lookup reach1 reach2 1 supported1
  intro a ha
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact support2_0 ha
  · exact support2_1 ha
  · exact support2_2 ha
  · exact support2_3 ha
  · exact support2_4 ha
  · exact support2_5 ha
  · exact support2_6 ha
  · exact support2_7 ha
  · exact support2_8 ha
  · exact support2_9 ha
  · exact support2_10 ha
  · exact support2_11 ha
  · exact support2_12 ha
  · exact support2_13 ha
  · exact support2_14 ha
  · exact support2_15 ha
  · exact support2_16 ha
  · exact support2_17 ha
  · exact support2_18 ha

private theorem support3_0 :
    (2 = 0 → 0 < 0) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 0 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_1 :
    (2 = 0 → 0 < 1) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 1 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_2 :
    (2 = 0 → 0 < 2) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 2 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_3 :
    (2 = 0 → 0 < 3) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 3 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_4 :
    (2 = 0 → 0 < 4) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 4 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_5 :
    (2 = 0 → 0 < 5) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 5 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_6 :
    (2 = 0 → 0 < 6) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 6 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_7 :
    (2 = 0 → 0 < 7) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 7 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_8 :
    (2 = 0 → 0 < 8) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 8 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_9 :
    (2 = 0 → 0 < 9) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 9 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_10 :
    (2 = 0 → 0 < 10) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 10 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_11 :
    (2 = 0 → 0 < 11) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 11 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_12 :
    (2 = 0 → 0 < 12) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 12 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_13 :
    (2 = 0 → 0 < 13) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 13 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_14 :
    (2 = 0 → 0 < 14) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 14 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_15 :
    (2 = 0 → 0 < 15) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 15 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_16 :
    (2 = 0 → 0 < 16) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 16 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_17 :
    (2 = 0 → 0 < 17) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 17 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem support3_18 :
    (2 = 0 → 0 < 18) →
      ∀ s, s ∈ carrierValues reach2 →
      ∀ t, t ∈ nextFast 18 s → carrierFind reach3 (code t) = some t := by
  decide +kernel

private theorem supported3 : Supported nextFast compactInitial 3 (carrierValues reach3) := by
  apply supported_succ_lookup reach2 reach3 2 supported2
  intro a ha
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact support3_0 ha
  · exact support3_1 ha
  · exact support3_2 ha
  · exact support3_3 ha
  · exact support3_4 ha
  · exact support3_5 ha
  · exact support3_6 ha
  · exact support3_7 ha
  · exact support3_8 ha
  · exact support3_9 ha
  · exact support3_10 ha
  · exact support3_11 ha
  · exact support3_12 ha
  · exact support3_13 ha
  · exact support3_14 ha
  · exact support3_15 ha
  · exact support3_16 ha
  · exact support3_17 ha
  · exact support3_18 ha

private theorem support4_0 :
    (3 = 0 → 0 < 0) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 0 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_1 :
    (3 = 0 → 0 < 1) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 1 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_2 :
    (3 = 0 → 0 < 2) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 2 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_3 :
    (3 = 0 → 0 < 3) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 3 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_4 :
    (3 = 0 → 0 < 4) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 4 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_5 :
    (3 = 0 → 0 < 5) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 5 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_6 :
    (3 = 0 → 0 < 6) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 6 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_7 :
    (3 = 0 → 0 < 7) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 7 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_8 :
    (3 = 0 → 0 < 8) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 8 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_9 :
    (3 = 0 → 0 < 9) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 9 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_10 :
    (3 = 0 → 0 < 10) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 10 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_11 :
    (3 = 0 → 0 < 11) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 11 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_12 :
    (3 = 0 → 0 < 12) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 12 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_13 :
    (3 = 0 → 0 < 13) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 13 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_14 :
    (3 = 0 → 0 < 14) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 14 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_15 :
    (3 = 0 → 0 < 15) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 15 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_16 :
    (3 = 0 → 0 < 16) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 16 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_17 :
    (3 = 0 → 0 < 17) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 17 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem support4_18 :
    (3 = 0 → 0 < 18) →
      ∀ s, s ∈ carrierValues reach3 →
      ∀ t, t ∈ nextFast 18 s → carrierFind reach4 (code t) = some t := by
  decide +kernel

private theorem supported4 : Supported nextFast compactInitial 4 (carrierValues reach4) := by
  apply supported_succ_lookup reach3 reach4 3 supported3
  intro a ha
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact support4_0 ha
  · exact support4_1 ha
  · exact support4_2 ha
  · exact support4_3 ha
  · exact support4_4 ha
  · exact support4_5 ha
  · exact support4_6 ha
  · exact support4_7 ha
  · exact support4_8 ha
  · exact support4_9 ha
  · exact support4_10 ha
  · exact support4_11 ha
  · exact support4_12 ha
  · exact support4_13 ha
  · exact support4_14 ha
  · exact support4_15 ha
  · exact support4_16 ha
  · exact support4_17 ha
  · exact support4_18 ha

private theorem support5_0 :
    (4 = 0 → 0 < 0) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 0 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_1 :
    (4 = 0 → 0 < 1) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 1 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_2 :
    (4 = 0 → 0 < 2) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 2 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_3 :
    (4 = 0 → 0 < 3) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 3 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_4 :
    (4 = 0 → 0 < 4) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 4 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_5 :
    (4 = 0 → 0 < 5) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 5 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_6 :
    (4 = 0 → 0 < 6) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 6 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_7 :
    (4 = 0 → 0 < 7) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 7 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_8 :
    (4 = 0 → 0 < 8) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 8 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_9 :
    (4 = 0 → 0 < 9) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 9 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_10 :
    (4 = 0 → 0 < 10) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 10 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_11 :
    (4 = 0 → 0 < 11) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 11 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_12 :
    (4 = 0 → 0 < 12) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 12 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_13 :
    (4 = 0 → 0 < 13) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 13 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_14 :
    (4 = 0 → 0 < 14) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 14 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_15 :
    (4 = 0 → 0 < 15) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 15 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_16 :
    (4 = 0 → 0 < 16) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 16 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_17 :
    (4 = 0 → 0 < 17) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 17 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem support5_18 :
    (4 = 0 → 0 < 18) →
      ∀ s, s ∈ carrierValues reach4 →
      ∀ t, t ∈ nextFast 18 s → carrierFind reach5 (code t) = some t := by
  decide +kernel

private theorem supported5 : Supported nextFast compactInitial 5 (carrierValues reach5) := by
  apply supported_succ_lookup reach4 reach5 4 supported4
  intro a ha
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact support5_0 ha
  · exact support5_1 ha
  · exact support5_2 ha
  · exact support5_3 ha
  · exact support5_4 ha
  · exact support5_5 ha
  · exact support5_6 ha
  · exact support5_7 ha
  · exact support5_8 ha
  · exact support5_9 ha
  · exact support5_10 ha
  · exact support5_11 ha
  · exact support5_12 ha
  · exact support5_13 ha
  · exact support5_14 ha
  · exact support5_15 ha
  · exact support5_16 ha
  · exact support5_17 ha
  · exact support5_18 ha

private theorem echo_forces_three (q : Query CompactNode) (m : Fin 9) (r : Fin 11)
    (hMass : ∀ a : Fin 9, q.allowed (.mass a) = true → a = m)
    (hResidue : ∀ a : Fin 11, q.allowed (.residue a) = true → a = r)
    (xs : List Nat) (hx : Eligible 3 xs)
    (ht : test q (run nextFast xs compactInitial) = true) :
    massObserver.run massObserver.start xs = m ∧
    residueObserver.run residueObserver.start xs = r := by
  have he := run_echo_members xs hx.2.1
  have hh := (test_exact q _).mp ht
  exact ⟨hMass _ (hh.1 _ he.1), hResidue _ (hh.1 _ he.2)⟩

private theorem complete59 : Complete nextFast compactInitial 5 query59 answers59 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query59 answers59 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩

private theorem complete58 : Complete nextFast compactInitial 5 query58 answers58 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query58 answers58 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨7, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩

private theorem complete57 : Complete nextFast compactInitial 5 query57 answers57 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query57 answers57 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩

private theorem complete56 : Complete nextFast compactInitial 5 query56 answers56 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query56 answers56 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨7, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩

private theorem complete55 : Complete nextFast compactInitial 5 query55 answers55 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query55 answers55 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩

private theorem complete54 : Complete nextFast compactInitial 5 query54 answers54 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query54 answers54 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨7, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩

private theorem complete53 : Complete nextFast compactInitial 5 query53 answers53 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query53 answers53 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨5, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩

private theorem complete52 : Complete nextFast compactInitial 5 query52 answers52 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query52 answers52 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩

private theorem complete51 : Complete nextFast compactInitial 3 query51 answers51 := by
  apply terminal_family_three_checked query51 answers51 ⟨5, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query51 ⟨5, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete50 : Complete nextFast compactInitial 3 query50 answers50 := by
  apply terminal_family_three_checked query50 answers50 ⟨6, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query50 ⟨6, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete49 : Complete nextFast compactInitial 4 query49 answers49 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query49 answers49 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query50, answers50, ?_, complete50, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query49 query50 choose49_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query51, answers51, ?_, complete51, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query49 query51 choose49_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨6, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete48 : Complete nextFast compactInitial 3 query48 answers48 := by
  apply terminal_family_three_checked query48 answers48 ⟨6, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query48 ⟨6, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete47 : Complete nextFast compactInitial 3 query47 answers47 := by
  apply terminal_family_three_checked query47 answers47 ⟨7, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query47 ⟨7, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete46 : Complete nextFast compactInitial 3 query46 answers46 := by
  apply terminal_family_three_checked query46 answers46 ⟨8, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query46 ⟨8, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete45 : Complete nextFast compactInitial 4 query45 answers45 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query45 answers45 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query46, answers46, ?_, complete46, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query45 query46 choose45_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query47, answers47, ?_, complete47, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query45 query47 choose45_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query48, answers48, ?_, complete48, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query45 query48 choose45_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete44 : Complete nextFast compactInitial 3 query44 answers44 := by
  apply terminal_family_three_checked query44 answers44 ⟨7, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query44 ⟨7, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete43 : Complete nextFast compactInitial 3 query43 answers43 := by
  apply terminal_family_three_checked query43 answers43 ⟨8, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query43 ⟨8, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete42 : Complete nextFast compactInitial 3 query42 answers42 := by
  apply terminal_family_three_checked query42 answers42 ⟨0, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query42 ⟨0, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete41 : Complete nextFast compactInitial 3 query41 answers41 := by
  apply terminal_family_three_checked query41 answers41 ⟨1, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query41 ⟨1, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete40 : Complete nextFast compactInitial 4 query40 answers40 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query40 answers40 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query41, answers41, ?_, complete41, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query40 query41 choose40_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query42, answers42, ?_, complete42, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query40 query42 choose40_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query43, answers43, ?_, complete43, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query40 query43 choose40_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query44, answers44, ?_, complete44, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query40 query44 choose40_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨6, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete39 : Complete nextFast compactInitial 3 query39 answers39 := by
  apply terminal_family_three_checked query39 answers39 ⟨8, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query39 ⟨8, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete38 : Complete nextFast compactInitial 3 query38 answers38 := by
  apply terminal_family_three_checked query38 answers38 ⟨0, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query38 ⟨0, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete37 : Complete nextFast compactInitial 3 query37 answers37 := by
  apply terminal_family_three_checked query37 answers37 ⟨1, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query37 ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete36 : Complete nextFast compactInitial 3 query36 answers36 := by
  apply terminal_family_three_checked query36 answers36 ⟨2, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query36 ⟨2, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete35 : Complete nextFast compactInitial 3 query35 answers35 := by
  apply terminal_family_three_checked query35 answers35 ⟨3, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query35 ⟨3, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete34 : Complete nextFast compactInitial 4 query34 answers34 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query34 answers34 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query35, answers35, ?_, complete35, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach3)
        query34 query35 choose34_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query36, answers36, ?_, complete36, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query34 query36 choose34_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query37, answers37, ?_, complete37, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query34 query37 choose34_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query38, answers38, ?_, complete38, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query34 query38 choose34_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query39, answers39, ?_, complete39, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query34 query39 choose34_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨11, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete33 : Complete nextFast compactInitial 3 query33 answers33 := by
  apply terminal_family_three_checked query33 answers33 ⟨0, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query33 ⟨0, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete32 : Complete nextFast compactInitial 3 query32 answers32 := by
  apply terminal_family_three_checked query32 answers32 ⟨1, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query32 ⟨1, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete31 : Complete nextFast compactInitial 3 query31 answers31 := by
  apply terminal_family_three_checked query31 answers31 ⟨2, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query31 ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete30 : Complete nextFast compactInitial 3 query30 answers30 := by
  apply terminal_family_three_checked query30 answers30 ⟨3, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query30 ⟨3, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete29 : Complete nextFast compactInitial 3 query29 answers29 := by
  apply terminal_family_three_checked query29 answers29 ⟨4, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query29 ⟨4, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete28 : Complete nextFast compactInitial 3 query28 answers28 := by
  apply terminal_family_three_checked query28 answers28 ⟨5, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query28 ⟨5, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete27 : Complete nextFast compactInitial 4 query27 answers27 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query27 answers27 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query28, answers28, ?_, complete28, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach3)
        query27 query28 choose27_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query29, answers29, ?_, complete29, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach3)
        query27 query29 choose27_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query30, answers30, ?_, complete30, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query27 query30 choose27_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query31, answers31, ?_, complete31, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query27 query31 choose27_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query32, answers32, ?_, complete32, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query27 query32 choose27_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query33, answers33, ?_, complete33, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query27 query33 choose27_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨6, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete26 : Complete nextFast compactInitial 3 query26 answers26 := by
  apply terminal_family_three_checked query26 answers26 ⟨1, by decide⟩ ⟨6, by decide⟩
  · exact echo_forces_three query26 ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete25 : Complete nextFast compactInitial 3 query25 answers25 := by
  apply terminal_family_three_checked query25 answers25 ⟨2, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query25 ⟨2, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete24 : Complete nextFast compactInitial 3 query24 answers24 := by
  apply terminal_family_three_checked query24 answers24 ⟨3, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query24 ⟨3, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete23 : Complete nextFast compactInitial 3 query23 answers23 := by
  apply terminal_family_three_checked query23 answers23 ⟨4, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query23 ⟨4, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete22 : Complete nextFast compactInitial 3 query22 answers22 := by
  apply terminal_family_three_checked query22 answers22 ⟨5, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query22 ⟨5, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete21 : Complete nextFast compactInitial 3 query21 answers21 := by
  apply terminal_family_three_checked query21 answers21 ⟨6, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query21 ⟨6, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete20 : Complete nextFast compactInitial 3 query20 answers20 := by
  apply terminal_family_three_checked query20 answers20 ⟨7, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query20 ⟨7, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete19 : Complete nextFast compactInitial 4 query19 answers19 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query19 answers19 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query20, answers20, ?_, complete20, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach3)
        query19 query20 choose19_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query21, answers21, ?_, complete21, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach3)
        query19 query21 choose19_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query22, answers22, ?_, complete22, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach3)
        query19 query22 choose19_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query23, answers23, ?_, complete23, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query19 query23 choose19_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query24, answers24, ?_, complete24, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query19 query24 choose19_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query25, answers25, ?_, complete25, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query19 query25 choose19_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query26, answers26, ?_, complete26, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query19 query26 choose19_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨14, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨14, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete18 : Complete nextFast compactInitial 3 query18 answers18 := by
  apply terminal_family_three_checked query18 answers18 ⟨2, by decide⟩ ⟨7, by decide⟩
  · exact echo_forces_three query18 ⟨2, by decide⟩ ⟨7, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete17 : Complete nextFast compactInitial 3 query17 answers17 := by
  apply terminal_family_three_checked query17 answers17 ⟨3, by decide⟩ ⟨6, by decide⟩
  · exact echo_forces_three query17 ⟨3, by decide⟩ ⟨6, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete16 : Complete nextFast compactInitial 3 query16 answers16 := by
  apply terminal_family_three_checked query16 answers16 ⟨4, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query16 ⟨4, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete15 : Complete nextFast compactInitial 3 query15 answers15 := by
  apply terminal_family_three_checked query15 answers15 ⟨5, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query15 ⟨5, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete14 : Complete nextFast compactInitial 3 query14 answers14 := by
  apply terminal_family_three_checked query14 answers14 ⟨6, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query14 ⟨6, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete13 : Complete nextFast compactInitial 3 query13 answers13 := by
  apply terminal_family_three_checked query13 answers13 ⟨7, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query13 ⟨7, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete12 : Complete nextFast compactInitial 3 query12 answers12 := by
  apply terminal_family_three_checked query12 answers12 ⟨8, by decide⟩ ⟨1, by decide⟩
  · exact echo_forces_three query12 ⟨8, by decide⟩ ⟨1, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete11 : Complete nextFast compactInitial 3 query11 answers11 := by
  apply terminal_family_three_checked query11 answers11 ⟨0, by decide⟩ ⟨0, by decide⟩
  · exact echo_forces_three query11 ⟨0, by decide⟩ ⟨0, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete10 : Complete nextFast compactInitial 4 query10 answers10 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query10 answers10 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query11, answers11, ?_, complete11, ?_⟩
    · exact pullback_from_sources 2 (carrierValues reach3)
        query10 query11 choose10_2
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query12, answers12, ?_, complete12, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach3)
        query10 query12 choose10_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query13, answers13, ?_, complete13, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach3)
        query10 query13 choose10_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query14, answers14, ?_, complete14, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach3)
        query10 query14 choose10_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query15, answers15, ?_, complete15, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query10 query15 choose10_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query16, answers16, ?_, complete16, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query10 query16 choose10_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query17, answers17, ?_, complete17, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query10 query17 choose10_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query18, answers18, ?_, complete18, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query10 query18 choose10_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨12, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨6, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete9 : Complete nextFast compactInitial 3 query9 answers9 := by
  apply terminal_family_three_checked query9 answers9 ⟨3, by decide⟩ ⟨8, by decide⟩
  · exact echo_forces_three query9 ⟨3, by decide⟩ ⟨8, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete8 : Complete nextFast compactInitial 3 query8 answers8 := by
  apply terminal_family_three_checked query8 answers8 ⟨4, by decide⟩ ⟨7, by decide⟩
  · exact echo_forces_three query8 ⟨4, by decide⟩ ⟨7, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete7 : Complete nextFast compactInitial 3 query7 answers7 := by
  apply terminal_family_three_checked query7 answers7 ⟨5, by decide⟩ ⟨6, by decide⟩
  · exact echo_forces_three query7 ⟨5, by decide⟩ ⟨6, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete6 : Complete nextFast compactInitial 3 query6 answers6 := by
  apply terminal_family_three_checked query6 answers6 ⟨6, by decide⟩ ⟨5, by decide⟩
  · exact echo_forces_three query6 ⟨6, by decide⟩ ⟨5, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete5 : Complete nextFast compactInitial 3 query5 answers5 := by
  apply terminal_family_three_checked query5 answers5 ⟨7, by decide⟩ ⟨4, by decide⟩
  · exact echo_forces_three query5 ⟨7, by decide⟩ ⟨4, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete4 : Complete nextFast compactInitial 3 query4 answers4 := by
  apply terminal_family_three_checked query4 answers4 ⟨8, by decide⟩ ⟨3, by decide⟩
  · exact echo_forces_three query4 ⟨8, by decide⟩ ⟨3, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete3 : Complete nextFast compactInitial 3 query3 answers3 := by
  apply terminal_family_three_checked query3 answers3 ⟨0, by decide⟩ ⟨2, by decide⟩
  · exact echo_forces_three query3 ⟨0, by decide⟩ ⟨2, by decide⟩
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

private theorem complete2 : Complete nextFast compactInitial 4 query2 answers2 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query2 answers2 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query3, answers3, ?_, complete3, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach3)
        query2 query3 choose2_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query4, answers4, ?_, complete4, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach3)
        query2 query4 choose2_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query5, answers5, ?_, complete5, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach3)
        query2 query5 choose2_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query6, answers6, ?_, complete6, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query2 query6 choose2_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query7, answers7, ?_, complete7, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query2 query7 choose2_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query8, answers8, ?_, complete8, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query2 query8 choose2_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query9, answers9, ?_, complete9, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query2 query9 choose2_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨5, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

private theorem complete1 : Complete nextFast compactInitial 5 query1 answers1 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query1 answers1 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query2, answers2, ?_, complete2, ?_⟩
    · exact pullback_from_sources 1 (carrierValues reach4)
        query1 query2 choose1_1
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query10, answers10, ?_, complete10, ?_⟩
    · exact pullback_from_sources 2 (carrierValues reach4)
        query1 query10 choose1_2
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query19, answers19, ?_, complete19, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach4)
        query1 query19 choose1_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query27, answers27, ?_, complete27, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach4)
        query1 query27 choose1_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query34, answers34, ?_, complete34, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach4)
        query1 query34 choose1_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query40, answers40, ?_, complete40, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach4)
        query1 query40 choose1_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query45, answers45, ?_, complete45, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach4)
        query1 query45 choose1_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query49, answers49, ?_, complete49, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach4)
        query1 query49 choose1_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩

private theorem complete0 : Complete nextFast compactInitial 6 query0 answers0 := by
  apply split_checked nextFast compactInitial (carrierValues reach5) 5
    query0 answers0 supported5
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine Or.inr ⟨query1, answers1, ?_, complete1, ?_⟩
    · exact pullback_from_sources 0 (carrierValues reach5)
        query0 query1 choose0_0
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query52, answers52, ?_, complete52, ?_⟩
    · exact pullback_from_sources 1 (carrierValues reach5)
        query0 query52 choose0_1
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query53, answers53, ?_, complete53, ?_⟩
    · exact pullback_from_sources 2 (carrierValues reach5)
        query0 query53 choose0_2
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query54, answers54, ?_, complete54, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach5)
        query0 query54 choose0_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query55, answers55, ?_, complete55, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach5)
        query0 query55 choose0_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query56, answers56, ?_, complete56, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach5)
        query0 query56 choose0_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query57, answers57, ?_, complete57, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach5)
        query0 query57 choose0_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query58, answers58, ?_, complete58, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach5)
        query0 query58 choose0_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query59, answers59, ?_, complete59, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach5)
        query0 query59 choose0_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨1, by decide⟩, by decide +kernel⟩

theorem target_query_checked :
    test query0 (run nextFast hitTarget.pairs compactInitial) = true := by
  decide +kernel

private theorem ready_pair_bounds (w : Word) (hw : Ready w) :
    ∀ a, a ∈ w.pairs → a < 19 := by
  intro a ha
  have hf := congrArg Word.pairs (ready_fold hw)
  rw [← hf] at ha
  change a ∈ List.ofFn (fun i : Fin (width w / 2) => columns w i.val) at ha
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
  have hib : i.val < width w :=
    Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self (width w) 2)
  have hb := hw.2.2.1 ⟨i.val, hib⟩
  change columns w i.val ≤ 18 at hb
  rw [hi] at hb
  omega

private theorem ready_eligible (w : Word) (hw : Ready w) (n : Nat)
    (hlen : w.pairs.length = n) : Eligible n w.pairs := by
  refine ⟨hlen, ready_pair_bounds w hw, ?_⟩
  cases he : w.pairs with
  | nil => exact True.intro
  | cons a xs =>
    have hh := hw.2.1
    change 0 < (w.pairs ++ w.center.toList ++ w.pairs.reverse).getD 0 0 at hh
    rw [he] at hh
    exact hh

theorem query_of_full_signature (w : Word)
    (hw : ∀ a, a ∈ w.pairs → a < 19)
    (he : fullRawSignature w = fullRawSignature hitTarget) :
    test query0 (run nextFast w.pairs compactInitial) = true := by
  have ht : ∀ a, a ∈ hitTarget.pairs → a < 19 := by decide +kernel
  have hs := fast_membership_of_full w hitTarget hw ht he
  have hq := (test_exact query0 _).mp target_query_checked
  apply (test_exact query0 _).mpr
  constructor
  · intro s h
    exact hq.1 s ((hs s).mp h)
  · intro i
    obtain ⟨s, hmem, hhit⟩ := hq.2 i
    exact ⟨s, (hs s).mpr hmem, hhit⟩

/-- Complete weak-fibre exhaustion for arbitrary original-ready words.
All inverse clauses, carriers, terminal prefixes and observer projections
above concern the same candidate word. -/
theorem full_signature_implies_four (w : Word) (hw : Ready w)
    (he : fullRawSignature w = fullRawSignature hitTarget) :
    w ∈ weakWords := by
  have hlen : w.pairs.length = 6 := by
    have hh := congrArg (fun s : Nat × Fin 8 × FullPrefix => s.1) he
    change w.pairs.length = 6 at hh
    exact hh
  have hcenter : w.center = some 0 := by
    have hh := congrArg (fun s : Nat × Fin 8 × FullPrefix => s.2.2.2) he
    change w.center = some 0 at hh
    exact hh
  have hm : w.pairs ∈ weakWords.map Word.pairs :=
    complete0 w.pairs (ready_eligible w hw 6 hlen)
      (query_of_full_signature w (ready_pair_bounds w hw) he)
  obtain ⟨v, hv, hp⟩ := List.mem_map.mp hm
  have hvc : v.center = some 0 := by
    have h : ∀ v, v ∈ weakWords → v.center = some 0 := by decide
    exact h v hv
  have hc : v.center = w.center := hvc.trans hcenter.symm
  have hvw : v = w := by
    cases v
    cases w
    cases hp
    cases hc
    rfl
  exact hvw ▸ hv

#print axioms target_query_checked
#print axioms query_of_full_signature
#print axioms full_signature_implies_four

end P196.OriginalCountObserver.FirstHit89FibreCertificate
