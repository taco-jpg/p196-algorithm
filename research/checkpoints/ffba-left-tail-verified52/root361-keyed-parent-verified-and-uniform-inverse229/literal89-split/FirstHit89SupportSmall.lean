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

theorem letter_cases (a : Fin 19) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by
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

theorem supported2 : Supported nextFast compactInitial 2 (carrierValues reach2) := by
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

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.letter_cases
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.supported2

end P196.OriginalCountObserver.FirstHit89FibreCertificate
