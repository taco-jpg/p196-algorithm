import P196.OriginalCountObserver.FirstHit89SupportSmall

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

theorem supported3 : Supported nextFast compactInitial 3 (carrierValues reach3) := by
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

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.supported3

end P196.OriginalCountObserver.FirstHit89FibreCertificate
