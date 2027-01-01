import P196.OriginalCountObserver.StageThirtyThreeFibreExhaustion
import P196.OriginalCountObserver.TenthModElevenFibreThree

/-!
The complete stage33 inverse fibre and the true ten-step ancestry domain
are attached to one unchanged Word. The literal-orbit theorem quantifies
over every clock and assumes only equality of the complete raw signature.
It does not assert that the orbit remains in this signature cell.
-/
namespace P196.OriginalCountObserver.StageThirtyThreeCausalCell

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.TenthModElevenFibreThree

set_option autoImplicit false
set_option Elab.async false

private theorem shared_target :
    StageThirtyThreeWords.targetWord = nextActual := by
  rfl

private theorem shared_fibre :
    StageThirtyThreeWords.nextFibre3 = nextFibre3 := by
  rfl

/-- No finite-list membership hypothesis remains: the complete inverse
certificate derives it from the same word's actual full signature. -/
theorem domain_signature_singleton (w : Word) (hw : Ready w)
    (hd : TenthHistoryDomain w) :
    fullRawSignature w = fullRawSignature nextActual ↔ w = nextActual := by
  constructor
  · intro hs
    have hs' : fullRawSignature w =
        fullRawSignature StageThirtyThreeWords.targetWord := by
      rw [shared_target]
      exact hs
    have hm : w ∈ nextFibre3 := by
      rw [← shared_fibre]
      exact StageThirtyThreeFibreExhaustion.stage33_full_fibre_exhaustive w hw hs'
    exact (domain_three_iff w hm).mp hd
  · intro he
    cases he
    rfl

/-- True ten-step ancestry supplies the original Ready condition. -/
theorem history_signature_singleton (w : Word)
    (hh : ModElevenHistory 10 w) :
    fullRawSignature w = fullRawSignature nextActual ↔ w = nextActual :=
  domain_signature_singleton w (history_ready 10 w hh).1 (Or.inr hh)

private theorem literal_ready (k : Nat) :
    Ready (foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2) := by
  have ha : Admissible 3 seed196Columns :=
    NormalizationBridge.admissible_congr 3
      (columnSum DecimalWidthGrowth.digits196 3) seed196Columns
      (NormalizationBridge.canonical_admissible 196
        DecimalWidthGrowth.digits196 3 seed196_canonical)
      (fun _ _ => rfl)
  exact P196.OriginalArithmeticGuard.ready_foldPrefix
    (CarryHistory.iterPairs_admissible seed196Columns 3 k ha)

/-- Every literal original196 clock is covered, including the startup
segment. The signature equality is the only conditional cell premise. -/
theorem literal196_signature_singleton (k : Nat) :
    fullRawSignature
        (foldPrefix (iterPairs seed196Columns 3 k).1
          (iterPairs seed196Columns 3 k).2) =
      fullRawSignature nextActual ↔
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = nextActual :=
  domain_signature_singleton _ (literal_ready k)
    (tenth_domain_literal_all_times k)

/-- The arbitrary canonical representation uses the same supplied
columns, width and clock throughout the original history theorem. -/
theorem canonical_signature_singleton
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 15 ≤ k) :
    fullRawSignature
        (foldPrefix (iterPairs q L k).1 (iterPairs q L k).2) =
      fullRawSignature nextActual ↔
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 = nextActual :=
  history_signature_singleton _
    (canonical_history_after d q L 10 k hCan hRep hk)

#print axioms domain_signature_singleton
#print axioms history_signature_singleton
#print axioms literal196_signature_singleton
#print axioms canonical_signature_singleton

end P196.OriginalCountObserver.StageThirtyThreeCausalCell
