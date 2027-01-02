import P196.OriginalCountObserver.FirstHit89InverseCertificate

namespace P196.OriginalCountObserver.FirstHit89FibreCertificate.FirstHit89InverseCertificateAudit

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


theorem checked_target_query_checked :
    test query0 (run nextFast hitTarget.pairs compactInitial) = true :=
  @P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked

theorem checked_query_of_full_signature (w : Word)
    (hw : ∀ a, a ∈ w.pairs → a < 19)
    (he : fullRawSignature w = fullRawSignature hitTarget) :
    test query0 (run nextFast w.pairs compactInitial) = true :=
  @P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature w hw he

theorem checked_full_signature_implies_four (w : Word) (hw : Ready w)
    (he : fullRawSignature w = fullRawSignature hitTarget) :
    w ∈ weakWords :=
  @P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four w hw he

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.FirstHit89InverseCertificateAudit.checked_target_query_checked
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.FirstHit89InverseCertificateAudit.checked_query_of_full_signature
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.FirstHit89InverseCertificateAudit.checked_full_signature_implies_four

end P196.OriginalCountObserver.FirstHit89FibreCertificate.FirstHit89InverseCertificateAudit
