import P196.OriginalCountObserver.QuietGapGuardedParentTransfer

/-! Conditional attachment for the complete fixed guarded-parent certificate.
The finite uniqueness premise must be discharged before claiming a singleton. -/
namespace P196.OriginalCountObserver.QuietGapGuardedParentTransfer.Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.SingletonPropagationDepthBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


open P196.OriginalCountObserver.QuietGapGuardedParentTransfer

example (p : Word) : Prop :=
  @P196.OriginalCountObserver.QuietGapGuardedParentTransfer.GuardedParentSingleton p

example (v w : Word)
    (he : fullRawSignature v = fullRawSignature w) :
    v.pairs.length = w.pairs.length ∧
      observation imageObserver v = observation imageObserver w :=
  @P196.OriginalCountObserver.QuietGapGuardedParentTransfer.full_raw_current_guard v w he

example (p : Word)
    (hpcount : p.pairs.length = 13)
    (htcount : (stepWord p).pairs.length = 13)
    (htcenter : (stepWord p).center = some 0)
    (htimage : imageObserver.run imageObserver.start (stepWord p).pairs =
      (26 : Fin 481))
    (hfinite : ∀ q : Word, Ready q →
      q.pairs.length = 13 →
      observation inner q = observation inner p →
      (stepWord q).pairs.length = 13 →
      (stepWord q).center = some 0 →
      imageObserver.run imageObserver.start (stepWord q).pairs =
        (26 : Fin 481) →
      q = p) :
    GuardedParentSingleton p :=
  @P196.OriginalCountObserver.QuietGapGuardedParentTransfer.guarded_parent_of_fixed_guard p hpcount htcount htcenter htimage hfinite

example (p : Word)
    (hp : Ready p) (hunique : GuardedParentSingleton p)
    (v : Word) (he : fullRawSignature v = fullRawSignature (stepWord p)) :
    v = stepWord p :=
  @P196.OriginalCountObserver.QuietGapGuardedParentTransfer.full_raw_singleton_of_guarded_parent p hp hunique v he

#print axioms P196.OriginalCountObserver.QuietGapGuardedParentTransfer.full_raw_current_guard
#print axioms P196.OriginalCountObserver.QuietGapGuardedParentTransfer.guarded_parent_of_fixed_guard
#print axioms P196.OriginalCountObserver.QuietGapGuardedParentTransfer.full_raw_singleton_of_guarded_parent
end P196.OriginalCountObserver.QuietGapGuardedParentTransfer.Audit
