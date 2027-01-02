import P196.OriginalCountObserver.SingletonPropagationDepthBoundary

/-! Conditional attachment for the complete fixed guarded-parent certificate.
The finite uniqueness premise must be discharged before claiming a singleton. -/
namespace P196.OriginalCountObserver.QuietGapGuardedParentTransfer
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.SingletonPropagationDepthBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def GuardedParentSingleton (p : Word) : Prop :=
  ∀ q : Word, Ready q →
    q.pairs.length = p.pairs.length →
    observation inner q = observation inner p →
    (stepWord q).pairs.length = (stepWord p).pairs.length →
    observation imageObserver (stepWord q) =
      observation imageObserver (stepWord p) →
    q = p

theorem full_raw_current_guard (v w : Word)
    (he : fullRawSignature v = fullRawSignature w) :
    v.pairs.length = w.pairs.length ∧
      observation imageObserver v = observation imageObserver w := by
  have ho := counted_strong_observer_projection v w he
  have hb := observer_preserves_base fullBase imageObserver v w ho
  refine ⟨congrArg Prod.fst he, Prod.ext ?_ ?_⟩
  · exact full_base_refines_image v.pairs w.pairs (congrArg Prod.fst hb)
  · change v.center = w.center
    have hc := congrArg Prod.snd hb
    exact hc

theorem guarded_parent_of_fixed_guard (p : Word)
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
    GuardedParentSingleton p := by
  intro q hq hc hi htc hto
  exact hfinite q hq (hc.trans hpcount) hi (htc.trans htcount)
    ((congrArg Prod.snd hto).trans htcenter)
    ((congrArg Prod.fst hto).trans htimage)

theorem full_raw_singleton_of_guarded_parent (p : Word)
    (hp : Ready p) (hunique : GuardedParentSingleton p)
    (v : Word) (he : fullRawSignature v = fullRawSignature (stepWord p)) :
    v = stepWord p := by
  obtain ⟨q, hq, hv, hc, hi⟩ := full_raw_parent_observation p v hp he
  have hg := full_raw_current_guard v (stepWord p) he
  rw [hv] at hg
  have hqp : q = p := hunique q hq hc hi hg.1 hg.2
  simpa only [hqp] using hv

#print axioms P196.OriginalCountObserver.QuietGapGuardedParentTransfer.full_raw_current_guard
#print axioms P196.OriginalCountObserver.QuietGapGuardedParentTransfer.guarded_parent_of_fixed_guard
#print axioms P196.OriginalCountObserver.QuietGapGuardedParentTransfer.full_raw_singleton_of_guarded_parent
end P196.OriginalCountObserver.QuietGapGuardedParentTransfer
