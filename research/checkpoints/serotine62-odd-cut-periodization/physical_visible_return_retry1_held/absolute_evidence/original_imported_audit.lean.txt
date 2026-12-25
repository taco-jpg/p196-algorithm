import P196.UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute

/-! Full imported type and axiom audit for the sole absolute-start endpoint.
Uncompiled: this audit must use the exact future emitted object.
-/
namespace UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsoluteImportedAudit

open N76UniformCapGluing
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement

set_option autoImplicit false
set_option Elab.async false

example
    (rotation start N : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (a : Nat → Row)
    (hedges : ∀ t, t<N →
      ThreeTailStep (decide ((start+t)%2=0)) false (sixValue rotation (start+t))
        (a t).v (a t).w (a t).z (a t).x (a t).inlet
        (a (t+1)).w (a (t+1)).z (a (t+1)).x)
    (hw : (a N).w = (a 0).w)
    (hz : (a N).z = (a 0).z)
    (hx : (a N).x = (a 0).x) :
    ∀ t, t<N → ∃ j : Fin coreCount,
      coreId j = encode (normalizedPhase rotation (start+t))
        (normalizeVertex rotation (project (a t))) :=
  UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute.three_visible_return_in_saved_core
    rotation start N hN hperiod a hedges hw hz hx

#print axioms UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute.three_visible_return_in_saved_core

end UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsoluteImportedAudit
