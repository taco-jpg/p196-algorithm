import P196.Direct196Nongrowth.CorrectedCropOutputTransport

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.CorrectedCropOutputTransport
set_option autoImplicit false
set_option Elab.async false

example
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : BoundaryCorrected u v r K)
    (hPorts : carry u r = 1 ∧ backCarry u L r = 0 ∧ u r ≤ 8) :
    OutputTransport u v L r K := by
  exact P196.Direct196Nongrowth.CorrectedCropOutputTransport.corrected_crop_output_transport u v L r K hu hWidth hK hShape hPorts

#print axioms P196.Direct196Nongrowth.CorrectedCropOutputTransport.corrected_crop_output_transport
