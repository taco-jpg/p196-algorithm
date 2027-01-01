import P196.OriginalMotifCentralCarryProbe
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
example {a b : Frame} (e : MotifEdge a b)
    (h : a.motif ++ fullCoefficients (⟨a.right, a.center⟩ : Word) =
      fullCoefficients (⟨a.right, a.center⟩ : Word) ++ a.motif.reverse) :
    let T : Nat := 10 ^ a.motif.length
    let C : Nat → Nat := fun k =>
      value (reflected (carry (columns (a.word k))) (width (a.word k)))
        (width (a.word k))
    C 2 + (T * T) * C 0 = (T * T + 1) * C 1 :=
  P196.OriginalMotifCentralCarryProbe.central_commutation_carry_probe e h
#print axioms P196.OriginalMotifCentralCarryProbe.central_commutation_carry_probe
