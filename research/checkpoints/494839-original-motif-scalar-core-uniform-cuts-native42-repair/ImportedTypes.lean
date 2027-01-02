import P196.OriginalMotifScalarCoreUniformCuts
open DecimalDigits
open DecimalQuantitativeMass (decimalLength)
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarCoreMiddlePacket
open P196.OriginalMotifScalarCoreUniformCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (f : Frame) (q k m K : Nat)
    (hq : q = 6 ∨ q = 12) (hm : f.motif = [q])
    (hReady : Ready ((scalarCore f).word k)) (hk : m ≤ k),
    middlePacket m (f.left.length+1) K
      (decimalLength (V ((scalarCore f).word k)))
      (V ((scalarCore f).word k)) = 0 ∧
    middlePacket m (f.left.length+1) K
      (decimalLength (V ((scalarCore f).word k)))
      (Lychrel196.reverse10 (V ((scalarCore f).word k))) = 0 :=
  @P196.OriginalMotifScalarCoreUniformCuts.scalar_core_middle_packets_zero_uniform

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    ∀ j, j < p → ∀ k m K, m ≤ k →
      middlePacket m ((f 0).left.length+1) K
        (decimalLength (V ((scalarCore (f j)).word k)))
        (V ((scalarCore (f j)).word k)) = 0 ∧
      middlePacket m ((f 0).left.length+1) K
        (decimalLength (V ((scalarCore (f j)).word k)))
        (Lychrel196.reverse10 (V ((scalarCore (f j)).word k))) = 0 :=
  @P196.OriginalMotifScalarCoreUniformCuts.returned_scalar_core_middle_packets_zero

#print axioms P196.OriginalMotifScalarCoreUniformCuts.scalar_core_middle_packets_zero_uniform
#print axioms P196.OriginalMotifScalarCoreUniformCuts.returned_scalar_core_middle_packets_zero
