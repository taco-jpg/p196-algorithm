import P196.OriginalMotifScalarCoreMiddlePacket
open DecimalDigits
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarCoreMiddlePacket
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (m S K W n : Nat),
    Int :=
  @P196.OriginalMotifScalarCoreMiddlePacket.middlePacket

example : ∀ (f : Frame) (q k i : Nat) (hq : q = 6 ∨ q = 12)
    (hm : f.motif = [q]) (hReady : Ready ((scalarCore f).word k))
    (hlo : f.left.length + 1 ≤ i)
    (hhi : i < width ((scalarCore f).word k) - f.left.length),
    (V ((scalarCore f).word k) / 10^i) % 10 =
      (if q = 6 then 6 else 3) :=
  @P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_decimal_digit

example : ∀ (f : Frame) (q k n m S K W : Nat) (d : Nat → Nat)
    (hq : q = 6 ∨ q = 12) (hm : f.motif = [q])
    (hReady : Ready ((scalarCore f).word k))
    (hvalue : V ((scalarCore f).word k) = n)
    (hcanonical : Canonical n d W)
    (hlo : f.left.length + 1 ≤ S)
    (hcut : S+m ≤ W-S)
    (hhi : W-S ≤ width ((scalarCore f).word k) - f.left.length),
    middlePacket m S K W n = 0 ∧
      middlePacket m S K W (Lychrel196.reverse10 n) = 0 :=
  @P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_middle_packets_zero

#print axioms P196.OriginalMotifScalarCoreMiddlePacket.middlePacket
#print axioms P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_decimal_digit
#print axioms P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_middle_packets_zero
