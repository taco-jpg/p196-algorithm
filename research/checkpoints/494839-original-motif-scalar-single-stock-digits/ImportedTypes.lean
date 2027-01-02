import P196.OriginalMotifScalarSingleStockDigits
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
set_option autoImplicit false
set_option Elab.async false

example
    (f : Frame) (A : List Nat) (r q k : Nat)
    (hcase : (r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12))
    (hleft : f.left = (A ++ [r]) ++ [q]) (hm : f.motif = [q])
    (hReady : Ready ((scalarCore f).word k)) :
    (V ((scalarCore f).word k) / 10^(A.length+1))%10 =
      (if q = 6 then 7 else 2) ∧
    (V ((scalarCore f).word k) / 10^(A.length+2))%10 =
      (if q = 6 then 6 else 3) ∧
    (V ((scalarCore f).word k) /
      10^(width ((scalarCore f).word k)-A.length-2))%10 =
      (if q = 6 then 6 else 3) ∧
    (V ((scalarCore f).word k) /
      10^(width ((scalarCore f).word k)-A.length-1))%10 =
      (if q = 6 then 5 else 4) :=
  P196.OriginalMotifScalarSingleStockDigits.scalar_core_single_stock_boundary_digits
    f A r q k hcase hleft hm hReady

#print axioms P196.OriginalMotifScalarSingleStockDigits.scalar_core_single_stock_boundary_digits
