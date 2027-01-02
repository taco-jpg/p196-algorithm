import P196.OriginalMotifScalarSingleStockCaps

open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection

set_option autoImplicit false
set_option Elab.async false

example : ∀ (f b : Frame) (e : MotifEdge (scalarCore f) b)
    (A : List Nat) (r q k : Nat)
    (hcase : (r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12))
    (hleft : f.left = (A ++ [r]) ++ [q]) (hm : f.motif = [q])
    (hoverflow : e.overflow = 1),
    let w := (scalarCore f).word k
    let n := V w
    let W := decimalLength n
    let S := A.length + 3
    W = width w + 1 ∧ S ≤ W ∧
      ((q = 6 ∧ (n % 10^S) / 10^(S-2) = 67 ∧
          (n / 10^(W-S)) % 100 = 56) ∨
       (q = 12 ∧ (n % 10^S) / 10^(S-2) = 32 ∧
          (n / 10^(W-S)) % 100 = 43)) :=
  P196.OriginalMotifScalarSingleStockCaps.scalar_core_single_stock_growth_caps

example : ∀ (f b : Frame) (e : MotifEdge (scalarCore f) b)
    (A : List Nat) (r q k : Nat)
    (hcase : (r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12))
    (hleft : f.left = (A ++ [r]) ++ [q]) (hm : f.motif = [q])
    (hoverflow : e.overflow = 1),
    let n := V ((scalarCore f).word k)
    let S := A.length + 3
    let H := 10^S
    let B := 10^(S-2)
    let x := n % H
    (q = 6 ∧ 6 * H < 9 * x ∧
        3 * B ≤ 9 * x - 6 * H ∧ 9 * x - 6 * H < 12 * B) ∨
      (q = 12 ∧ 9 * x < 3 * H ∧
        3 * B < 3 * H - 9 * x ∧ 3 * H - 9 * x ≤ 12 * B) :=
  P196.OriginalMotifScalarSingleStockCaps.scalar_core_single_stock_growth_cap_sign_bounds

#print axioms P196.OriginalMotifScalarSingleStockCaps.scalar_core_single_stock_growth_caps
#print axioms P196.OriginalMotifScalarSingleStockCaps.scalar_core_single_stock_growth_cap_sign_bounds
