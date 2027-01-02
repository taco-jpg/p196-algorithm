import P196.OriginalMotifReturnedScalarCapPhase
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
set_option autoImplicit false
example
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∃ (n : Nat) (h : Nat → Frame)
      (u : ∀ j, j < p → MotifEdge (h j) (h (j+1)))
      (c : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (c j) (c (j+1))),
      h p = h 0 ∧ c p = c 0 ∧
      (∀ j, c j = scalarCore (h j)) ∧
      (∀ j, j ≤ p → ∀ k, (h j).word (k+n) = (f j).word k) ∧
      (∀ j, j ≤ p →
        (FiniteBad ((h j).word 0) ↔ FiniteBad ((f j).word 0))) ∧
      ∃ j, ∃ hj : j < p, ∃ A : List Nat, ∃ r q : Nat,
        ((r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12)) ∧
        (h j).left = (A ++ [r]) ++ [q] ∧
        (h j).motif = [q] ∧
        (v j hj).overflow = 1 ∧
        ∀ k x W S H B : Nat,
          x = V ((c j).word k) →
          W = decimalLength x →
          S = A.length + 3 →
          H = 10^S →
          B = 10^(S-2) →
          W = width ((c j).word k) + 1 ∧ S ≤ W ∧
          ((q = 6 ∧ (x % H) / B = 67 ∧
              (x / 10^(W-S)) % 100 = 56 ∧
              6 * H < 9 * (x % H) ∧
              3 * B ≤ 9 * (x % H) - 6 * H ∧
              9 * (x % H) - 6 * H < 12 * B) ∨
           (q = 12 ∧ (x % H) / B = 32 ∧
              (x / 10^(W-S)) % 100 = 43 ∧
              9 * (x % H) < 3 * H ∧
              3 * B < 3 * H - 9 * (x % H) ∧
              3 * H - 9 * (x % H) ≤ 12 * B)) :=
  P196.OriginalMotifReturnedScalarCapPhase.returned_scalar_projected_cap_phase
    p hp f e hreturn hinitial
#print axioms P196.OriginalMotifReturnedScalarCapPhase.returned_scalar_projected_cap_phase
