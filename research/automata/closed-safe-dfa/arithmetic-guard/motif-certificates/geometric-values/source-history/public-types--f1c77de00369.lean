import P196.OriginalMotifGeometricValue

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifGeometricValue

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (xs : List Nat),
    Int :=
  P196.OriginalMotifGeometricValue.coefficientValue

example : ∀ (f : Frame),
    Int :=
  P196.OriginalMotifGeometricValue.centralDefect

example : ∀ (f : Frame) (k : Nat),
    let A : Int := 10 ^ f.left.length
    let T : Int := 10 ^ f.motif.length
    let X : Int := T ^ (k + 1)
    let W : Int := 10 ^ width (⟨f.right, f.center⟩ : Word)
    (T - 1) * (V (f.word k) : Int) =
      (T - 1) * coefficientValue f.left - A * coefficientValue f.motif +
        A * centralDefect f * X +
        A * W * (coefficientValue f.motif.reverse +
          (T - 1) * coefficientValue f.left.reverse) * (X * X) :=
  P196.OriginalMotifGeometricValue.frame_value_quadratic

example : ∀ (q : Nat → Nat) (L : Nat),
    value (reflected (output q) L) L +
      99 * value (reflected (carry q) L) L + 10 * carry q L =
        value (reflected q L) L :=
  P196.OriginalMotifGeometricValue.reflected_output_carry

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q),
    value (nextColumns q L) (nextWidth q L) +
      99 * ((if carry q L = 0 then 1 else 10) *
        value (reflected (carry q) L) L + carry q L) =
      (if carry q L = 0 then 2 else 11) * value q L :=
  P196.OriginalMotifGeometricValue.original_value_carry_correction

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (k : Nat),
    let q := columns (a.word k)
    let L := width (a.word k)
    V (b.word (k + e.added)) +
      99 * ((if carry q L = 0 then 1 else 10) *
        value (reflected (carry q) L) L + carry q L) =
      (if carry q L = 0 then 2 else 11) * V (a.word k) :=
  P196.OriginalMotifGeometricValue.motif_edge_value_carry_correction

example : ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[2,10], [6,12], [5], some 0⟩ : Frame) ∧
      b = (⟨[5,0], [14,4], [11], some 0⟩ : Frame) ∧
      e.overflow = 0 ∧
      e.port = (⟨0,1,0,-1,true⟩ : State) ∧
      e.finish = (⟨0,0,0,-1,true⟩ : State) ∧
      e.added = 0 ∧
      centralDefect a = -21879 ∧ centralDefect b = -33957 ∧
      centralDefect b - 2 * centralDefect a = (99 : Int) * 99 ∧
      ∀ k : Nat, Ready (a.word k) ∧ stepWord (a.word k) = b.word k :=
  P196.OriginalMotifGeometricValue.full_cap_edge_not_bare_doubling

#print axioms P196.OriginalMotifGeometricValue.frame_value_quadratic
#print axioms P196.OriginalMotifGeometricValue.reflected_output_carry
#print axioms P196.OriginalMotifGeometricValue.original_value_carry_correction
#print axioms P196.OriginalMotifGeometricValue.motif_edge_value_carry_correction
#print axioms P196.OriginalMotifGeometricValue.full_cap_edge_not_bare_doubling
