import P196.OriginalMotifScalarCoreBoundary
open DecimalDigits DecimalQuantitativeMass
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
set_option autoImplicit false
set_option Elab.async false

example :
  ∀ {a b c : Frame} (e : MotifEdge a b) (v : MotifEdge b c) (k : Nat),
    Lychrel196.step (V (a.word k)) = V (b.word (k+e.added)) ∧
    decimalLength (V (b.word (k+e.added))) =
      decimalLength (V (a.word k)) + v.overflow :=
  P196.OriginalMotifScalarCoreBoundary.consecutive_motif_numeric_step

#print axioms P196.OriginalMotifScalarCoreBoundary.consecutive_motif_numeric_step

open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarBoundaryLift

example :
  ∀ {a b c : Frame}
    (e : MotifEdge (scalarCore a) (scalarCore b))
    (v : MotifEdge (scalarCore b) c)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hlen : b.left.length = a.left.length),
    ∃ S x y d x' y' d' : Nat,
      S = a.left.length+1 ∧
      d = q-9*(q/10) ∧ d' = (18-q)-9*((18-q)/10) ∧
      LegalScalarBoundary S x y d x' y' d' v.overflow ∧
      ∀ k : Nat,
        decimalLength (V ((scalarCore a).word k)) =
          2*S+(2*k+(scalarCore a).center.toList.length+e.overflow) ∧
        V ((scalarCore a).word k) =
          scalarPacked S (2*k+(scalarCore a).center.toList.length+e.overflow)
            x y d ∧
        decimalLength (V ((scalarCore b).word k)) =
          2*S+(2*k+(scalarCore b).center.toList.length+v.overflow) ∧
        V ((scalarCore b).word k) =
          scalarPacked S (2*k+(scalarCore b).center.toList.length+v.overflow)
            x' y' d' :=
  P196.OriginalMotifScalarCoreBoundary.scalar_core_edge_legal

#print axioms P196.OriginalMotifScalarCoreBoundary.scalar_core_edge_legal
