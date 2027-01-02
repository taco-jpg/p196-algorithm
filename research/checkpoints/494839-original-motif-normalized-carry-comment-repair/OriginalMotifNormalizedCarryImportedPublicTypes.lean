import P196.OriginalMotifNormalizedCarry

namespace OriginalMotifNormalizedCarryImportedPublicTypes
open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifCycleCarry
open P196.OriginalMotifRightPadding
open P196.OriginalMotifNormalizedCarry
set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame}
    (e : MotifEdge a b)
    (hLeft : b.left.length = a.left.length),
    let T : Int := 10 ^ a.motif.length
    let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
    let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
    let K : Int := (10 : Int) ^ a.left.length *
      T * T * ((T - 1) * (T - 1))
    (10 : Int) ^ b.right.length *
        (99 * D * (T - 1) *
          quadraticProbe T (reflectedCarryValue a)) =
      K * (F * ((10 : Int) ^ b.right.length * centralDefect a) -
        (10 : Int) ^
            (terminalExtra e.finish a.center).toList.length *
          ((10 : Int) ^ a.right.length * centralDefect b)) :=
  @P196.OriginalMotifNormalizedCarry.rigid_edge_normalized_carry

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []),
    let T : Int := 10 ^ (f 0).motif.length
    weightedCarryTrace T (fun j => rightPad (f j)) h g p =
      T * weightedCarryTrace T f h g p :=
  @P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_trace

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []),
    let T : Int := 10 ^ (f 0).motif.length
    (10 : Int) ^ (f 0).right.length *
        weightedCarryTrace T (fun j => rightPad (f j)) h g p =
      (10 : Int) ^ (rightPad (f 0)).right.length *
        weightedCarryTrace T f h g p :=
  @P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_normalized_trace

#print axioms P196.OriginalMotifNormalizedCarry.rigid_edge_normalized_carry
#print axioms P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_trace
#print axioms P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_normalized_trace

end OriginalMotifNormalizedCarryImportedPublicTypes
