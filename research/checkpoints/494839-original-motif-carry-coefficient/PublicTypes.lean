import P196.OriginalMotifCarryCoefficient

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

example : ∀ (T : Int) (v : Nat → Int),
    Int :=
  P196.OriginalMotifCarryCoefficient.quadraticProbe

example : ∀ (f : Frame) (k : Nat),
    Int :=
  P196.OriginalMotifCarryCoefficient.reflectedCarryValue

example : ∀ {a b : Frame} (e : MotifEdge a b) (k : Nat),
    carry (columns (a.word k)) (width (a.word k)) = e.overflow :=
  P196.OriginalMotifCarryCoefficient.motif_edge_carry

example : ∀ (f : Frame) (g : Nat),
    let T : Int := 10 ^ f.motif.length
    (T - 1) * quadraticProbe T (fun j => (V (f.word (g + j)) : Int)) =
      (10 : Int) ^ f.left.length * centralDefect f *
        T ^ (g + 1) * T * ((T - 1) * (T - 1)) :=
  P196.OriginalMotifCarryCoefficient.frame_middle_probe

example : ∀ {a b : Frame} (e : MotifEdge a b),
    let T : Int := 10 ^ a.motif.length
    let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
    let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
    quadraticProbe T (fun j => (V (b.word (e.added + j)) : Int)) +
      99 * D * quadraticProbe T (reflectedCarryValue a) =
        F * quadraticProbe T (fun j => (V (a.word j) : Int)) :=
  P196.OriginalMotifCarryCoefficient.edge_probe_correction

example : ∀ {a b : Frame} (e : MotifEdge a b),
    let T : Int := 10 ^ a.motif.length
    let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
    let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
    (10 : Int) ^ b.left.length * centralDefect b *
        T ^ (e.added + 1) * T * ((T - 1) * (T - 1)) +
      99 * D * (T - 1) * quadraticProbe T (reflectedCarryValue a) =
        F * ((10 : Int) ^ a.left.length * centralDefect a *
          T * T * ((T - 1) * (T - 1))) :=
  P196.OriginalMotifCarryCoefficient.motif_edge_middle_transport

example : ∃ (a0 b0 a1 b1 : Frame) (e0 : MotifEdge a0 b0) (e1 : MotifEdge a1 b1),
      (a0 = (⟨[2,10], [6,12], [5,5], some 0⟩ : Frame) ∧
       b0 = (⟨[5,0], [14,4], [11,10], some 0⟩ : Frame) ∧
       a1 = (⟨[2,10], [6,12], [9,5], some 0⟩ : Frame) ∧
       b1 = (⟨[5,0], [14,4], [9,11], some 0⟩ : Frame) ∧
       e0.overflow = 0 ∧ e1.overflow = 0 ∧
       e0.port = (⟨0,1,0,-1,true⟩ : State) ∧ e1.port = e0.port ∧
       e0.finish = (⟨0,0,0,-1,true⟩ : State) ∧ e1.finish = e0.finish ∧
       e0.added = 0 ∧ e1.added = 0 ∧
       e0.leftAdded = 0 ∧ e1.leftAdded = 0 ∧
       e0.rightAdded = 0 ∧ e1.rightAdded = 0 ∧
       e0.bridge = [] ∧ e1.bridge = [] ∧
       a0.right.length = a1.right.length ∧
       b0.right.length = b1.right.length ∧
       centralDefect b0 - 2 * centralDefect a0 = 989901 ∧
       centralDefect b1 - 2 * centralDefect a1 = -8811099) ∧
      ∀ k : Nat,
        (Ready (a0.word k) ∧ stepWord (a0.word k) = b0.word k) ∧
        (Ready (a1.word k) ∧ stepWord (a1.word k) = b1.word k) :=
  P196.OriginalMotifCarryCoefficient.same_interface_opposite_middle_corrections

#print axioms P196.OriginalMotifCarryCoefficient.motif_edge_carry
#print axioms P196.OriginalMotifCarryCoefficient.frame_middle_probe
#print axioms P196.OriginalMotifCarryCoefficient.edge_probe_correction
#print axioms P196.OriginalMotifCarryCoefficient.motif_edge_middle_transport
#print axioms P196.OriginalMotifCarryCoefficient.same_interface_opposite_middle_corrections
