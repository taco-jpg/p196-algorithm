import P196.ResidualCylinder10.Data
import P196.ResidualCylinder10.TailAlgebra

/-! Algebraic coalescence of the two phase-zero terminal alternatives.
No enumeration of later trajectories or native evaluation is needed. -/
namespace P196ResidualCylinder10
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def root13 (a b : Nat) : List Nat :=
  [0,0,a,b,10,10,0,1,1,4,1,1,13]

private def beforeTail (a b : Nat) : List Nat :=
  [2,2,0,0,a,b,10,10,0,1,1,4,1]

private theorem beforeTail_bounded (a : Fin 19) (b : Fin 3) :
    bounded (beforeTail a.val (16+b.val)) := by
  intro x hx
  have ha := a.isLt
  have hb := b.isLt
  simp only [beforeTail,List.mem_cons,List.mem_nil_iff,or_false] at hx
  omega

private theorem extract_with_frame (width t : Nat) (Q : List Nat)
    (f : CapFrame) (hf : capFrame t=f) :
    extractNext width t Q =
      ((frameWindow f ([sixValue 0 t,sixValue 0 t]++Q)).drop
        (f.targetLeft.length+2)).take width := by
  subst f
  rfl

private theorem check_with_frame (t : Nat) (Q Z : List Nat)
    (f : CapFrame) (hf : capFrame t=f) :
    capStepB t Q Z = acceptB f ([sixValue 0 t,sixValue 0 t]++Q)
      ([sixValue 0 ((t+1)%228),sixValue 0 ((t+1)%228)]++Z) := by
  subst f
  rfl

/-- The complete raw windows coincide for the two explicit terminal choices. -/
theorem terminal_alternatives_raw (a : Fin 19) (b : Fin 3) :
    frameWindow phaseZeroRightFrame ([2,2]++root13 a.val (16+b.val)) =
      frameWindow phaseZeroRightFrame ([2,2]++root a.val (16+b.val)) := by
  have h := (phase_zero_tail_raw (beforeTail a.val (16+b.val))
    (beforeTail_bounded a b)).symm
  simpa only [beforeTail,root,root13,List.cons_append,List.nil_append] using h

/-- The uniquely extracted successors are equal. -/
theorem terminal_alternatives_successor (a : Fin 19) (b : Fin 3) :
    extractNext 13 0 (root13 a.val (16+b.val)) =
      extractNext 13 0 (root a.val (16+b.val)) := by
  rw [extract_with_frame 13 0 _ _ phase_zero_frame,
    extract_with_frame 13 0 _ _ phase_zero_frame]
  change ((frameWindow phaseZeroRightFrame ([2,2]++root13 a.val (16+b.val))).drop 2).take 13 =
    ((frameWindow phaseZeroRightFrame ([2,2]++root a.val (16+b.val))).drop 2).take 13
  rw [terminal_alternatives_raw a b]

/-- The complete phase-zero checker agrees for every supplied successor. -/
theorem terminal_alternatives_checker (a : Fin 19) (b : Fin 3) (Z : List Nat) :
    capStepB 0 (root13 a.val (16+b.val)) Z =
      capStepB 0 (root a.val (16+b.val)) Z := by
  rw [check_with_frame 0 _ _ _ phase_zero_frame,
    check_with_frame 0 _ _ _ phase_zero_frame]
  change acceptB phaseZeroRightFrame ([2,2]++root13 a.val (16+b.val)) ([4,4]++Z) =
    acceptB phaseZeroRightFrame ([2,2]++root a.val (16+b.val)) ([4,4]++Z)
  have h := (phase_zero_tail_acceptB (beforeTail a.val (16+b.val))
    ([4,4]++Z) (beforeTail_bounded a b)).symm
  simpa only [beforeTail,root,root13,List.cons_append,List.nil_append] using h

/-- Any positive-length complete prefix check has the same result after
changing the terminal coefficient between four and thirteen. -/
theorem terminal_alternatives_same_follows (a : Fin 19) (b : Fin 3) (n : Nat) :
    follows 13 0 (n+1) (root13 a.val (16+b.val)) =
      follows 13 0 (n+1) (root a.val (16+b.val)) := by
  simp only [follows]
  rw [terminal_alternatives_successor a b,terminal_alternatives_checker a b]

#print axioms terminal_alternatives_raw
#print axioms terminal_alternatives_successor
#print axioms terminal_alternatives_checker
#print axioms terminal_alternatives_same_follows
end P196ResidualCylinder10
