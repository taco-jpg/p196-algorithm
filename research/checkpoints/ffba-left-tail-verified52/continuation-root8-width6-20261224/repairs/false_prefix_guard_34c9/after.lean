import P196.UniformCapLeftTailDynamics.OddOpeningFamily
import Lean.PrivateName

/-! Two exact residual width-six roots fail at the genuine phase-seven
literal target prefix. Every earlier complete physical edge is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "existingWidthSixTargetUnique" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.OddOpeningFamily
    `UniformCapLeftTailDynamics.left_step_target_unique))

def rootEightWidthSixCandidate (i : Fin 2) : List Nat :=
  if i.val=0 then [17,1,0,8,6,2] else [18,2,0,8,6,2]

def rootEightWidthSixTrace (i : Fin 2) : List (List Nat) :=
  if i.val=0 then
    [[17,1,0,8,6,2], [12,9,1,8,14,8], [5,9,3,17,8,17],
     [9,14,12,11,16,16], [0,10,6,4,14,14], [1,1,7,10,9,10],
     [3,2,15,1,0,2], [4,5,8,7,1,2]]
  else
    [[18,2,0,8,6,2], [13,11,2,8,14,8], [8,3,5,17,8,17],
     [12,11,8,13,16,16], [6,3,18,7,14,14], [7,9,12,16,12,10],
     [16,9,5,14,6,2], [8,6,15,10,11,8]]

private theorem root_eight_width_six_initial : ∀ i : Fin 2,
    (rootEightWidthSixTrace i).getD 0 []=rootEightWidthSixCandidate i := by
  decide +kernel

private theorem root_eight_width_six_edges_checked : ∀ i : Fin 2, ∀ t : Fin 7,
    acceptB (leftFrame (tableFrame (t.val%76))
      (uniformCarry t.val 0) (uniformDigit t.val 0) (uniformValue (t.val+1) 0))
      ((rootEightWidthSixTrace i).getD t.val []++
        [uniformValue t.val 0,uniformValue t.val 0])
      ((rootEightWidthSixTrace i).getD (t.val+1) []++
        [uniformValue (t.val+1) 0,uniformValue (t.val+1) 0])=true := by
  decide +kernel

/-- Fourteen complete physical edges of the two original roots. -/
theorem root_eight_width_six_trace_accepted (i : Fin 2) (t : Fin 7) :
    leftCapStep t.val 0 ((rootEightWidthSixTrace i).getD t.val [])
      ((rootEightWidthSixTrace i).getD (t.val+1) []) := by
  exact (acceptB_iff _ _ _).mp (root_eight_width_six_edges_checked i t)

private theorem root_eight_width_six_bad_head : ∀ i : Fin 2,
    (frameWindow (leftFrame (tableFrame 7) 0 4 8)
      ((rootEightWidthSixTrace i).getD 7 []++[4,4])).headD 0≠17 := by
  decide +kernel

/-- The actual window begins with eight or sixteen, whereas its literal
physical target prefix is seventeen, independently of a proposed target. -/
theorem root_eight_width_six_phase7_no_successor (i : Fin 2) (Z : List Nat) :
    ¬ Accept (leftFrame (tableFrame 7) 0 4 8)
      ((rootEightWidthSixTrace i).getD 7 []++[4,4]) (Z++[8,8]) := by
  intro h
  have hw := h.2.2.1
  change frameWindow (leftFrame (tableFrame 7) 0 4 8)
    ((rootEightWidthSixTrace i).getD 7 []++[4,4])=[17]++(Z++[8,8])++[] at hw
  have hh := congrArg (fun L : List Nat => L.headD 0) hw
  change (frameWindow (leftFrame (tableFrame 7) 0 4 8)
    ((rootEightWidthSixTrace i).getD 7 []++[4,4])).headD 0=17 at hh
  exact root_eight_width_six_bad_head i hh

private theorem root_eight_width_six_trace_forced (i : Fin 2)
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hroot : Q 0=rootEightWidthSixCandidate i) :
    ∀ n, n≤7 → Q n=(rootEightWidthSixTrace i).getD n [] := by
  intro n
  induction n with
  | zero =>
    intro _
    exact hroot.trans (root_eight_width_six_initial i).symm
  | succ n ih =>
    intro hn
    have hn7 : n<7 := by omega
    have hp := ih (by omega)
    have hn228 : n<228 := by omega
    have hnext228 : n+1<228 := by omega
    have hs := h n hn228
    rw [Nat.mod_eq_of_lt hn228,Nat.mod_eq_of_lt hnext228,hp] at hs
    exact existingWidthSixTargetUnique n 0 _ _ _ hs
      (root_eight_width_six_trace_accepted i ⟨n,hn7⟩)

/-- Neither residual six-cell word is the root of the same actual return. -/
theorem returning_left_root_eight_width_six_candidate_rejected
    (i : Fin 2) (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Q 0≠rootEightWidthSixCandidate i := by
  intro hroot
  have h7 := root_eight_width_six_trace_forced i Q h hroot 7 (by decide)
  have hs := h 7 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at hs
  rw [h7] at hs
  exact root_eight_width_six_phase7_no_successor i (Q 8) hs

#print axioms root_eight_width_six_trace_accepted
#print axioms root_eight_width_six_phase7_no_successor
#print axioms returning_left_root_eight_width_six_candidate_rejected
end UniformCapLeftTailDynamics
