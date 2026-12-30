import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.LeftFiveCheck

/-! Evaluation of the existing physical walk with explicit intermediate rows.
The equations below retain the original transition and acceptance predicate. -/
namespace PeriodicCapReturn.LeftFiveCheck.Eval
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
open PeriodicCapReturn.Dynamics
open N228SpatialThreeBulk
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def forceWord {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | 0::A, k => forceWord A (fun B=>k (0::B))
  | (Nat.succ a)::A, k => forceWord A (fun B=>k ((Nat.succ a)::B))

theorem forceWord_eq {α : Type} (Q : List Nat) (k : List Nat → α) :
    forceWord Q k=k Q := by
  induction Q generalizing k with
  | nil => rfl
  | cons a A ih =>
    cases a with
    | zero => exact ih (fun B=>k (0::B))
    | succ a => exact ih (fun B=>k ((Nat.succ a)::B))

def eagerStep (left : Bool) (f : Frame) (W V Q : List Nat) : Option (List Nat) :=
  forceWord (candidate left f W V Q)
    (fun Z=>if acceptB f (join left Q W) (join left Z V) then some Z else none)

theorem eagerStep_eq_step (left : Bool) (f : Frame) (W V Q : List Nat) :
    eagerStep left f W V Q=step left f W V Q := by
  unfold eagerStep step
  exact forceWord_eq _ _

def eagerWalk (left : Bool) (F : Nat → Frame) (W : Nat → List Nat)
    (t : Nat) (Q : List Nat) : Nat → Option (List Nat)
  | 0 => some Q
  | n+1 => (eagerStep left (F t) (W t) (W (t+1)) Q).bind
      (fun Z=>eagerWalk left F W (t+1) Z n)

theorem eagerWalk_eq_walk (left : Bool) (F : Nat → Frame) (W : Nat → List Nat)
    (t : Nat) (Q : List Nat) (n : Nat) :
    eagerWalk left F W t Q n=walk left F W t Q n := by
  induction n generalizing t Q with
  | zero => rfl
  | succ n ih =>
    simp only [eagerWalk,walk,eagerStep_eq_step]
    cases step left (F t) (W t) (W (t+1)) Q with
    | none => rfl
    | some Z => exact ih (t+1) Z

def eagerRejectNine (s a b c d : Nat) : Bool :=
  decide (eagerWalk true (fun t=>leftFrameAt t s) (fun t=>word t s)
    0 (root s a b c d) 9=none)

theorem eagerRejectNine_eq (s a b c d : Nat) :
    eagerRejectNine s a b c d=rejectNine s a b c d := by
  simp only [eagerRejectNine,rejectNine,eagerWalk_eq_walk]

#print axioms forceWord_eq
#print axioms eagerStep_eq_step
#print axioms eagerWalk_eq_walk
#print axioms eagerRejectNine_eq
end PeriodicCapReturn.LeftFiveCheck.Eval

