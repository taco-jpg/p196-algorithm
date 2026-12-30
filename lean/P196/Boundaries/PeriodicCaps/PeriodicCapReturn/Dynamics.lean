import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Caps

/-! Deterministic execution of complete physical cap edges. Every target-side
border and normalization guard is checked by the existing literal checker.
These definitions supply a Lean version of the independent-root cap search;
no finite exhaustion certificate or returning cap is asserted here. -/
namespace PeriodicCapReturn.Dynamics
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def middle (f : Frame) (Q : List Nat) : List Nat :=
  let out := (frameWindow f Q).drop f.targetLeft.length
  out.take (out.length-f.targetRight.length)

theorem middle_of_accept (f : Frame) (Q Z : List Nat) (h : Accept f Q Z) :
    middle f Q=Z := by
  simp only [middle,h.2.2.1,List.append_assoc,List.drop_left,
    List.length_append,Nat.add_sub_cancel,List.take_left]

def join (left : Bool) (Q W : List Nat) : List Nat :=
  if left then Q++W else W++Q

def candidate (left : Bool) (f : Frame) (W V Q : List Nat) : List Nat :=
  let out := middle f (join left Q W)
  if left then out.take (out.length-V.length) else out.drop V.length

theorem candidate_of_accept (left : Bool) (f : Frame) (W V Q Z : List Nat)
    (h : Accept f (join left Q W) (join left Z V)) :
    candidate left f W V Q=Z := by
  have hm := middle_of_accept _ _ _ h
  unfold candidate
  dsimp only
  rw [hm]
  cases left <;>
    simp only [join,Bool.false_eq_true,if_false,if_true,
      List.length_append,Nat.add_sub_cancel,List.take_left,List.drop_left]

def step (left : Bool) (f : Frame) (W V Q : List Nat) : Option (List Nat) :=
  let Z := candidate left f W V Q
  if acceptB f (join left Q W) (join left Z V) then some Z else none

theorem step_eq_some_iff (left : Bool) (f : Frame) (W V Q Z : List Nat) :
    step left f W V Q=some Z ↔ Accept f (join left Q W) (join left Z V) := by
  constructor
  · intro h
    by_cases hb : acceptB f (join left Q W)
        (join left (candidate left f W V Q) V)=true
    · simp only [step,hb,if_true] at h
      have he := Option.some.inj h
      have ha := (acceptB_iff _ _ _).mp hb
      simpa only [he] using ha
    · simp only [step,hb,if_false] at h
      cases h
  · intro h
    have he := candidate_of_accept left f W V Q Z h
    simp only [step,he,(acceptB_iff _ _ _).mpr h,if_true]

def walk (left : Bool) (F : Nat → Frame) (W : Nat → List Nat)
    (t : Nat) (Q : List Nat) : Nat → Option (List Nat)
  | 0 => some Q
  | n+1 => (step left (F t) (W t) (W (t+1)) Q).bind
      (fun Z => walk left F W (t+1) Z n)

theorem walk_of_edges (left : Bool) (F : Nat → Frame) (W : Nat → List Nat)
    (n t : Nat) (Q : Nat → List Nat)
    (h : ∀ i, i<n → Accept (F (t+i))
      (join left (Q i) (W (t+i))) (join left (Q (i+1)) (W (t+i+1)))) :
    walk left F W t (Q 0) n=some (Q n) := by
  induction n generalizing t Q with
  | zero => rfl
  | succ n ih =>
    have hz := h 0 (by omega)
    simp only [Nat.add_zero] at hz
    have hs := (step_eq_some_iff left (F t) (W t) (W (t+1)) (Q 0) (Q 1)).mpr hz
    simp only [walk,hs,Option.bind_some]
    apply ih (t+1) (fun i=>Q (i+1))
    intro i hi
    have he := h (i+1) (by omega)
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

theorem walk_of_left_caps (period : Nat) (W : Nat → ResetTile)
    (P : Nat → List Nat) (h : LeftCaps period W P) :
    walk true (ResetTiles.leftFrameAt W) (fun t=>(W t).word) 0 (P 0) period=
      some (P 0) := by
  have he := walk_of_edges true (ResetTiles.leftFrameAt W) (fun t=>(W t).word)
    period 0 (fun i=>P (i%period)) (by
      intro i hi
      simpa only [join,if_true,Nat.zero_add,Nat.mod_eq_of_lt hi] using h i hi)
  simpa only [Nat.zero_mod,Nat.mod_self] using he

theorem walk_of_right_caps (period : Nat) (W : Nat → ResetTile)
    (R : Nat → List Nat) (h : RightCaps period W R) :
    walk false (ResetTiles.rightFrameAt W) (fun t=>(W t).word) 0 (R 0) period=
      some (R 0) := by
  have he := walk_of_edges false (ResetTiles.rightFrameAt W) (fun t=>(W t).word)
    period 0 (fun i=>R (i%period)) (by
      intro i hi
      simpa only [join,Bool.false_eq_true,if_false,Nat.zero_add,Nat.mod_eq_of_lt hi] using h i hi)
  simpa only [Nat.zero_mod,Nat.mod_self] using he

#print axioms middle_of_accept
#print axioms candidate_of_accept
#print axioms step_eq_some_iff
#print axioms walk_of_edges
#print axioms walk_of_left_caps
#print axioms walk_of_right_caps
end PeriodicCapReturn.Dynamics
