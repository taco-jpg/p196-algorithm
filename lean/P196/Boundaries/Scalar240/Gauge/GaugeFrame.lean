import P196.Boundaries.Scalar240.Gauge.GaugeDraft

/-! Exact physical-port and crop identities for the two proposed glides.
These identities concern the unchanged W20 checker, including wrap at 240.
The established coefficient glide is not claimed as new. -/
namespace W20ScalarGauge
open W20ScalarT240
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option Elab.async false

def leftCell (t : Nat) : Nat := (leftRow t).getD (cut t%20) 0
def borderCell (t : Nat) : Nat :=
  (leftRow ((t+1)%240)).getD (cut t%20) 0
def prefixLow (t : Nat) : Nat := (leftCell t+leftLow t (cut t))%10
def prefixHigh (shift t : Nat) : Nat :=
  (leftCell t+(1-leftHigh ((t+shift)%240) (cut ((t+shift)%240))))%10

def FrameFacts (shift t : Nat) : Prop :=
  let u := (t+shift)%240
  leftLow u (cut u)≤1 ∧ leftHigh u (cut u)≤1 ∧
  leftCell t≤18 ∧ leftCell ((t+1)%240)≤18 ∧
  (if leftPad t then
     (leftCell t+leftLow t (cut t))/10=1-leftLow u (cut u) ∧
     (leftCell t+(1-leftHigh u (cut u)))/10=leftHigh t (cut t) ∧
     (clock t≠0 → prefixHigh shift t=9-leftHighDigit u (cut u+19))
   else
     leftLow t (cut t)=1-leftLow u (cut u) ∧
     leftHigh t (cut t)=1-leftHigh u (cut u) ∧
     leftHighDigit t (cut t+19)=9-leftHighDigit u (cut u+19)) ∧
  (t%4=0 → prefixLow t+leftHighDigit t (cut t+19)=borderCell t) ∧
  (t%4=3 → prefixLow t+prefixHigh shift t=leftCell ((t+1)%240)) ∧
  (t%4=2 → 18-borderCell u=leftCell ((t+1)%240))

def ScalarFacts (shift delta r t : Nat) : Prop :=
  let u := (t+shift)%240
  let R := (r+delta)%6
  scalarR R t≤18 ∧ scalarR R ((t+1)%240)≤18 ∧
  carryR R t=1-carryR r u ∧
  digitR R t=9-digitR r u ∧
  (scalarR R t+carryR R t)/10=carryR R t ∧
  scalarR R ((t+1)%240)=18-scalarR r ((u+1)%240) ∧
  scalarR R ((t+1)%240)=2*digitR R t

instance (shift t : Nat) : Decidable (FrameFacts shift t) := by
  unfold FrameFacts
  infer_instance

instance (shift delta r t : Nat) : Decidable (ScalarFacts shift delta r t) := by
  unfold ScalarFacts
  infer_instance

def shiftOf (k : Fin 2) : Nat := if k.val=0 then 142 else 62
def deltaOf (k : Fin 2) : Nat := if k.val=0 then 1 else 5

theorem frame_checked : ∀k:Fin 2, ∀t:Fin 240, FrameFacts (shiftOf k) t.val := by
  decide +kernel

theorem scalar_checked : ∀k:Fin 2, ∀r:Fin 6, ∀t:Fin 240,
    ScalarFacts (shiftOf k) (deltaOf k) r.val t.val := by
  decide +kernel

#print axioms frame_checked
#print axioms scalar_checked
end W20ScalarGauge
