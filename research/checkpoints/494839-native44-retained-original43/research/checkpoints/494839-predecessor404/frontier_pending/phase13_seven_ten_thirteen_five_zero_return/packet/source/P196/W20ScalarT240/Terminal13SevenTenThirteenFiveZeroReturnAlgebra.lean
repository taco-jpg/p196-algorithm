import P196.W20ScalarT240.Terminal33SevenTwelveEightSmallFifthAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenFiveTenthAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenFiveZeroReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def zero22 : List Nat := (step 21 [9,5,13,7,8,6,7,5,0] 0).take 9
def zero23 (b : Nat) : List Nat := (step 22 zero22 b).take 9
def zero24 (b c : Nat) : List Nat := (step 23 (zero23 b) c).take 9
def zero25 (b c d : Nat) : List Nat := (step 24 (zero24 b c) d).take 8

theorem zero_trace (b c d : Fin 2) :
    zero25 b.val c.val d.val=[8,12,14,13,9,9,11,5+c.val] := by
  have h : ∀ b c d : Fin 2,
      zero25 b.val c.val d.val=[8,12,14,13,9,9,11,5+c.val] := by
    decide +kernel
  exact h b c d

def tail26 (i a : Nat) : List Nat := (step 25 [8,12,14,13,9,9,11,5+i] a).take 8
def tail27 (i a b : Nat) : List Nat := (step 26 (tail26 i a) b).take 8
def tail28 (i a b c : Nat) : List Nat := (step 27 (tail27 i a b) c).take 8
def tail29 (i a b c d : Nat) : List Nat := (step 28 (tail28 i a b c) d).take 7

theorem tail_trace (i a b c d : Fin 2) :
    tail29 i.val a.val b.val c.val d.val=[17,11,13,16,7,6,7+4*i.val+2*a.val+c.val] := by
  have h : ∀ i a b c d : Fin 2,
      tail29 i.val a.val b.val c.val d.val=[17,11,13,16,7,6,7+4*i.val+2*a.val+c.val] := by
    decide +kernel
  exact h i a b c d

def bridge30 (a : Nat) : List Nat := (step 29 [17,11,13,16,7,6] a).take 6
def bridge31 (a b : Nat) : List Nat := (step 30 (bridge30 a) b).take 6
def bridge32 (a b c : Nat) : List Nat := (step 31 (bridge31 a b) c).take 6
def bridge33 (a b c d : Nat) : List Nat := (step 32 (bridge32 a b c) d).take 5

def BridgeGate (a b c d e : Fin 2) : Prop :=
  ((bridge33 a.val b.val c.val d.val).getD 4 0+e.val)/10=0 →
  1≤a.val+c.val ∧
  bridge33 a.val b.val c.val d.val=[10,7,12,8,1+2*a.val+c.val] ∧
  ((bridge31 a.val b.val).getD 5 0+c.val)/10=1 ∧
  ((bridge32 a.val b.val c.val).getD 5 0+d.val)/10=0

set_option synthInstance.maxSize 4096 in
private noncomputable instance (a b c d e : Fin 2) : Decidable (BridgeGate a b c d e) := by
  unfold BridgeGate
  infer_instance

theorem bridge_certificate (a b c d e : Fin 2) : BridgeGate a b c d e := by
  have h : ∀ a b c d e : Fin 2, BridgeGate a b c d e := by
    decide +kernel
  exact h a b c d e

theorem old_seven_cut_zero (incomingA incomingC fourth outgoingA outgoingC third : Nat)
    (incoming : Terminal29ThirteenSixteenFifth.IncomingCases 7 incomingA incomingC fourth)
    (outgoing : Terminal29ThirteenSixteenFifth.FourRefined fourth outgoingA outgoingC third) :
    outgoingA=0 := by
  unfold Terminal29ThirteenSixteenFifth.IncomingCases at incoming
  unfold Terminal29ThirteenSixteenFifth.FourRefined at outgoing
  omega

#print axioms zero_trace
#print axioms tail_trace
#print axioms bridge_certificate
#print axioms old_seven_cut_zero
end W20ScalarT240.Terminal13SevenTenThirteenFiveZeroReturn
