import P196.N152CarrySeparation.SevenFrameLiteralBridge
import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts

/-! A closed u17 local control with a nonempty third-case predecessor.
The explicit residual formula and full words satisfy every listed map and
carry condition through phase60. This is not a ReturningLeftCap trajectory,
First228 witness, or statement about the original196 orbit.
No accepted proof body is copied or reexecuted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyTwoSeventeenLocalControl

def residual (A : List Nat) (l h p q : Nat) : List Nat :=
  List.zipWith (·+·) (digits A l++[p+exitCarry A l])
    ((q+exitCarry A.reverse h)::(digits A.reverse h).reverse)

def G : List Nat := [14,11,6]
def F : List Nat := [9,3,14]
def H : List Nat := [14,11,6,9]
def J : List Nat := [14,11,6,9,13,16]
def Y : List Nat := [9,3,14,9,7,14]
def P : List Nat := [5,13,8,4]
def S : List Nat := [5,13,8,4,17,12]
def V : List Nat := [11,6,17,9,15,6]
def Q54 : List Nat := [11,6,17,9,15,6,2]
def Q55 : List Nat := [11,8,14,8,6,12,8]
def Q56 : List Nat := [3,18,8,17,13,4,17]
def Q57 : List Nat := [8,12,17,16,12,8,12]
def Q58 : List Nat := [17,5,16,14,5,18,5]
def Q59 : List Nat := [14,13,12,12,10,14,14]
def Q60 : List Nat := [9,8,6,6,2,10,10]
def Q61 : List Nat := [18,14,12,8,3,2,3]

theorem bounded_words :
    bounded G ∧
    bounded F ∧
    bounded H ∧
    bounded J ∧
    bounded Y ∧
    bounded P ∧
    bounded S ∧
    bounded V ∧
    bounded Q54 ∧
    bounded Q55 ∧
    bounded Q56 ∧
    bounded Q57 ∧
    bounded Q58 ∧
    bounded Q59 ∧
    bounded Q60 ∧
    bounded Q61 := by
  simp [bounded,G,F,H,J,Y,P,S,V,Q54,Q55,Q56,Q57,Q58,Q59,Q60,Q61]

theorem same_predecessor_and_prefix :
    G≠[] ∧
    H=G++[9] ∧
    J=H++[13,16] ∧
    Y=F++[9,7,14] ∧
    exitCarry G 0=0 ∧
    exitCarry G.reverse 1=1 ∧
    F=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 ∧
    exitCarry F 1=1 ∧
    exitCarry H 0=0 ∧
    exitCarry H.reverse 1=1 ∧
    F++[9]=N152CarrySeparation.NeutralRunInverse.aligned H 0 1 ∧
    exitCarry J 0=1 ∧
    exitCarry J.reverse 1=1 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    P=ShiftedZeroPrefix.wordOne F (5+exitCarry F.reverse 0) ∧
    exitCarry P 0=0 ∧
    exitCarry P.reverse 1=0 ∧
    P≠[] ∧
    S=P++[17,12] := by
  decide

theorem complete_maps_and_ports :
    residual Y 1 1 4 5=S++[10] ∧
    exitCarry S 0=1 ∧
    exitCarry S.reverse 1=0 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
    Q54=V++[2] ∧
    residual V 1 0 2 8=Q55 ∧
    residual Q54 1 0 2 8=Q55++[4] ∧
    exitCarry Q54 1=0 ∧
    exitCarry Q55 1=0 ∧
    exitCarry Q55.reverse 0=1 ∧
    Q56=N152CarrySeparation.NeutralRunInverse.aligned Q55 1 0 ∧
    residual Q56 1 0 8 4=Q57++[16] ∧
    exitCarry Q57 0=1 ∧
    exitCarry Q57.reverse 1=0 ∧
    Q58=N152CarrySeparation.NeutralRunInverse.aligned Q57 0 1 ∧
    residual Q58 1 1 4 5=Q59++[10] ∧
    exitCarry Q59 0=1 ∧
    exitCarry Q59.reverse 1=1 ∧
    Q60=N152CarrySeparation.NeutralRunInverse.aligned Q59 0 1 ∧
    residual Q60 1 0 2 5=5::Q61 := by
  decide

theorem later_head_row :
    Q56.headD 0=3 ∧
    Q57.headD 0=8 ∧
    exitCarry Q57.tail.reverse 1=1 ∧
    Q58.headD 0=17 ∧
    Q59.headD 0=14 ∧
    exitCarry Q59.tail.reverse 1=1 ∧
    Q60.headD 0=9 ∧
    exitCarry Q60.tail.reverse 0=0 := by
  decide

#print axioms bounded_words
#print axioms same_predecessor_and_prefix
#print axioms complete_maps_and_ports
#print axioms later_head_row

end PhaseFiftyTwoSeventeenLocalControl
end UniformCapLeftTailDynamics
