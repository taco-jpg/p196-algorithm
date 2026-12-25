import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! The shared finite laws for the original Query17 joint18 window.
This specification uses source rows0..16, target17, and update depth1..9.
Terminal ports are free. It asserts no hidden period or physical realization. -/
namespace UniformSixRelaxationProbe.Query17JointStencil
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure Rules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤16 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤16 → ∀ d, 1≤d → d≤8 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤16 → ∀ d, 1≤d → d≤9 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤16 → i%2=0 → ∀ d, 1≤d → d≤9 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤15 → i%2=1 → ∀ d, 1≤d → d≤9 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

def coefficientTable : List (List Nat) := [[8,8,4],[16,12,6],[14,5,14],[10,10,9],[2,2,0],[4,2,0],[8,4,0],[12,4,7],[5,9,15],[15,5,5],[11,11,11],[4,4,4],[8,8,8],[16,16,16],[14,14,14],[10,10,10],[2,2,2],[4,4,2]]
def inletTable : List (List Nat) := [[0,0,0],[1,0,1],[0,1,0],[1,1,1],[0,0,0],[0,0,0],[0,0,0],[0,0,1],[1,1,0],[0,0,1],[1,1,0],[0,0,0],[0,0,0],[1,1,1],[1,1,0],[1,1,1],[0,0,0]]
def highTable : List (List Nat) := [[0,0,0],[1,1,0],[1,0,1],[1,1,1],[0,0,0],[0,0,0],[0,0,0],[1,0,0],[0,0,1],[1,0,0],[1,1,1],[0,0,0],[0,0,0],[1,1,1],[1,1,1],[1,1,1],[0,0,0]]

def Coefficients (A : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 18, ∀ d : Fin 3,
    A i.val (d.val+1)=(coefficientTable.getD i.val []).getD d.val 0
def LowPorts (L : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, ∀ d : Fin 3,
    L i.val (d.val+1)=(inletTable.getD i.val []).getD d.val 0
def HighPorts (H : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, ∀ d : Fin 3,
    H i.val (d.val+1)=(highTable.getD i.val []).getD d.val 0

#print axioms Rules
#print axioms Coefficients
#print axioms LowPorts
#print axioms HighPorts
end UniformSixRelaxationProbe.Query17JointStencil
