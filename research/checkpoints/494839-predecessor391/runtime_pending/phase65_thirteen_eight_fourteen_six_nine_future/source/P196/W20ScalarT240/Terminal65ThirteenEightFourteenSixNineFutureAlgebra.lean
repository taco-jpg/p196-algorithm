import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightFourteenSixNineFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (a : Fin 2) : List Nat :=
  (step 65 [5,13,8,14,16,9] a.val).take 6
def row67 (a b : Fin 2) : List Nat :=
  (step 66 (row66 a) b.val).take 6
def row68 (a b c : Fin 2) : List Nat :=
  (step 67 (row67 a b) c.val).take 6
def row69 (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 a b c) d.val).take 5

def LateSource (a c : Fin 2) : List Nat :=
  if a.val=0 then [12,10,1,0,0] else [12,10,1,2,3+c.val]

def Early (a b c d : Fin 2) : Prop :=
  (a.val=0 ∧ b.val=1 ∧ c.val=1 ∧ d.val=1 ∧
    row66 a=[11,6,18,9,13,9] ∧
    row67 a b=[11,8,15,9,4,4] ∧
    row68 a b c=[3,18,10,9,9,9]) ∨
  (a.val=1 ∧
    row66 a=[11,6,18,9,14,0] ∧
    row67 a b=[11,8,15,9,5,5] ∧
    row68 a b c=[3,18,10,9,11,10+c.val])

theorem early_selection (a b c d : Fin 2)
    (future : (row69 a b c d).take 3=[12,10,1]) :
    Early a b c d ∧ row69 a b c d=LateSource a c := by
  revert a b c d
  unfold Early LateSource
  decide +kernel

theorem zero_low_ports (l m : Nat) (hl : l≤1) (hm : m≤1) :
    (norm [11,8,15,9,4,4] l).2=0 ∧
    (norm [3,18,10,9,9,9] m).2=1 := by
  have ls : l=0 ∨ l=1 := by omega
  have ms : m=0 ∨ m=1 := by omega
  rcases ls with rfl | rfl <;> rcases ms with rfl | rfl <;>
    constructor <;> rfl

def row70 (a c e : Fin 2) : List Nat :=
  (step 69 (LateSource a c) e.val).take 5
def row71 (a c e f : Fin 2) : List Nat :=
  (step 70 (row70 a c e) f.val).take 5
def row72 (a c e f g : Fin 2) : List Nat :=
  (step 71 (row71 a c e f) g.val).take 5
def row73 (a c e f g h : Fin 2) : List Nat :=
  (step 72 (row72 a c e f g) h.val).take 4

theorem late_ports (a c e f g h : Fin 2) :
    ((LateSource a c).getD 4 0+e.val)/10=0 ∧
    ((row71 a c e f).getD 4 0+g.val)/10=a.val ∧
    (row73 a c e f g h).take 3=[11,12,14] ∧
    5≤(row73 a c e f g h).getD 3 0 ∧
    (row73 a c e f g h).getD 3 0≤14 := by
  revert a c e f g h
  decide +kernel

theorem zero_late (c f g h : Fin 2) :
    row73 0 c 0 f g h=[11,12,14,6+g.val] := by
  revert c f g h
  decide +kernel

#print axioms early_selection
#print axioms zero_low_ports
#print axioms late_ports
#print axioms zero_late
end W20ScalarT240.Terminal65ThirteenEightFourteenSixNineFuture
