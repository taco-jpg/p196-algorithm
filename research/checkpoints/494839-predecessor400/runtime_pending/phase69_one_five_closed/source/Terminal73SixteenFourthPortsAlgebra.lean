import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal69OneFourthAlgebra

namespace W20ScalarT240.Terminal73SixteenFourthPorts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,16,w.val] a.val).take 4
def row75 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 w a) b.val).take 4
def row76 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 75 (row75 w a b) c.val).take 4
def row77 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 w a b c) d.val).take 3
def row78 (w : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 77 (row77 w a b c d) e.val).take 3
def row79 (w : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 w a b c d e) f.val).take 3
def row80 (w : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 w a b c d e f) g.val).take 3

def Gate (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  ((row75 w a b).getD 2 0+((row75 w a b).getD 3 0+c.val)/10)/10=1 ∧
  (row78 w a b c d e).getD 0 0=7 ∧
  ((row80 w a b c d e f g).take 2=[17,3] ∨
    (row80 w a b c d e f g).take 2=[17,12]) ∧
  (row80 w a b c d e f g).getD 2 0∈[1,6,10,15]

private theorem cell0 : ∀ a b c d e f g : Fin 2,
    Gate (0 : Fin 19) a b c d e f g → (0 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell1 : ∀ a b c d e f g : Fin 2,
    Gate (1 : Fin 19) a b c d e f g → (1 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell2 : ∀ a b c d e f g : Fin 2,
    Gate (2 : Fin 19) a b c d e f g → (2 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell3 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) a b c d e f g → (3 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell4 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) a b c d e f g → (4 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell5 : ∀ a b c d e f g : Fin 2,
    Gate (5 : Fin 19) a b c d e f g → (5 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell6 : ∀ a b c d e f g : Fin 2,
    Gate (6 : Fin 19) a b c d e f g → (6 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell7 : ∀ a b c d e f g : Fin 2,
    Gate (7 : Fin 19) a b c d e f g → (7 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell8 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) a b c d e f g → (8 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell9 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) a b c d e f g → (9 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell10 : ∀ a b c d e f g : Fin 2,
    Gate (10 : Fin 19) a b c d e f g → (10 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell11 : ∀ a b c d e f g : Fin 2,
    Gate (11 : Fin 19) a b c d e f g → (11 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell12 : ∀ a b c d e f g : Fin 2,
    Gate (12 : Fin 19) a b c d e f g → (12 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell13 : ∀ a b c d e f g : Fin 2,
    Gate (13 : Fin 19) a b c d e f g → (13 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell14 : ∀ a b c d e f g : Fin 2,
    Gate (14 : Fin 19) a b c d e f g → (14 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell15 : ∀ a b c d e f g : Fin 2,
    Gate (15 : Fin 19) a b c d e f g → (15 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell16 : ∀ a b c d e f g : Fin 2,
    Gate (16 : Fin 19) a b c d e f g → (16 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell17 : ∀ a b c d e f g : Fin 2,
    Gate (17 : Fin 19) a b c d e f g → (17 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

private theorem cell18 : ∀ a b c d e f g : Fin 2,
    Gate (18 : Fin 19) a b c d e f g → (18 : Nat)=18 ∧ a.val=1 := by
  unfold Gate
  decide +kernel

theorem certificate (w : Fin 19) (a b c d e f g : Fin 2)
    (gate : Gate w a b c d e f g) : w.val=18 ∧ a.val=1 := by
  have bound := w.isLt
  have choices : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 ∨ w.val=14 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by omega
  rcases choices with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · have equal : w=(0 : Fin 19) := Fin.ext hw
    subst w
    exact cell0 a b c d e f g gate
  · have equal : w=(1 : Fin 19) := Fin.ext hw
    subst w
    exact cell1 a b c d e f g gate
  · have equal : w=(2 : Fin 19) := Fin.ext hw
    subst w
    exact cell2 a b c d e f g gate
  · have equal : w=(3 : Fin 19) := Fin.ext hw
    subst w
    exact cell3 a b c d e f g gate
  · have equal : w=(4 : Fin 19) := Fin.ext hw
    subst w
    exact cell4 a b c d e f g gate
  · have equal : w=(5 : Fin 19) := Fin.ext hw
    subst w
    exact cell5 a b c d e f g gate
  · have equal : w=(6 : Fin 19) := Fin.ext hw
    subst w
    exact cell6 a b c d e f g gate
  · have equal : w=(7 : Fin 19) := Fin.ext hw
    subst w
    exact cell7 a b c d e f g gate
  · have equal : w=(8 : Fin 19) := Fin.ext hw
    subst w
    exact cell8 a b c d e f g gate
  · have equal : w=(9 : Fin 19) := Fin.ext hw
    subst w
    exact cell9 a b c d e f g gate
  · have equal : w=(10 : Fin 19) := Fin.ext hw
    subst w
    exact cell10 a b c d e f g gate
  · have equal : w=(11 : Fin 19) := Fin.ext hw
    subst w
    exact cell11 a b c d e f g gate
  · have equal : w=(12 : Fin 19) := Fin.ext hw
    subst w
    exact cell12 a b c d e f g gate
  · have equal : w=(13 : Fin 19) := Fin.ext hw
    subst w
    exact cell13 a b c d e f g gate
  · have equal : w=(14 : Fin 19) := Fin.ext hw
    subst w
    exact cell14 a b c d e f g gate
  · have equal : w=(15 : Fin 19) := Fin.ext hw
    subst w
    exact cell15 a b c d e f g gate
  · have equal : w=(16 : Fin 19) := Fin.ext hw
    subst w
    exact cell16 a b c d e f g gate
  · have equal : w=(17 : Fin 19) := Fin.ext hw
    subst w
    exact cell17 a b c d e f g gate
  · have equal : w=(18 : Fin 19) := Fin.ext hw
    subst w
    exact cell18 a b c d e f g gate

theorem five_prefix : ∀ a b c d : Fin 2,
    (Terminal69OneFourth.row73 5 a b c d).getD 2 0=16 →
    Terminal69OneFourth.row72 5 a b c=[7,13,8,8] := by
  decide +kernel

theorem coordinate_fourth (r d : Nat) :
    (step 72 [7,13,8,8,r] d).getD 3 0=
      r%10+(8+(r+d)/10)%10 := by
  rfl

theorem fourth_inverse : ∀ (r : Fin 19) (d : Fin 2),
    r.val%10+(8+(r.val+d.val)/10)%10=18 →
    r.val=9 ∧ d.val=1 := by
  decide +kernel

theorem coordinate_fifth (v a : Nat) :
    (step 72 [7,13,8,8,9,v] a).getD 4 0=
      v%10+(9+(v+a)/10)%10 := by
  rfl

theorem sixth_inverse : ∀ (v : Fin 19) (a k : Fin 2),
    (v.val+a.val)/10=1 →
    (v.val%10+k.val)/10=1 →
    v.val=9 ∧ a.val=1 ∧ k.val=1 := by
  decide +kernel

theorem low_ports : ∀ l : Fin 2,
    (norm [7,13,8,8,9] l.val).2=0 ∧
    (norm [7,13,8,8,9,9] l.val).2=0 := by
  decide +kernel

#print axioms certificate
#print axioms five_prefix
#print axioms coordinate_fourth
#print axioms fourth_inverse
#print axioms coordinate_fifth
#print axioms sixth_inverse
#print axioms low_ports
end W20ScalarT240.Terminal73SixteenFourthPorts
