import P196.W20ScalarT240.Terminal73ThirteenIncomingClosedAlgebra

namespace W20ScalarT240.Terminal73ElevenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fourth72_inverse (c w k : Nat)
    (hc : c≤1) (hw : w≤18) (hk : k≤1)
    (image : 11=(w+c)%10+(8+9*c+(w+k)/10)%10) :
    w=3 ∨ w=12 := by
  have quotient : (w+k)/10=0 ∨ (w+k)/10=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hcCases with rfl | rfl
  · rcases quotient with q | q
    · rw [q] at image
      change 11=w%10+8 at image
      omega
    · rw [q] at image
      change 11=w%10+9 at image
      omega
  · rcases quotient with q | q
    · rw [q] at image
      change 11=(w+1)%10+7 at image
      omega
    · rw [q] at image
      change 11=(w+1)%10+8 at image
      omega

theorem fourth73_bounds (c w x k : Nat)
    (hc : c≤1) (hx : x≤18) (hk : k≤1) (hw : w=3 ∨ w=12) :
    2≤(x+(w+c)/10)%10+(w+(x+k)/10)%10 ∧
      (x+(w+c)/10)%10+(w+(x+k)/10)%10≤13 := by
  have quotient : (x+k)/10=0 ∨ (x+k)/10=1 := by omega
  rcases hw with rfl | rfl
  · have sourceCut : (3+c)/10=0 := by omega
    rcases quotient with q | q <;> rw [sourceCut,q] <;> omega
  · have sourceCut : (12+c)/10=1 := by omega
    rcases quotient with q | q <;> rw [sourceCut,q] <;> omega

def row74 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,11,w.val] a.val).take 4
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

def Selected (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  w.val∈[3,4,8,9] ∧
  (w.val=3 → a.val=1) ∧
  (w.val≠3 → a.val=0) ∧
  (w.val=4 ∨ w.val=9 → b.val=1) ∧
  (row76 w a b c).take 3=[1,2,0] ∧
  (row77 w a b c d).take 2=[3,2] ∧
  (row78 w a b c d e).take 2=[7,4] ∧
  (row80 w a b c d e f g).take 2=[17,3] ∧
  (row80 w a b c d e f g).getD 2 0∈[1,6,10]

private theorem cell2 : ∀ a b c d e f g : Fin 2,
    Gate (2 : Fin 19) a b c d e f g →
      Selected (2 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell3 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell4 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell5 : ∀ a b c d e f g : Fin 2,
    Gate (5 : Fin 19) a b c d e f g →
      Selected (5 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell6 : ∀ a b c d e f g : Fin 2,
    Gate (6 : Fin 19) a b c d e f g →
      Selected (6 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell7 : ∀ a b c d e f g : Fin 2,
    Gate (7 : Fin 19) a b c d e f g →
      Selected (7 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell8 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell9 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell10 : ∀ a b c d e f g : Fin 2,
    Gate (10 : Fin 19) a b c d e f g →
      Selected (10 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell11 : ∀ a b c d e f g : Fin 2,
    Gate (11 : Fin 19) a b c d e f g →
      Selected (11 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell12 : ∀ a b c d e f g : Fin 2,
    Gate (12 : Fin 19) a b c d e f g →
      Selected (12 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem cell13 : ∀ a b c d e f g : Fin 2,
    Gate (13 : Fin 19) a b c d e f g →
      Selected (13 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

theorem gate_selected (w : Fin 19) (a b c d e f g : Fin 2)
    (lower : 2≤w.val) (upper : w.val≤13) (gate : Gate w a b c d e f g) :
    Selected w a b c d e f g := by
  have options : w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 := by omega
  rcases options with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · have eq : w=(2 : Fin 19) := Fin.ext h2
    subst w
    exact cell2 a b c d e f g gate
  · have eq : w=(3 : Fin 19) := Fin.ext h3
    subst w
    exact cell3 a b c d e f g gate
  · have eq : w=(4 : Fin 19) := Fin.ext h4
    subst w
    exact cell4 a b c d e f g gate
  · have eq : w=(5 : Fin 19) := Fin.ext h5
    subst w
    exact cell5 a b c d e f g gate
  · have eq : w=(6 : Fin 19) := Fin.ext h6
    subst w
    exact cell6 a b c d e f g gate
  · have eq : w=(7 : Fin 19) := Fin.ext h7
    subst w
    exact cell7 a b c d e f g gate
  · have eq : w=(8 : Fin 19) := Fin.ext h8
    subst w
    exact cell8 a b c d e f g gate
  · have eq : w=(9 : Fin 19) := Fin.ext h9
    subst w
    exact cell9 a b c d e f g gate
  · have eq : w=(10 : Fin 19) := Fin.ext h10
    subst w
    exact cell10 a b c d e f g gate
  · have eq : w=(11 : Fin 19) := Fin.ext h11
    subst w
    exact cell11 a b c d e f g gate
  · have eq : w=(12 : Fin 19) := Fin.ext h12
    subst w
    exact cell12 a b c d e f g gate
  · have eq : w=(13 : Fin 19) := Fin.ext h13
    subst w
    exact cell13 a b c d e f g gate

#print axioms fourth72_inverse
#print axioms fourth73_bounds
#print axioms gate_selected
end W20ScalarT240.Terminal73ElevenIncoming
