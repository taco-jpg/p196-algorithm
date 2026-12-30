import P196.W20ScalarT240.Terminal73FifteenSelectedClosedAlgebra

namespace W20ScalarT240.Terminal73FifteenFourthPorts
open Terminal73FifteenSelectedClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Ports (w a : Nat) : Prop :=
  (w=13 ∧ a=1) ∨ (w=18 ∧ a=0)

def LaterPorts (c e f g : Nat) : Prop :=
  (c=0 ∧ e=0 ∧ g=0) ∨
  (c=1 ∧ e=0 ∧ g=1) ∨
  (c=1 ∧ e=1 ∧ f=1 ∧ g=1)

def Result (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  Ports w.val a.val ∧
  row75 w a b=[10,10,9,11] ∧
  row76 w a b c=[1,2,0,3+c.val] ∧
  row77 w a b c d=[3,2,3+c.val] ∧
  LaterPorts c.val e.val f.val g.val ∧
  row80 w a b c d e f g∈[[17,3,1],[17,3,6],[17,3,10]]

set_option synthInstance.maxSize 16384 in
private theorem cell0 : ∀ a b c d e f g : Fin 2,
    Gate (0 : Fin 19) a b c d e f g →
      Result (0 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell1 : ∀ a b c d e f g : Fin 2,
    Gate (1 : Fin 19) a b c d e f g →
      Result (1 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell2 : ∀ a b c d e f g : Fin 2,
    Gate (2 : Fin 19) a b c d e f g →
      Result (2 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell3 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) a b c d e f g →
      Result (3 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell4 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) a b c d e f g →
      Result (4 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell5 : ∀ a b c d e f g : Fin 2,
    Gate (5 : Fin 19) a b c d e f g →
      Result (5 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell6 : ∀ a b c d e f g : Fin 2,
    Gate (6 : Fin 19) a b c d e f g →
      Result (6 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell9 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) a b c d e f g →
      Result (9 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell10 : ∀ a b c d e f g : Fin 2,
    Gate (10 : Fin 19) a b c d e f g →
      Result (10 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell11 : ∀ a b c d e f g : Fin 2,
    Gate (11 : Fin 19) a b c d e f g →
      Result (11 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell12 : ∀ a b c d e f g : Fin 2,
    Gate (12 : Fin 19) a b c d e f g →
      Result (12 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell13 : ∀ a b c d e f g : Fin 2,
    Gate (13 : Fin 19) a b c d e f g →
      Result (13 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell14 : ∀ a b c d e f g : Fin 2,
    Gate (14 : Fin 19) a b c d e f g →
      Result (14 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell15 : ∀ a b c d e f g : Fin 2,
    Gate (15 : Fin 19) a b c d e f g →
      Result (15 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem cell18 : ∀ a b c d e f g : Fin 2,
    Gate (18 : Fin 19) a b c d e f g →
      Result (18 : Fin 19) a b c d e f g := by
  unfold Gate Result Ports LaterPorts
  decide +kernel

theorem certificate (w : Fin 19) (a b c d e f g : Fin 2)
    (h : Gate w a b c d e f g) : Result w a b c d e f g := by
  have hw : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 ∨ w.val=14 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by omega
  rcases hw with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have eq : w=(0 : Fin 19) := Fin.ext h0
    subst w
    exact cell0 a b c d e f g h
  · have eq : w=(1 : Fin 19) := Fin.ext h1
    subst w
    exact cell1 a b c d e f g h
  · have eq : w=(2 : Fin 19) := Fin.ext h2
    subst w
    exact cell2 a b c d e f g h
  · have eq : w=(3 : Fin 19) := Fin.ext h3
    subst w
    exact cell3 a b c d e f g h
  · have eq : w=(4 : Fin 19) := Fin.ext h4
    subst w
    exact cell4 a b c d e f g h
  · have eq : w=(5 : Fin 19) := Fin.ext h5
    subst w
    exact cell5 a b c d e f g h
  · have eq : w=(6 : Fin 19) := Fin.ext h6
    subst w
    exact cell6 a b c d e f g h
  · have eq : w=(7 : Fin 19) := Fin.ext h7
    subst w
    exact False.elim (selected_excluded (7 : Fin 19) a b c d e f g (by decide) h)
  · have eq : w=(8 : Fin 19) := Fin.ext h8
    subst w
    exact False.elim (selected_excluded (8 : Fin 19) a b c d e f g (by decide) h)
  · have eq : w=(9 : Fin 19) := Fin.ext h9
    subst w
    exact cell9 a b c d e f g h
  · have eq : w=(10 : Fin 19) := Fin.ext h10
    subst w
    exact cell10 a b c d e f g h
  · have eq : w=(11 : Fin 19) := Fin.ext h11
    subst w
    exact cell11 a b c d e f g h
  · have eq : w=(12 : Fin 19) := Fin.ext h12
    subst w
    exact cell12 a b c d e f g h
  · have eq : w=(13 : Fin 19) := Fin.ext h13
    subst w
    exact cell13 a b c d e f g h
  · have eq : w=(14 : Fin 19) := Fin.ext h14
    subst w
    exact cell14 a b c d e f g h
  · have eq : w=(15 : Fin 19) := Fin.ext h15
    subst w
    exact cell15 a b c d e f g h
  · have eq : w=(16 : Fin 19) := Fin.ext h16
    subst w
    exact False.elim (selected_excluded (16 : Fin 19) a b c d e f g (by decide) h)
  · have eq : w=(17 : Fin 19) := Fin.ext h17
    subst w
    exact False.elim (selected_excluded (17 : Fin 19) a b c d e f g (by decide) h)
  · have eq : w=(18 : Fin 19) := Fin.ext h18
    subst w
    exact cell18 a b c d e f g h

#print axioms certificate
end W20ScalarT240.Terminal73FifteenFourthPorts
