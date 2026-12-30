import P196.W20ScalarT240.Terminal69OneTwoTwoAlgebra

namespace W20ScalarT240.Terminal69OneTwoSmallPositive
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (x : Fin 11) (a : Fin 2) : List Nat :=
  (step 69 [12,10,1,2,x.val] a.val).take 5
def row71 (x : Fin 11) (a b : Fin 2) : List Nat :=
  (step 70 (row70 x a) b.val).take 5
def row72 (x : Fin 11) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 x a b) c.val).take 5
def row73 (x : Fin 11) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 x a b c) d.val).take 4

def Ports (z w : Nat) : Prop :=
  (z=13 ∧ w∈[6,7,8,9,10,11,12,13,14]) ∨
  (z=15 ∧ w∈[8,9,10,11])

def Result (x : Fin 11) (a b c d : Fin 2) : Prop :=
  Ports ((row73 x a b c d).getD 2 0) ((row73 x a b c d).getD 3 0)

private theorem two_reused (a b c d : Fin 2)
    (h : (row73 2 a b c d).getD 2 0∈[13,15]) : Result 2 a b c d := by
  have no14 : (Terminal69OneTwoTwo.row73 a b c d).getD 2 0≠14 := by
    intro bad
    change (Terminal69OneTwoTwo.row73 a b c d).getD 2 0∈[13,15] at h
    rw [bad] at h
    exact (by decide : ¬((14 : Nat)∈[13,15])) h
  have old := Terminal69OneTwoTwo.certificate a b c d no14
  change Ports ((Terminal69OneTwoTwo.row73 a b c d).getD 2 0)
    ((Terminal69OneTwoTwo.row73 a b c d).getD 3 0)
  rw [old.2.2.2.2]
  left
  constructor
  · rfl
  · change 12+2*a.val+c.val∈[6,7,8,9,10,11,12,13,14]
    have sum := old.1
    have ha : a.val≤1 := Nat.le_of_lt_succ a.isLt
    have hc : c.val≤1 := Nat.le_of_lt_succ c.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem cell1 : ∀ a b c d : Fin 2,
    (row73 1 a b c d).getD 2 0∈[13,15] → Result 1 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell3 : ∀ a b c d : Fin 2,
    (row73 3 a b c d).getD 2 0∈[13,15] → Result 3 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell4 : ∀ a b c d : Fin 2,
    (row73 4 a b c d).getD 2 0∈[13,15] → Result 4 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell5 : ∀ a b c d : Fin 2,
    (row73 5 a b c d).getD 2 0∈[13,15] → Result 5 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell6 : ∀ a b c d : Fin 2,
    (row73 6 a b c d).getD 2 0∈[13,15] → Result 6 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell7 : ∀ a b c d : Fin 2,
    (row73 7 a b c d).getD 2 0∈[13,15] → Result 7 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell8 : ∀ a b c d : Fin 2,
    (row73 8 a b c d).getD 2 0∈[13,15] → Result 8 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell9 : ∀ a b c d : Fin 2,
    (row73 9 a b c d).getD 2 0∈[13,15] → Result 9 a b c d := by
  unfold Result Ports
  decide +kernel

private theorem cell10 : ∀ a b c d : Fin 2,
    (row73 10 a b c d).getD 2 0∈[13,15] → Result 10 a b c d := by
  unfold Result Ports
  decide +kernel

theorem certificate (x : Fin 11) (a b c d : Fin 2)
    (hx : 1≤x.val) (h : (row73 x a b c d).getD 2 0∈[13,15]) :
    Result x a b c d := by
  have cases : x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 := by omega
  rcases cases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · have eq : x=(1 : Fin 11) := Fin.ext h1
    subst x
    exact cell1 a b c d h
  · have eq : x=(2 : Fin 11) := Fin.ext h2
    subst x
    exact two_reused a b c d h
  · have eq : x=(3 : Fin 11) := Fin.ext h3
    subst x
    exact cell3 a b c d h
  · have eq : x=(4 : Fin 11) := Fin.ext h4
    subst x
    exact cell4 a b c d h
  · have eq : x=(5 : Fin 11) := Fin.ext h5
    subst x
    exact cell5 a b c d h
  · have eq : x=(6 : Fin 11) := Fin.ext h6
    subst x
    exact cell6 a b c d h
  · have eq : x=(7 : Fin 11) := Fin.ext h7
    subst x
    exact cell7 a b c d h
  · have eq : x=(8 : Fin 11) := Fin.ext h8
    subst x
    exact cell8 a b c d h
  · have eq : x=(9 : Fin 11) := Fin.ext h9
    subst x
    exact cell9 a b c d h
  · have eq : x=(10 : Fin 11) := Fin.ext h10
    subst x
    exact cell10 a b c d h

#print axioms certificate
end W20ScalarT240.Terminal69OneTwoSmallPositive
