import P196.W20ScalarT240.Terminal25TwoSixthAlgebra
import P196.W20ScalarT240.Terminal13NineReturnTwoAlgebra
import P196.W20ScalarT240.Terminal33TripleFutureAlgebra

namespace W20ScalarT240.Terminal25TwoNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem pair_three (u v : Nat) (h : 1+4*u+2*v=3) : u=0 ∧ v=1 := by omega

theorem three_tail_ports (u v a c h : Nat) (q35 q36 q37 : List Nat)
    (hp : 1+4*u+2*v=3)
    (p : Terminal33TripleFuture.TailProfile u v 3 a c h q35 q36 q37) :
    a=0 ∧ h=1 := by
  obtain ⟨rfl,rfl⟩ := pair_three u v hp
  rcases p with p | p | p | p | p | p
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · rcases p.2.2.2.1 with t | t
    · have impossible : (3:Nat)=2 := t.1
      cases impossible
    · have impossible : (3:Nat)=6 := t.1
      cases impossible
  · rcases p.2.2.2.1 with t | t
    · exact ⟨t.2,p.2.2.1⟩
    · have impossible : (3:Nat)=7 := t.1
      cases impossible
  · rcases p.2.2.2.2.1 with t | t
    · have impossible : (3:Nat)=4 := t.1
      cases impossible
    · have impossible : (3:Nat)=9 := t.1
      cases impossible

def four34 (i a : Fin 2) : List Nat :=
  (step 33 [10,3,3,8+i.val] a.val).take 4
def four35 (i a b : Fin 2) : List Nat := (step 34 (four34 i a) b.val).take 4
def four36 (i a b c : Fin 2) : List Nat := (step 35 (four35 i a b) c.val).take 4
def three37 (i a b c d : Fin 2) : List Nat := (step 36 (four36 i a b c) d.val).take 3

theorem four_excluded : ∀ i a b c d : Fin 2,
    (8+i.val+a.val)/10=0 → (three37 i a b c d).getD 2 0≠13 := by
  decide +kernel

def six30 (r : Fin 4) (a : Fin 2) : List Nat :=
  (step 29 [17,11,12,16,9,2+r.val] a.val).take 6
def six31 (r : Fin 4) (a b : Fin 2) : List Nat := (step 30 (six30 r a) b.val).take 6
def six32 (r : Fin 4) (a b c : Fin 2) : List Nat := (step 31 (six31 r a b) c.val).take 6
def five33 (r : Fin 4) (a b c d : Fin 2) : List Nat := (step 32 (six32 r a b c) d.val).take 5

theorem middle_three : ∀ r : Fin 4, ∀ a b c d : Fin 2,
    (five33 r a b c d).take 3=[10,3,3] := by
  decide +kernel

theorem middle_fourth : ∀ r : Fin 4, ∀ a b c d e : Fin 2,
    ((five33 r a b c d).getD 3 0+((five33 r a b c d).getD 4 0+e.val)/10)/10=0 →
    (five33 r a b c d).take 4=[10,3,3,8] ∨
    (five33 r a b c d).take 4=[10,3,3,9] := by
  decide +kernel

theorem nine_mode (m g : Fin 2) (h : 7+2*m.val+g.val=9) :
    m.val=1 ∧ g.val=0 := by omega

theorem mode_one_eighth : ∀ a c d : Fin 2,
    (Terminal13NineReturnTwo.mode a c).val=1 →
    Terminal13NineReturnTwo.eighth21 a c d=4 := by
  decide +kernel

def eight22 (j : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,11,4] j.val).take 8
def eight23 (j b : Fin 2) : List Nat := (step 22 (eight22 j) b.val).take 8
def eight24 (j b c : Fin 2) : List Nat := (step 23 (eight23 j b) c.val).take 8
def seven25 (j b c d : Fin 2) : List Nat := (step 24 (eight24 j b c) d.val).take 7

theorem incoming_nine : ∀ j b c d h : Fin 2,
    ((eight23 j b).getD 7 0+c.val)/10=0 →
    ((seven25 j b c d).getD 6 0+h.val)/10=1 →
    j.val=1 ∧ c.val=0 ∧ seven25 j b c d=[8,12,10,1,2,9,15] := by
  decide +kernel

def seven26 (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,2,9,15] a.val).take 7
def seven27 (a b : Fin 2) : List Nat := (step 26 (seven26 a) b.val).take 7
def seven28 (a b c : Fin 2) : List Nat := (step 27 (seven27 a b) c.val).take 7
def six29 (a b c d : Fin 2) : List Nat := (step 28 (seven28 a b c) d.val).take 6

theorem return_rows : ∀ a b c d : Fin 2,
    seven26 a=[17,5,1,3,5,9,10+a.val] ∧
    seven27 a b=[14,13,6,4,8,15,a.val] ∧
    seven28 a b c=[9,7,13,8,17,10,1+2*a.val+c.val] ∧
    six29 a b c d=[17,11,12,16,9,2+2*a.val+c.val] := by
  decide +kernel

def Remaining (z a k : Nat) : Prop :=
  (z=7 ∧ (k=13 ∨ k=14)) ∨ (z=8 ∧ a=0 ∧ k=14)

theorem remove_nine (z a k : Nat)
    (p : Terminal25TwoSixth.Selected z a k) (hn : z≠9) : Remaining z a k := by
  rcases p with p | p | p
  · exact Or.inl p
  · exact Or.inr p
  · exact False.elim (hn p.1)

#print axioms three_tail_ports
#print axioms four_excluded
#print axioms middle_three
#print axioms middle_fourth
#print axioms nine_mode
#print axioms mode_one_eighth
#print axioms incoming_nine
#print axioms return_rows
#print axioms remove_nine
end W20ScalarT240.Terminal25TwoNineClosed
