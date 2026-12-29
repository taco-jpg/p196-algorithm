import P196.W20ScalarT240.Terminal13NineReturnTwoAlgebra
import P196.W20ScalarT240.Terminal33TripleFutureAlgebra
import P196.W20ScalarT240.Terminal37TripleFutureAlgebra

namespace W20ScalarT240.Terminal25TwoEightClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem pair_three (u v : Nat) (h : 1+4*u+2*v=3) : u=0 ∧ v=1 := by omega

def CutProfile (x a : Nat) : Prop :=
  (x=2 ∧ a=0) ∨ (x=3 ∧ a=0) ∨ (x=4 ∧ a=1) ∨
  (x=6 ∧ a=1) ∨ (x=7 ∧ a=1) ∨ (x=9 ∧ a=0)

private noncomputable instance (x a : Nat) : Decidable (CutProfile x a) := by
  unfold CutProfile
  infer_instance

theorem tail_cut_profile (u v x a c h : Nat) (q35 q36 q37 : List Nat)
    (hp : 1+4*u+2*v=3)
    (p : Terminal33TripleFuture.TailProfile u v x a c h q35 q36 q37) :
    CutProfile x a := by
  obtain ⟨rfl,rfl⟩ := pair_three u v hp
  rcases p with p | p | p | p | p | p
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · rcases p.2.2.2.1 with t | t
    · exact Or.inl t
    · exact Or.inr (Or.inr (Or.inr (Or.inl t)))
  · rcases p.2.2.2.1 with t | t
    · exact Or.inr (Or.inl t)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl t))))
  · rcases p.2.2.2.2.1 with t | t
    · exact Or.inr (Or.inr (Or.inl t))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr t))))

theorem six_ports (u v a c h : Nat) (q35 q36 q37 : List Nat)
    (hp : 1+4*u+2*v=3)
    (p : Terminal33TripleFuture.TailProfile u v 6 a c h q35 q36 q37) :
    a=1 ∧ c=1 ∧ h=0 := by
  obtain ⟨rfl,rfl⟩ := pair_three u v hp
  rcases p with p | p | p | p | p | p
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · rcases p.2.2.2.1 with t | t
    · have impossible : (6:Nat)=2 := t.1
      cases impossible
    · exact ⟨t.2,p.2.1,p.2.2.1⟩
  · rcases p.2.2.2.1 with t | t
    · have impossible : (6:Nat)=3 := t.1
      cases impossible
    · have impossible : (6:Nat)=7 := t.1
      cases impossible
  · rcases p.2.2.2.2.1 with t | t
    · have impossible : (6:Nat)=4 := t.1
      cases impossible
    · have impossible : (6:Nat)=9 := t.1
      cases impossible

def four34 (a : Fin 2) : List Nat := (step 33 [10,3,6,13] a.val).take 4
def four35 (a b : Fin 2) : List Nat := (step 34 (four34 a) b.val).take 4
def four36 (a b c : Fin 2) : List Nat := (step 35 (four35 a b) c.val).take 4
def three37 (a b c d : Fin 2) : List Nat := (step 36 (four36 a b c) d.val).take 3

theorem high_thirteen_small : ∀ b c d : Fin 2,
    (three37 1 b c d).getD 2 0=6+c.val := by
  decide +kernel

theorem six_seven_not_cover (c : Nat) (hc : c≤1) :
    ¬Terminal37TripleFuture.ThirdCover 0 (6+c) := by
  intro p
  unfold Terminal37TripleFuture.ThirdCover at p
  omega

def five30 (a : Fin 2) : List Nat := (step 29 [17,11,12,14,9] a.val).take 5
def five31 (a b : Fin 2) : List Nat := (step 30 (five30 a) b.val).take 5
def five32 (a b c : Fin 2) : List Nat := (step 31 (five31 a b) c.val).take 5
def four33 (a b c d : Fin 2) : List Nat := (step 32 (five32 a b c) d.val).take 4

theorem middle_nine_pair : ∀ a b c d : Fin 2,
    ((five31 a b).getD 3 0+((five31 a b).getD 4 0+c.val)/10)/10=1 →
    (four33 a b c d).take 2=[10,3] := by
  decide +kernel

theorem middle_nine_excluded : ∀ a b c d e : Fin 2,
    ((five31 a b).getD 3 0+((five31 a b).getD 4 0+c.val)/10)/10=1 →
    CutProfile ((four33 a b c d).getD 2 0)
      (((four33 a b c d).getD 3 0+e.val)/10) → False := by
  decide +kernel

theorem eight_mode (m g : Fin 2) (h : 7+2*m.val+g.val=8) :
    m.val=0 ∧ g.val=1 := by omega

theorem mode_zero_range : ∀ a c d : Fin 2,
    (Terminal13NineReturnTwo.mode a c).val=0 →
    11≤Terminal13NineReturnTwo.eighth21 a c d ∧
    Terminal13NineReturnTwo.eighth21 a c d≤13 := by
  decide +kernel

def eight22 (n : Fin 3) (j : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,10,11+n.val] j.val).take 8
def eight23 (n : Fin 3) (j b : Fin 2) : List Nat :=
  (step 22 (eight22 n j) b.val).take 8
def eight24 (n : Fin 3) (j b c : Fin 2) : List Nat :=
  (step 23 (eight23 n j b) c.val).take 8
def seven25 (n : Fin 3) (j b c d : Fin 2) : List Nat :=
  (step 24 (eight24 n j b c) d.val).take 7

theorem incoming_eight : ∀ n : Fin 3, ∀ j b c d : Fin 2,
    ((eight23 n j b).getD 7 0+c.val)/10=1 →
    5≤(seven25 n j b c d).getD 6 0 ∧
    (seven25 n j b c d).getD 6 0≤7 ∧
    seven25 n j b c d=[8,12,10,1,2,8,(seven25 n j b c d).getD 6 0] ∧
    ((seven25 n j b c d).getD 6 0=5 →
      d.val=0 ∧ eight24 n j b c=[14,3,18,10,9,11,15,9]) := by
  decide +kernel

def seven26 (r : Fin 3) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,2,8,5+r.val] a.val).take 7
def seven27 (r : Fin 3) (a b : Fin 2) : List Nat :=
  (step 26 (seven26 r a) b.val).take 7
def seven28 (r : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 27 (seven27 r a b) c.val).take 7
def six29 (r : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 28 (seven28 r a b c) d.val).take 6

theorem return_choice : ∀ r : Fin 3, ∀ a b c d : Fin 2,
    ((six29 r a b c d).take 5=[17,11,12,14,8] ∨
      (six29 r a b c d).take 5=[17,11,12,14,9]) ∧
    ((six29 r a b c d).take 5=[17,11,12,14,8] → r.val=0) := by
  decide +kernel

theorem return_one : ∀ b c d : Fin 2,
    (six29 0 1 b c d).take 5=[17,11,12,14,8] →
    c.val=0 ∧ seven28 0 1 b c=[9,7,13,8,15,2,9] ∧
      six29 0 1 b c d=[17,11,12,14,8,11+d.val] := by
  decide +kernel

def end30 (d e : Fin 2) : List Nat :=
  (step 29 [17,11,12,14,8,11+d.val] e.val).take 6
def end31 (d e f : Fin 2) : List Nat := (step 30 (end30 d e) f.val).take 6
def end32 (d e f g : Fin 2) : List Nat := (step 31 (end31 d e f) g.val).take 6
def end33 (d e f g h : Fin 2) : List Nat := (step 32 (end32 d e f g) h.val).take 5

theorem end_prefix : ∀ d e f g h : Fin 2,
    ¬(d.val=1 ∧ e.val=1) →
    (end33 d e f g h).take 4=[10,3,6,13] ∧
    11≤(end33 d e f g h).getD 4 0 := by
  decide +kernel

theorem large_cut_one (x a h : Nat) (hx : 11≤x) (hh : h≤1)
    (he : h=(x+a)/10) : h=1 := by omega

theorem low24 (l : Nat) (hl : l≤1) :
    (norm [14,3,18,10,9,11,15,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low28 (l : Nat) (hl : l≤1) :
    (norm [9,7,13,8,15,2,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

#print axioms tail_cut_profile
#print axioms six_ports
#print axioms high_thirteen_small
#print axioms six_seven_not_cover
#print axioms middle_nine_pair
#print axioms middle_nine_excluded
#print axioms eight_mode
#print axioms mode_zero_range
#print axioms incoming_eight
#print axioms return_choice
#print axioms return_one
#print axioms end_prefix
#print axioms large_cut_one
#print axioms low24
#print axioms low28
end W20ScalarT240.Terminal25TwoEightClosed
