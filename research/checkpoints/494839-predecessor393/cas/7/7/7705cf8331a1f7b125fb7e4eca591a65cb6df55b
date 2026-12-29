import P196.W20ScalarT240.Terminal25TwoEightClosedAlgebra

namespace W20ScalarT240.Terminal25TwoSevenBridge
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def six34 (p : Nat) (e : Fin 2) : List Nat :=
  (step 33 [10,3,6,p] e.val).take 4
def six35 (p : Nat) (e f : Fin 2) : List Nat :=
  (step 34 (six34 p e) f.val).take 4

theorem small_six_fourth : ∀ p : Fin 12, ∀ e f g : Fin 2,
    (p.val+e.val)/10=1 →
    ((six35 p.val e f).getD 3 0+g.val)/10=1 → False := by
  decide +kernel

def one34 (e : Fin 2) : List Nat := (step 33 [10,3,3,1] e.val).take 4
def one35 (e f : Fin 2) : List Nat := (step 34 (one34 e) f.val).take 4
def one36 (e f g : Fin 2) : List Nat := (step 35 (one35 e f) g.val).take 4
def one37 (e f g h : Fin 2) : List Nat := (step 36 (one36 e f g) h.val).take 3

theorem one_not_thirteen : ∀ e f g h : Fin 2,
    (one37 e f g h).getD 2 0≠13 := by
  decide +kernel

def high30 : List Nat := (step 29 [17,11,12,13,14] 1).take 5
def high31 (b : Fin 2) : List Nat := (step 30 high30 b.val).take 5
def high32 (b c : Fin 2) : List Nat := (step 31 (high31 b) c.val).take 5
def high33 (b c d : Fin 2) : List Nat := (step 32 (high32 b c) d.val).take 4

theorem high_pair : ∀ b c d : Fin 2, (high33 b c d).take 2=[10,3] := by
  decide +kernel

theorem high_selection : ∀ b c d e : Fin 2,
    Terminal25TwoEightClosed.CutProfile ((high33 b c d).getD 2 0)
      (((high33 b c d).getD 3 0+e.val)/10) →
    high33 b c d=[10,3,3,1] := by
  decide +kernel

def middle30 (n : Fin 3) (a : Fin 2) : List Nat :=
  (step 29 [17,11,12,14,5+n.val] a.val).take 5
def middle31 (n : Fin 3) (a b : Fin 2) : List Nat :=
  (step 30 (middle30 n a) b.val).take 5
def middle32 (n : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 31 (middle31 n a b) c.val).take 5
def middle33 (n : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 32 (middle32 n a b c) d.val).take 4

theorem middle_form : ∀ n : Fin 3, ∀ a b c d : Fin 2,
    middle33 n a b c d=[10,3,6,(middle33 n a b c d).getD 3 0] := by
  decide +kernel

theorem middle_selection : ∀ n : Fin 3, ∀ a b c d : Fin 2,
    12≤(middle33 n a b c d).getD 3 0 →
    n.val=1 ∧ a.val=0 ∧ c.val=1 ∧
    middle30 n a=[15,4,6,9,13] ∧
    middle31 n a b=[8,10,10,16,3] ∧
    middle32 n a b c=[18,1,2,13,8] ∧
    middle33 n a b c d=[10,3,6,12] := by
  decide +kernel

theorem seven_mode (m g : Fin 2) (h : 7+2*m.val+g.val=7) :
    m.val=0 ∧ g.val=0 := by omega

theorem incoming_seven : ∀ n : Fin 3, ∀ j b c d : Fin 2,
    ((Terminal25TwoEightClosed.eight23 n j b).getD 7 0+c.val)/10=0 →
    6≤(Terminal25TwoEightClosed.seven25 n j b c d).getD 6 0 ∧
    (Terminal25TwoEightClosed.seven25 n j b c d).getD 6 0≤14 ∧
    Terminal25TwoEightClosed.seven25 n j b c d=
      [8,12,10,1,2,7,(Terminal25TwoEightClosed.seven25 n j b c d).getD 6 0] := by
  decide +kernel

def row26 (r : Fin 9) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,2,7,6+r.val] a.val).take 7
def row27 (r : Fin 9) (a b : Fin 2) : List Nat :=
  (step 26 (row26 r a) b.val).take 7
def row28 (r : Fin 9) (a b c : Fin 2) : List Nat :=
  (step 27 (row27 r a b) c.val).take 7
def row29 (r : Fin 9) (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 r a b c) d.val).take 6

theorem return_choice : ∀ r : Fin 9, ∀ a b c d : Fin 2,
    ((row29 r a b c d).take 5=[17,11,12,13,14] ∧
      16≤(row29 r a b c d).getD 5 0) ∨
    (row29 r a b c d).take 5=[17,11,12,14,5] ∨
    (row29 r a b c d).take 5=[17,11,12,14,6] ∨
    (row29 r a b c d).take 5=[17,11,12,14,7] := by
  decide +kernel

theorem large_cut_one (x a h : Nat) (hx : 16≤x) (hh : h≤1)
    (he : h=(x+a)/10) : h=1 := by omega

#print axioms small_six_fourth
#print axioms one_not_thirteen
#print axioms high_pair
#print axioms high_selection
#print axioms middle_form
#print axioms middle_selection
#print axioms seven_mode
#print axioms incoming_seven
#print axioms return_choice
#print axioms large_cut_one
end W20ScalarT240.Terminal25TwoSevenBridge
