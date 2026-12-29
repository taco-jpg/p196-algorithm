import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoJointAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,10,5,6,7,6,4,10,z.val] a.val).take 9
def row55 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 z a) b.val).take 9

def Early (z : Fin 19) (a b c : Fin 2) : Prop :=
  row54 z a=[5,1,11,12,14,12,9,0,(row54 z a).getD 8 0] ∧
  row55 z a b=[7,6,3,5,8,8,2,10,(row55 z a b).getD 8 0] ∧
  z.val∈[4,8,9] ∧
  (((row55 z a b).getD 8 0=9 ∧ c.val=1) ∨
    (row55 z a b).getD 8 0=10)

theorem early_profile : ∀ (z : Fin 19) (a b c : Fin 2),
    (z.val+a.val)/10=0 →
    ((row55 z a b).getD 8 0+c.val)/10=1 →
    Early z a b c := by
  unfold Early
  decide +kernel

def row56 (v : Fin 19) (c : Fin 2) : List Nat :=
  (step 55 [7,6,3,5,8,8,2,10,v.val] c.val).take 9
def row57 (v : Fin 19) (c d : Fin 2) : List Nat :=
  (step 56 (row56 v c) d.val).take 8
def row58 (v : Fin 19) (c d e : Fin 2) : List Nat :=
  (step 57 (row57 v c d) e.val).take 8
def row59 (v : Fin 19) (c d e f : Fin 2) : List Nat :=
  (step 58 (row58 v c d e) f.val).take 8
def row60 (v : Fin 19) (c d e f g : Fin 2) : List Nat :=
  (step 59 (row59 v c d e f) g.val).take 8
def row61 (v : Fin 19) (c d e f g h : Fin 2) : List Nat :=
  (step 60 (row60 v c d e f g) h.val).take 7

def LateGate (v : Fin 19) (c d e f g h : Fin 2) : Prop :=
  (v.val+c.val)/10=1 ∧
  ((row59 v c d e f).getD 7 0+g.val)/10=0 ∧
  ((row60 v c d e f g).getD 7 0+h.val)/10=1

def Late (v : Fin 19) (c d e f g h : Fin 2) : Prop :=
  ((v.val=9 ∧ c.val=1) ∨ (v.val=10 ∧ c.val=0)) ∧
  row56 v c=[14,12,6,10,16,16,5,1,(row56 v c).getD 8 0] ∧
  row57 v c d=[8,9,7,8,14,12,6,(row57 v c d).getD 7 0] ∧
  row58 v c d e=[16,18,14,17,9,5,13,(row58 v c d e).getD 7 0] ∧
  row59 v c d e f=[15,16,14,13,7,15,9,(row59 v c d e f).getD 7 0] ∧
  row60 v c d e f g=[11,14,10,7,16,10,9,(row60 v c d e f g).getD 7 0] ∧
  row61 v c d e f g h=[7,6,8,14,8,1,(row61 v c d e f g h).getD 6 0] ∧
  (row61 v c d e f g h).getD 6 0∈[0,4,5,6,7,8,9]

private theorem late_nine : ∀ c d e f g h : Fin 2,
    LateGate 9 c d e f g h → Late 9 c d e f g h := by
  unfold LateGate Late
  decide +kernel

private theorem late_ten : ∀ c d e f g h : Fin 2,
    LateGate 10 c d e f g h → Late 10 c d e f g h := by
  unfold LateGate Late
  decide +kernel

theorem late_profile (v : Fin 19) (c d e f g h : Fin 2)
    (hv : v.val=9 ∨ v.val=10) (gate : LateGate v c d e f g h) :
    Late v c d e f g h := by
  rcases hv with hv | hv
  · have equal : v=(9 : Fin 19) := Fin.ext hv
    subst v
    exact late_nine c d e f g h gate
  · have equal : v=(10 : Fin 19) := Fin.ext hv
    subst v
    exact late_ten c d e f g h gate

theorem physical_nine (base v c : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (selected : (v=9 ∧ c=1) ∨ (v=10 ∧ c=0))
    (tail : v=scalar (base+55))
    (exit : c=scalarCarry (base+55)) : False := by
  rcases hb with rfl | rfl | rfl
  · have digit : scalar (0+55)=16 := by decide
    rw [digit] at tail
    rcases selected with h | h <;> omega
  · have carry : scalarCarry (80+55)=1 := by decide
    have digit : scalar (80+55)=10 := by decide
    rw [carry] at exit
    rw [digit] at tail
    rcases selected with h | h <;> omega
  · have digit : scalar (160+55)=4 := by decide
    rw [digit] at tail
    rcases selected with h | h <;> omega

theorem source_ninth_values (z : Nat)
    (early : z∈[4,8,9]) (lower : 7≤z) : z=8 ∨ z=9 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at early
  omega

#print axioms early_profile
#print axioms late_profile
#print axioms physical_nine
#print axioms source_ninth_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinth
