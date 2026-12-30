import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenElevenAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenElevenFuture
open Terminal76Boundary ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def early58 : List Nat :=
  (step 57 [8,9,5,17,16,11,9] 0).take 7
def early59 (b : Fin 2) : List Nat :=
  (step 58 early58 b.val).take 7
def early60 (b c : Fin 2) : List Nat :=
  (step 59 (early59 b) c.val).take 7
def early61 (b c d : Fin 2) : List Nat :=
  (step 60 (early60 b c) d.val).take 6

theorem early_rows : ∀ b c d : Fin 2,
    early58=[16,18,11,15,14,3,9] ∧
    early59 b=[15,16,11,8,11,8,12+b.val] ∧
    early60 b c=[11,14,3,18,2,18,4+2*b.val+c.val] ∧
    early61 b c d=[7,8,12,11,11,13+2*b.val+c.val] ∧
    (12+b.val+c.val)/10=1 ∧
    (4+2*b.val+c.val+d.val)/10=0 := by
  decide +kernel

theorem low57 (l : Nat) (hl : l≤1) :
    (norm [8,9,5,17,16,11,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low58 (l : Nat) (hl : l≤1) :
    (norm [16,18,11,15,14,3,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem early_correlated (b c d : Fin 2) (sum : b.val+c.val=1) :
    early61 b c d=[7,8,12,11,11,14+b.val] := by
  have value : 13+2*b.val+c.val=14+b.val := by omega
  rw [(early_rows b c d).2.2.2.1,value]

def late62 (i a : Fin 2) : List Nat :=
  (step 61 [7,8,12,11,11,14+i.val] a.val).take 6
def late63 (i a b : Fin 2) : List Nat :=
  (step 62 (late62 i a) b.val).take 6
def late64 (i a b c : Fin 2) : List Nat :=
  (step 63 (late63 i a b) c.val).take 6
def late65 (i a b c d : Fin 2) : List Nat :=
  (step 64 (late64 i a b c) d.val).take 5

def LateSelected (i a c x : Nat) : Prop :=
  (i=0 ∧ a=1 ∧ x=9+c) ∨
  (i=1 ∧ a=0 ∧ x=11+c) ∨
  (i=1 ∧ a=1 ∧ x=13+c)

private theorem late_checked : ∀ i a b c d : Fin 2,
    ((late63 i a b).getD 5 0+c.val)/10=0 →
    LateSelected i.val a.val c.val ((late65 i a b c d).getD 4 0) ∧
    (late62 i a).take 5=[15,17,5,4,4] ∧
    (late63 i a b).take 5=[7,14,13,9,8] ∧
    (late64 i a b c).take 5=[15,9,7,9,17] ∧
    (late65 i a b c d).take 4=[5,17,17,7] ∧
    ((late62 i a).getD 5 0+b.val)/10=1 ∧
    ((late64 i a b c).getD 5 0+d.val)/10=1 := by
  unfold LateSelected
  decide +kernel

theorem late_certificate (i a b c d : Fin 2)
    (middle : ((late63 i a b).getD 5 0+c.val)/10=0) :
    LateSelected i.val a.val c.val ((late65 i a b c d).getD 4 0) ∧
    (late62 i a).take 5=[15,17,5,4,4] ∧
    (late63 i a b).take 5=[7,14,13,9,8] ∧
    (late64 i a b c).take 5=[15,9,7,9,17] ∧
    (late65 i a b c d).take 4=[5,17,17,7] ∧
    ((late62 i a).getD 5 0+b.val)/10=1 ∧
    ((late64 i a b c).getD 5 0+d.val)/10=1 :=
  late_checked i a b c d middle

theorem fifth65_bounds (i a c x : Nat) (hc : c≤1)
    (selected : LateSelected i a c x) :
    9≤x ∧ x≤14 ∧ (i=0 → a=1 ∧ x≤10) := by
  rcases selected with first | second | third <;> omega

#print axioms early_rows
#print axioms low57
#print axioms low58
#print axioms early_correlated
#print axioms late_certificate
#print axioms fifth65_bounds
end W20ScalarT240.Terminal57FiveSeventeenSixteenElevenFuture
