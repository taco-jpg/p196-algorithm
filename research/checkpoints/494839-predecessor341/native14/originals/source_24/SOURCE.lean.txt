import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal17ReturnSevenFourteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def input22 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,z.val] a.val).take 9
def input23 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (input22 z a) b.val).take 9
def input24 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (input23 z a b) c.val).take 9
def input25 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (input24 z a b c) d.val).take 8

private def InputGate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  (input25 z a b c d).getD 5 0=7 →
  (input25 z a b c d).getD 6 0=14 →
  input25 z a b c d=[8,12,10,1,1,7,14,17]

private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (InputGate z a b c d) := by
  unfold InputGate
  infer_instance

private theorem input_00 : ∀ a b c d : Fin 2, InputGate 0 a b c d := by
  decide +kernel

private theorem input_01 : ∀ a b c d : Fin 2, InputGate 1 a b c d := by
  decide +kernel

private theorem input_02 : ∀ a b c d : Fin 2, InputGate 2 a b c d := by
  decide +kernel

private theorem input_03 : ∀ a b c d : Fin 2, InputGate 3 a b c d := by
  decide +kernel

private theorem input_04 : ∀ a b c d : Fin 2, InputGate 4 a b c d := by
  decide +kernel

private theorem input_05 : ∀ a b c d : Fin 2, InputGate 5 a b c d := by
  decide +kernel

private theorem input_06 : ∀ a b c d : Fin 2, InputGate 6 a b c d := by
  decide +kernel

private theorem input_07 : ∀ a b c d : Fin 2, InputGate 7 a b c d := by
  decide +kernel

private theorem input_08 : ∀ a b c d : Fin 2, InputGate 8 a b c d := by
  decide +kernel

private theorem input_09 : ∀ a b c d : Fin 2, InputGate 9 a b c d := by
  decide +kernel

private theorem input_10 : ∀ a b c d : Fin 2, InputGate 10 a b c d := by
  decide +kernel

private theorem input_11 : ∀ a b c d : Fin 2, InputGate 11 a b c d := by
  decide +kernel

private theorem input_12 : ∀ a b c d : Fin 2, InputGate 12 a b c d := by
  decide +kernel

private theorem input_13 : ∀ a b c d : Fin 2, InputGate 13 a b c d := by
  decide +kernel

private theorem input_14 : ∀ a b c d : Fin 2, InputGate 14 a b c d := by
  decide +kernel

private theorem input_15 : ∀ a b c d : Fin 2, InputGate 15 a b c d := by
  decide +kernel

private theorem input_16 : ∀ a b c d : Fin 2, InputGate 16 a b c d := by
  decide +kernel

private theorem input_17 : ∀ a b c d : Fin 2, InputGate 17 a b c d := by
  decide +kernel

private theorem input_18 : ∀ a b c d : Fin 2, InputGate 18 a b c d := by
  decide +kernel

private theorem values19 : ∀ z : Fin 19,
    z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by
  decide +kernel

theorem input_certificate (z : Fin 19) (a b c d : Fin 2)
    (gate : (z.val+a.val)/10=1)
    (six : (input25 z a b c d).getD 5 0=7)
    (seven : (input25 z a b c d).getD 6 0=14) :
    input25 z a b c d=[8,12,10,1,1,7,14,17] := by
  rcases values19 z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact input_00 a b c d gate six seven
  · exact input_01 a b c d gate six seven
  · exact input_02 a b c d gate six seven
  · exact input_03 a b c d gate six seven
  · exact input_04 a b c d gate six seven
  · exact input_05 a b c d gate six seven
  · exact input_06 a b c d gate six seven
  · exact input_07 a b c d gate six seven
  · exact input_08 a b c d gate six seven
  · exact input_09 a b c d gate six seven
  · exact input_10 a b c d gate six seven
  · exact input_11 a b c d gate six seven
  · exact input_12 a b c d gate six seven
  · exact input_13 a b c d gate six seven
  · exact input_14 a b c d gate six seven
  · exact input_15 a b c d gate six seven
  · exact input_16 a b c d gate six seven
  · exact input_17 a b c d gate six seven
  · exact input_18 a b c d gate six seven

def row26 (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,14,17] a.val).take 8
def row27 (a b : Fin 2) : List Nat :=
  (step 26 (row26 a) b.val).take 8
def row28 (a b c : Fin 2) : List Nat :=
  (step 27 (row27 a b) c.val).take 8
def row29 (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 a b c) d.val).take 7
def row30 (a b c d e : Fin 2) : List Nat :=
  (step 29 (row29 a b c d) e.val).take 7
def row31 (a b c d e f : Fin 2) : List Nat :=
  (step 30 (row30 a b c d e) f.val).take 7
def row32 (a b c d e f g : Fin 2) : List Nat :=
  (step 31 (row31 a b c d e f) g.val).take 7
def row33 (a b c d e f g h : Fin 2) : List Nat :=
  (step 32 (row32 a b c d e f g) h.val).take 6

def TailProfile (e : Nat) (q33 : List Nat) : Prop :=
  (e=0 ∧ q33=[10,1,2,11,9,0]) ∨
  (e=1 ∧ (q33=[10,1,2,11,9,3] ∨ q33=[10,1,2,11,9,4]))

private def TailGate (a b c d e f g h : Fin 2) : Prop :=
  ((row31 a b c d e f).getD 6 0+g.val)/10+
    ((row29 a b c d).getD 6 0+e.val)/10=1 →
  (row33 a b c d e f g h).getD 4 0=9 →
  TailProfile (((row29 a b c d).getD 6 0+e.val)/10) (row33 a b c d e f g h)

private noncomputable instance (a b c d e f g h : Fin 2) :
    Decidable (TailGate a b c d e f g h) := by
  unfold TailGate TailProfile
  infer_instance

private theorem tail_0000 : ∀ e f g h : Fin 2, TailGate 0 0 0 0 e f g h := by
  decide +kernel

private theorem tail_0001 : ∀ e f g h : Fin 2, TailGate 0 0 0 1 e f g h := by
  decide +kernel

private theorem tail_0010 : ∀ e f g h : Fin 2, TailGate 0 0 1 0 e f g h := by
  decide +kernel

private theorem tail_0011 : ∀ e f g h : Fin 2, TailGate 0 0 1 1 e f g h := by
  decide +kernel

private theorem tail_0100 : ∀ e f g h : Fin 2, TailGate 0 1 0 0 e f g h := by
  decide +kernel

private theorem tail_0101 : ∀ e f g h : Fin 2, TailGate 0 1 0 1 e f g h := by
  decide +kernel

private theorem tail_0110 : ∀ e f g h : Fin 2, TailGate 0 1 1 0 e f g h := by
  decide +kernel

private theorem tail_0111 : ∀ e f g h : Fin 2, TailGate 0 1 1 1 e f g h := by
  decide +kernel

private theorem tail_1000 : ∀ e f g h : Fin 2, TailGate 1 0 0 0 e f g h := by
  decide +kernel

private theorem tail_1001 : ∀ e f g h : Fin 2, TailGate 1 0 0 1 e f g h := by
  decide +kernel

private theorem tail_1010 : ∀ e f g h : Fin 2, TailGate 1 0 1 0 e f g h := by
  decide +kernel

private theorem tail_1011 : ∀ e f g h : Fin 2, TailGate 1 0 1 1 e f g h := by
  decide +kernel

private theorem tail_1100 : ∀ e f g h : Fin 2, TailGate 1 1 0 0 e f g h := by
  decide +kernel

private theorem tail_1101 : ∀ e f g h : Fin 2, TailGate 1 1 0 1 e f g h := by
  decide +kernel

private theorem tail_1110 : ∀ e f g h : Fin 2, TailGate 1 1 1 0 e f g h := by
  decide +kernel

private theorem tail_1111 : ∀ e f g h : Fin 2, TailGate 1 1 1 1 e f g h := by
  decide +kernel

private theorem bits2 : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

theorem tail_certificate (a b c d e f g h : Fin 2)
    (complement : ((row31 a b c d e f).getD 6 0+g.val)/10+
      ((row29 a b c d).getD 6 0+e.val)/10=1)
    (nine : (row33 a b c d e f g h).getD 4 0=9) :
    TailProfile (((row29 a b c d).getD 6 0+e.val)/10) (row33 a b c d e f g h) := by
  rcases bits2 a with rfl | rfl <;>
    rcases bits2 b with rfl | rfl <;>
    rcases bits2 c with rfl | rfl <;>
    rcases bits2 d with rfl | rfl
  · exact tail_0000 e f g h complement nine
  · exact tail_0001 e f g h complement nine
  · exact tail_0010 e f g h complement nine
  · exact tail_0011 e f g h complement nine
  · exact tail_0100 e f g h complement nine
  · exact tail_0101 e f g h complement nine
  · exact tail_0110 e f g h complement nine
  · exact tail_0111 e f g h complement nine
  · exact tail_1000 e f g h complement nine
  · exact tail_1001 e f g h complement nine
  · exact tail_1010 e f g h complement nine
  · exact tail_1011 e f g h complement nine
  · exact tail_1100 e f g h complement nine
  · exact tail_1101 e f g h complement nine
  · exact tail_1110 e f g h complement nine
  · exact tail_1111 e f g h complement nine

private theorem small_rows_closed : ∀ x : Fin 4, ∀ a : Fin 2,
    (step 33 [10,1,2,11,9,x.val] a.val).take 6=[1,3,5,2,9,2*x.val+1+a.val] := by
  decide +kernel

theorem small_rows (x : Fin 4) (a : Fin 2) :
    (step 33 [10,1,2,11,9,x.val] a.val).take 6=[1,3,5,2,9,2*x.val+1+a.val] :=
  small_rows_closed x a

theorem small_quotient (x : Fin 4) (a b : Fin 2) :
    (2*x.val+1+a.val+b.val)/10=0 := by
  have hx := x.isLt
  have ha := a.isLt
  have hb := b.isLt
  omega

#print axioms input_certificate
#print axioms tail_certificate
#print axioms small_rows
#print axioms small_quotient
end W20ScalarT240.Terminal17ReturnSevenFourteen
