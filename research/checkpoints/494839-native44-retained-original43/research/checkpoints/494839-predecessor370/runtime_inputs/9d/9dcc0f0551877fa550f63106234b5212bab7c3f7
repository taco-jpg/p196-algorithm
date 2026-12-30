import P196.W20ScalarT240.Terminal17FifteenEightTenAlgebra

namespace W20ScalarT240.Terminal21EightTenTail
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def six22 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,10,z.val] a.val).take 6
def six23 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (six22 z a) b.val).take 6
def six24 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (six23 z a b) c.val).take 6
def five25 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (six24 z a b c) d.val).take 5

def five26 (q : Fin 19) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,q.val] a.val).take 5
def five27 (q : Fin 19) (a b : Fin 2) : List Nat :=
  (step 26 (five26 q a) b.val).take 5
def five28 (q : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 27 (five27 q a b) c.val).take 5
def four29 (q : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 28 (five28 q a b c) d.val).take 4

def FifthPairs (q a : Nat) : Prop :=
  (q,a)∈[(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),
    (5,0),(5,1),(6,0),(6,1),(7,0),(7,1)]
def FifthValues (q : Nat) : Prop := q∈[0,1,2,3,5,6,7]

def HighSixthCases (z a b c d q : Nat) : Prop :=
  (z=6 ∧ a=0 ∧ ((c=0 ∧ d=1 ∧ q=0) ∨ (c=1 ∧ q=1))) ∨
  (z=6 ∧ a=1 ∧ q=2+c) ∨
  (z=7 ∧ a=0 ∧ c=1 ∧ q=5) ∨
  (z=7 ∧ a=1 ∧ q=6+c) ∨
  (z=8 ∧ a=1 ∧ c=0 ∧ d=1 ∧ q=0) ∨
  (z=9 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=1 ∧ q=0)

def FifthGate (q : Fin 19) (a b c d : Fin 2) : Prop :=
  (q.val+a.val)/10=0 →
  ((five27 q a b).getD 4 0+c.val)/10=0 →
  FifthPairs q.val a.val ∧ FifthValues q.val ∧
  (q.val=0 → 14≤(four29 q a b c d).getD 3 0 ∧
    (four29 q a b c d).getD 3 0≤18)

def TailGate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  ((six23 z a b).getD 5 0+c.val)/10=0 →
  ((six24 z a b c).getD 5 0+d.val)/10=1 →
  (five25 z a b c d).take 4=[8,12,10,1] ∧
  (6≤z.val → FifthValues ((five25 z a b c d).getD 4 0) →
    HighSixthCases z.val a.val b.val c.val d.val
      ((five25 z a b c d).getD 4 0))

def EarlyLowerGate (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (y.val+a.val)/10=1 →
  ((Terminal17FifteenEightNine.seven19 y a b).getD 6 0+c.val)/10=1 →
  5≤(Terminal17FifteenEightNine.six21 y a b c d).getD 5 0

set_option synthInstance.maxSize 4096 in
private noncomputable instance (q : Fin 19) (a b c d : Fin 2) :
    Decidable (FifthGate q a b c d) := by
  unfold FifthGate FifthPairs FifthValues
  infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (TailGate z a b c d) := by
  unfold TailGate FifthValues HighSixthCases
  infer_instance
private instance (y : Fin 19) (a b c d : Fin 2) :
    Decidable (EarlyLowerGate y a b c d) := by
  unfold EarlyLowerGate
  infer_instance

private theorem cell_0 :
    (∀ a b c d : Fin 2, FifthGate (0 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (0 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (0 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_1 :
    (∀ a b c d : Fin 2, FifthGate (1 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (1 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (1 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_2 :
    (∀ a b c d : Fin 2, FifthGate (2 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (2 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (2 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_3 :
    (∀ a b c d : Fin 2, FifthGate (3 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (3 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (3 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_4 :
    (∀ a b c d : Fin 2, FifthGate (4 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (4 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (4 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_5 :
    (∀ a b c d : Fin 2, FifthGate (5 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (5 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (5 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_6 :
    (∀ a b c d : Fin 2, FifthGate (6 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (6 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (6 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_7 :
    (∀ a b c d : Fin 2, FifthGate (7 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (7 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (7 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_8 :
    (∀ a b c d : Fin 2, FifthGate (8 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (8 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (8 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_9 :
    (∀ a b c d : Fin 2, FifthGate (9 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (9 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (9 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_10 :
    (∀ a b c d : Fin 2, FifthGate (10 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (10 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (10 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_11 :
    (∀ a b c d : Fin 2, FifthGate (11 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (11 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (11 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_12 :
    (∀ a b c d : Fin 2, FifthGate (12 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (12 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (12 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_13 :
    (∀ a b c d : Fin 2, FifthGate (13 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (13 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (13 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_14 :
    (∀ a b c d : Fin 2, FifthGate (14 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (14 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (14 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_15 :
    (∀ a b c d : Fin 2, FifthGate (15 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (15 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (15 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_16 :
    (∀ a b c d : Fin 2, FifthGate (16 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (16 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (16 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_17 :
    (∀ a b c d : Fin 2, FifthGate (17 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (17 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (17 : Fin 19) a b c d) := by
  decide +kernel

private theorem cell_18 :
    (∀ a b c d : Fin 2, FifthGate (18 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, TailGate (18 : Fin 19) a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate (18 : Fin 19) a b c d) := by
  decide +kernel

private theorem all_certificates (x : Fin 19) :
    (∀ a b c d : Fin 2, FifthGate x a b c d) ∧
    (∀ a b c d : Fin 2, TailGate x a b c d) ∧
    (∀ a b c d : Fin 2, EarlyLowerGate x a b c d) := by
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound := x.isLt
    omega
  rcases values with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  · have xx : x=(0 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_0
  · have xx : x=(1 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_1
  · have xx : x=(2 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_2
  · have xx : x=(3 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_3
  · have xx : x=(4 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_4
  · have xx : x=(5 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_5
  · have xx : x=(6 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_6
  · have xx : x=(7 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_7
  · have xx : x=(8 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_8
  · have xx : x=(9 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_9
  · have xx : x=(10 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_10
  · have xx : x=(11 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_11
  · have xx : x=(12 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_12
  · have xx : x=(13 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_13
  · have xx : x=(14 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_14
  · have xx : x=(15 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_15
  · have xx : x=(16 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_16
  · have xx : x=(17 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_17
  · have xx : x=(18 : Fin 19) := Fin.ext v
    rw [xx]
    exact cell_18

theorem fifth_certificate (q : Fin 19) (a b c d : Fin 2) :
    FifthGate q a b c d := (all_certificates q).1 a b c d

theorem tail_certificate (z : Fin 19) (a b c d : Fin 2) :
    TailGate z a b c d := (all_certificates z).2.1 a b c d

theorem early_lower_certificate (y : Fin 19) (a b c d : Fin 2) :
    EarlyLowerGate y a b c d := (all_certificates y).2.2 a b c d

theorem eight_carry_one (z a b c d q : Nat)
    (p : HighSixthCases z a b c d q) (hz : z=8) : a=1 ∧ q=0 := by
  unfold HighSixthCases at p
  omega

theorem nine_carry_zero (z a b c d q : Nat)
    (p : HighSixthCases z a b c d q) (hz : z=9) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=1 ∧ q=0 := by
  unfold HighSixthCases at p
  omega

#print axioms fifth_certificate
#print axioms tail_certificate
#print axioms early_lower_certificate
#print axioms eight_carry_one
#print axioms nine_carry_zero
end W20ScalarT240.Terminal21EightTenTail
