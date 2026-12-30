import P196.W20ScalarT240.Terminal29FourthAlgebra

namespace W20ScalarT240.Terminal29NineFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def FourGate (a b c d : Fin 2) : Prop :=
  ((Terminal29Fourth.row31 0 9 a b).getD 3 0+c.val)/10=1 →
  Terminal33TripleFuture.ThirdCover 0 ((9+a.val)/10)
    ((Terminal29Fourth.row33 0 9 a b c d).getD 2 0) →
  a.val=0 ∧ b.val+c.val=1 ∧
    Terminal29Fourth.row33 0 9 a b c d=[10,1,1+b.val]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (a b c d : Fin 2) : Decidable (FourGate a b c d) := by
  unfold FourGate Terminal33TripleFuture.ThirdCover
  infer_instance

private theorem four_cell : ∀ a b c d : Fin 2, FourGate a b c d := by
  decide +kernel

theorem four_ports (a b c d : Fin 2)
    (gate31 : ((Terminal29Fourth.row31 0 9 a b).getD 3 0+c.val)/10=1)
    (cover33 : Terminal33TripleFuture.ThirdCover 0 ((9+a.val)/10)
      ((Terminal29Fourth.row33 0 9 a b c d).getD 2 0)) :
    a.val=0 ∧ b.val+c.val=1 ∧
      Terminal29Fourth.row33 0 9 a b c d=[10,1,1+b.val] :=
  four_cell a b c d gate31 cover33

theorem one_two_ports (i : Fin 2) (a c h : Nat) (q34 q35 q36 q37 : List Nat)
    (profile : Terminal33TripleFuture.Profile 0 0 (1+i.val) a c h q34 q35 q36 q37) :
    a=1 ∧ c=0 ∧ h=i.val := by
  have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
  obtain ⟨_cover,_q34,tail⟩ := profile
  unfold Terminal33TripleFuture.TailProfile at tail
  rcases tail with p | p | p | p | p | p <;> omega

def small34 (i j : Fin 2) (a : Fin 2) : List Nat :=
  (step 33 [10,1,1+i.val,9+j.val] a.val).take 4
def small35 (i j : Fin 2) (a b : Fin 2) : List Nat :=
  (step 34 (small34 i j a) b.val).take 4
def small36 (i j : Fin 2) (a b c : Fin 2) : List Nat :=
  (step 35 (small35 i j a b) c.val).take 4
def small37 (i j : Fin 2) (a b c d : Fin 2) : List Nat :=
  (step 36 (small36 i j a b c) d.val).take 3

private def SmallGate (i j a b c d : Fin 2) : Prop :=
  (i.val=0 → j.val=0) →
  (9+j.val+a.val)/10=1 →
  ((small35 i j a b).getD 3 0+c.val)/10=0 →
  (i.val=1 → (small37 i j a b c d).getD 2 0=13) → False

private noncomputable instance (i j a b c d : Fin 2) :
    Decidable (SmallGate i j a b c d) := by
  unfold SmallGate
  infer_instance

private theorem small_cell : ∀ i j a b c d : Fin 2, SmallGate i j a b c d := by
  decide +kernel

theorem small_excluded (i j a b c d : Fin 2)
    (allowed : i.val=0 → j.val=0)
    (gate33 : (9+j.val+a.val)/10=1)
    (gate35 : ((small35 i j a b).getD 3 0+c.val)/10=0)
    (late : i.val=1 → (small37 i j a b c d).getD 2 0=13) : False :=
  small_cell i j a b c d allowed gate33 gate35 late

def row30 (p : Nat) (a : Fin 2) : List Nat :=
  (step 29 [17,11,12,9,p] a.val).take 5
def row31 (p : Nat) (a b : Fin 2) : List Nat :=
  (step 30 (row30 p a) b.val).take 5
def row32 (p : Nat) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 p a b) c.val).take 5
def row33 (p : Nat) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 p a b c) d.val).take 4

def FifthSelection (p a b c : Nat) (q30 q31 q32 q33 : List Nat) : Prop :=
  ((p=4 ∨ p=9) ∧ a=0 ∧ b=0 ∧ c=1 ∧
    q30=[15,4,5,9,9] ∧ q31=[8,10,9,14,18] ∧
    q32=[18,1,0,10,18] ∧ q33=[10,1,1,10]) ∨
  (p=8 ∧ a=1 ∧ c=1 ∧
    q30=[15,4,5,9,18] ∧ q31=[8,10,9,15,8] ∧
    q32=[18,1,0,11,18] ∧ q33=[10,1,2,11])

def Candidate (p a b c : Nat) (q30 q31 q32 q33 : List Nat) : Prop :=
  q33=[10,1,1,9] ∨ q33=[10,1,2,9] ∨ q33=[10,1,2,10] ∨
    FifthSelection p a b c q30 q31 q32 q33

/-- The withdrawn source-only conclusion is retained only to certify its
exact relaxed counterexample. It is not an actual-caps witness. -/
def WithdrawnCandidate (p a b c : Nat) (q33 : List Nat) : Prop :=
  q33=[10,1,1,9] ∨ q33=[10,1,2,9] ∨ q33=[10,1,2,10] ∨
    ((p=4 ∨ p=9) ∧ a=0 ∧ b=1 ∧ c=0 ∧ q33=[10,1,2,11])

theorem withdrawn_counterexample :
    row30 4 0=[15,4,5,9,9] ∧
    row31 4 0 0=[8,10,9,14,18] ∧
    row32 4 0 0 1=[18,1,0,10,18] ∧
    row33 4 0 0 1 0=[10,1,1,10] ∧
    ((4 : Nat)+0)/10=0 ∧
    (row33 4 0 0 1 0).getD 2 0=1 ∧
    ((row33 4 0 0 1 0).getD 3 0+0)/10=1 ∧
    ¬ WithdrawnCandidate 4 0 0 1 (row33 4 0 0 1 0) := by
  unfold WithdrawnCandidate
  decide +kernel
private def FifthGate (p : Fin 10) (a b c d e : Fin 2) : Prop :=
  (p.val+a.val)/10=0 →
  ((row33 p.val a b c d).getD 2 0=1 ∨ (row33 p.val a b c d).getD 2 0=2) →
  ((row33 p.val a b c d).getD 3 0+e.val)/10=1 →
  Candidate p.val a.val b.val c.val
    (row30 p.val a) (row31 p.val a b) (row32 p.val a b c) (row33 p.val a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (p : Fin 10) (a b c d e : Fin 2) :
    Decidable (FifthGate p a b c d e) := by
  unfold FifthGate Candidate FifthSelection
  infer_instance

private theorem fifth0 : ∀ a b c d e : Fin 2, FifthGate 0 a b c d e := by decide +kernel
private theorem fifth1 : ∀ a b c d e : Fin 2, FifthGate 1 a b c d e := by decide +kernel
private theorem fifth2 : ∀ a b c d e : Fin 2, FifthGate 2 a b c d e := by decide +kernel
private theorem fifth3 : ∀ a b c d e : Fin 2, FifthGate 3 a b c d e := by decide +kernel
private theorem fifth4 : ∀ a b c d e : Fin 2, FifthGate 4 a b c d e := by decide +kernel
private theorem fifth5 : ∀ a b c d e : Fin 2, FifthGate 5 a b c d e := by decide +kernel
private theorem fifth6 : ∀ a b c d e : Fin 2, FifthGate 6 a b c d e := by decide +kernel
private theorem fifth7 : ∀ a b c d e : Fin 2, FifthGate 7 a b c d e := by decide +kernel
private theorem fifth8 : ∀ a b c d e : Fin 2, FifthGate 8 a b c d e := by decide +kernel
private theorem fifth9 : ∀ a b c d e : Fin 2, FifthGate 9 a b c d e := by decide +kernel

private theorem ten_cases : ∀ p : Fin 10,
    p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by
  decide +kernel

theorem fifth_certificate (p : Fin 10) (a b c d e : Fin 2)
    (gate29 : (p.val+a.val)/10=0)
    (third33 : (row33 p.val a b c d).getD 2 0=1 ∨
      (row33 p.val a b c d).getD 2 0=2)
    (gate33 : ((row33 p.val a b c d).getD 3 0+e.val)/10=1) :
    Candidate p.val a.val b.val c.val
    (row30 p.val a) (row31 p.val a b) (row32 p.val a b c) (row33 p.val a b c d) := by
  rcases ten_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fifth0 a b c d e gate29 third33 gate33
  · exact fifth1 a b c d e gate29 third33 gate33
  · exact fifth2 a b c d e gate29 third33 gate33
  · exact fifth3 a b c d e gate29 third33 gate33
  · exact fifth4 a b c d e gate29 third33 gate33
  · exact fifth5 a b c d e gate29 third33 gate33
  · exact fifth6 a b c d e gate29 third33 gate33
  · exact fifth7 a b c d e gate29 third33 gate33
  · exact fifth8 a b c d e gate29 third33 gate33
  · exact fifth9 a b c d e gate29 third33 gate33

theorem fifth_values (p a b c : Nat) (q30 q31 q32 q33 : List Nat)
    (selected : FifthSelection p a b c q30 q31 q32 q33) :
    (p=4 ∨ p=8 ∨ p=9) ∧ c=1 := by
  rcases selected with low | high
  · refine ⟨?_,low.2.2.2.1⟩
    rcases low.1 with h4 | h9
    · exact Or.inl h4
    · exact Or.inr (Or.inr h9)
  · exact ⟨Or.inr (Or.inl high.1),high.2.2.1⟩

theorem fifth_low_branch (p a b c : Nat) (q30 q31 q32 q33 : List Nat)
    (selected : FifthSelection p a b c q30 q31 q32 q33)
    (low : p=4 ∨ p=9) : a=0 ∧ b=0 ∧ c=1 ∧ q33=[10,1,1,10] := by
  rcases selected with branch | branch
  · exact ⟨branch.2.1,branch.2.2.1,branch.2.2.2.1,branch.2.2.2.2.2.2.2⟩
  · have same := branch.1
    omega

theorem fifth_high_branch (p a b c : Nat) (q30 q31 q32 q33 : List Nat)
    (selected : FifthSelection p a b c q30 q31 q32 q33)
    (high : p=8) : a=1 ∧ c=1 ∧ q33=[10,1,2,11] := by
  rcases selected with branch | branch
  · have other := branch.1
    omega
  · exact ⟨branch.2.1,branch.2.2.1,branch.2.2.2.2.2.2⟩

def middle26 (z : Fin 3) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,5+z.val] a.val).take 6
def middle27 (z : Fin 3) (a b : Fin 2) : List Nat :=
  (step 26 (middle26 z a) b.val).take 6
def middle28 (z : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 27 (middle27 z a b) c.val).take 6
def middle29 (z : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 28 (middle28 z a b c) d.val).take 5

def MiddleSelection (z a c p : Nat) : Prop :=
  (z=0 ∧ a=0 ∧ c=1 ∧ p=8) ∨
  (z=0 ∧ a=1 ∧ c=0 ∧ p=9) ∨
  (z=1 ∧ a=1 ∧ c=0 ∧ p=4) ∨
  (z=2 ∧ a=1 ∧ c=0 ∧ p=8) ∨
  (z=2 ∧ a=1 ∧ c=1 ∧ p=9)

theorem middle_four : ∀ z : Fin 3, ∀ a b c d : Fin 2,
    (middle29 z a b c d).take 4=[17,11,12,9] := by
  decide +kernel

private def MiddleGate (z : Fin 3) (a b c d : Fin 2) : Prop :=
  ((middle29 z a b c d).getD 4 0=4 ∨
    (middle29 z a b c d).getD 4 0=8 ∨ (middle29 z a b c d).getD 4 0=9) →
  MiddleSelection z.val a.val c.val ((middle29 z a b c d).getD 4 0)

private noncomputable instance (z : Fin 3) (a b c d : Fin 2) :
    Decidable (MiddleGate z a b c d) := by
  unfold MiddleGate MiddleSelection
  infer_instance

private theorem middle_cell : ∀ z : Fin 3, ∀ a b c d : Fin 2,
    MiddleGate z a b c d := by decide +kernel

theorem middle_select (z : Fin 3) (a b c d : Fin 2)
    (fifth29 : (middle29 z a b c d).getD 4 0=4 ∨
      (middle29 z a b c d).getD 4 0=8 ∨ (middle29 z a b c d).getD 4 0=9) :
    MiddleSelection z.val a.val c.val ((middle29 z a b c d).getD 4 0) := middle_cell z a b c d fifth29

theorem middle_low_high (z a c p : Nat)
    (selected : MiddleSelection z a c p) (low : p=4 ∨ p=9) : a=1 := by
  rcases selected with arm | arm | arm | arm | arm <;> omega

theorem middle_eight_cases (z a c p : Nat)
    (selected : MiddleSelection z a c p) (high : p=8) :
    (z=0 ∧ a=0 ∧ c=1) ∨ (z=2 ∧ a=1 ∧ c=0) := by
  rcases selected with arm | arm | arm | arm | arm <;> omega

#print axioms four_ports
#print axioms one_two_ports
#print axioms small_excluded
#print axioms fifth_certificate
#print axioms middle_four
#print axioms middle_select
#print axioms middle_low_high
#print axioms middle_eight_cases
#print axioms fifth_values
#print axioms fifth_low_branch
#print axioms fifth_high_branch
#print axioms withdrawn_counterexample
end W20ScalarT240.Terminal29NineFifth
