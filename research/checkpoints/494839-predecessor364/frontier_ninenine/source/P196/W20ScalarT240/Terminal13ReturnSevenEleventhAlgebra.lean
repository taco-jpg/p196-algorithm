import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13ReturnSevenEleventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def return22 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,z.val] a.val).take 9
def return23 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (return22 z a) b.val).take 9
def return24 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (return23 z a b) c.val).take 9
def return25 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (return24 z a b c) d.val).take 8

def ReturnCases (z c e : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  (z=11 ∧ c=0 ∧ e=0 ∧
    q22=[18,11,6,18,9,13,18,9,2] ∧ q23=[16,11,8,15,9,4,13,8,12] ∧
    q24=[14,3,18,10,9,10,6,18,4] ∧ q25=[8,12,10,1,1,7,15,13]) ∨
  (z=12 ∧ c=0 ∧ e=1 ∧
    q22=[18,11,6,18,9,13,18,9,4] ∧ q23=[16,11,8,15,9,4,13,8,14] ∧
    q24=[14,3,18,10,9,10,6,18,8] ∧ q25=[8,12,10,1,1,7,15,17]) ∨
  (z=13 ∧ c=1 ∧ e=0 ∧
    q22=[18,11,6,18,9,13,18,9,6] ∧ q23=[16,11,8,15,9,4,13,8,16] ∧
    q24=[14,3,18,10,9,10,6,18,13] ∧ q25=[8,12,10,1,1,7,15,13]) ∨
  (z=14 ∧ c=1 ∧ e=1 ∧
    q22=[18,11,6,18,9,13,18,9,8] ∧ q23=[16,11,8,15,9,4,13,8,18] ∧
    q24=[14,3,18,10,9,10,6,18,17] ∧ q25=[8,12,10,1,1,7,15,17]) ∨
  (z=15 ∧ c=1 ∧ e=0 ∧
    q22=[18,11,6,18,9,13,18,9,10] ∧ q23=[16,11,8,15,9,4,13,9,1] ∧
    q24=[14,3,18,10,9,10,6,9,4] ∧ q25=[8,12,10,1,1,7,15,13]) ∨
  (z=16 ∧ c=1 ∧ e=1 ∧
    q22=[18,11,6,18,9,13,18,9,12] ∧ q23=[16,11,8,15,9,4,13,9,3] ∧
    q24=[14,3,18,10,9,10,6,9,8] ∧ q25=[8,12,10,1,1,7,15,17])

def ReturnProfile (z a c e : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  a=0 ∧ ReturnCases z c e q22 q23 q24 q25

private def ReturnGate (z : Fin 19) (a b c d e : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  (return25 z a b c d).take 7=[8,12,10,1,1,7,15] →
  (((return25 z a b c d).getD 7 0=13 ∧ e.val=0) ∨
   ((return25 z a b c d).getD 7 0=17 ∧ e.val=1)) →
  ReturnProfile z.val a.val c.val e.val
    (return22 z a) (return23 z a b) (return24 z a b c) (return25 z a b c d)

set_option synthInstance.maxSize 2048 in
private noncomputable instance (z a c e : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (ReturnProfile z a c e q22 q23 q24 q25) := by
  unfold ReturnProfile ReturnCases
  infer_instance

private noncomputable instance (z : Fin 19) (a b c d e : Fin 2) :
    Decidable (ReturnGate z a b c d e) := by
  unfold ReturnGate
  infer_instance

private theorem return_00 : ∀ a b c d e : Fin 2,
    ReturnGate 0 a b c d e := by decide +kernel

private theorem return_01 : ∀ a b c d e : Fin 2,
    ReturnGate 1 a b c d e := by decide +kernel

private theorem return_02 : ∀ a b c d e : Fin 2,
    ReturnGate 2 a b c d e := by decide +kernel

private theorem return_03 : ∀ a b c d e : Fin 2,
    ReturnGate 3 a b c d e := by decide +kernel

private theorem return_04 : ∀ a b c d e : Fin 2,
    ReturnGate 4 a b c d e := by decide +kernel

private theorem return_05 : ∀ a b c d e : Fin 2,
    ReturnGate 5 a b c d e := by decide +kernel

private theorem return_06 : ∀ a b c d e : Fin 2,
    ReturnGate 6 a b c d e := by decide +kernel

private theorem return_07 : ∀ a b c d e : Fin 2,
    ReturnGate 7 a b c d e := by decide +kernel

private theorem return_08 : ∀ a b c d e : Fin 2,
    ReturnGate 8 a b c d e := by decide +kernel

private theorem return_09 : ∀ a b c d e : Fin 2,
    ReturnGate 9 a b c d e := by decide +kernel

private theorem return_10 : ∀ a b c d e : Fin 2,
    ReturnGate 10 a b c d e := by decide +kernel

private theorem return_11 : ∀ a b c d e : Fin 2,
    ReturnGate 11 a b c d e := by decide +kernel

private theorem return_12 : ∀ a b c d e : Fin 2,
    ReturnGate 12 a b c d e := by decide +kernel

private theorem return_13 : ∀ a b c d e : Fin 2,
    ReturnGate 13 a b c d e := by decide +kernel

private theorem return_14 : ∀ a b c d e : Fin 2,
    ReturnGate 14 a b c d e := by decide +kernel

private theorem return_15 : ∀ a b c d e : Fin 2,
    ReturnGate 15 a b c d e := by decide +kernel

private theorem return_16 : ∀ a b c d e : Fin 2,
    ReturnGate 16 a b c d e := by decide +kernel

private theorem return_17 : ∀ a b c d e : Fin 2,
    ReturnGate 17 a b c d e := by decide +kernel

private theorem return_18 : ∀ a b c d e : Fin 2,
    ReturnGate 18 a b c d e := by decide +kernel

theorem return_certificate (z : Fin 19) (a b c d e : Fin 2)
    (gate : (z.val+a.val)/10=1)
    (prior : (return25 z a b c d).take 7=[8,12,10,1,1,7,15])
    (ports : ((return25 z a b c d).getD 7 0=13 ∧ e.val=0) ∨
      ((return25 z a b c d).getD 7 0=17 ∧ e.val=1)) :
    ReturnProfile z.val a.val c.val e.val
      (return22 z a) (return23 z a b) (return24 z a b c) (return25 z a b c d) := by
  have cover : z∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := z.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact return_00 a b c d e gate prior ports
  · exact return_01 a b c d e gate prior ports
  · exact return_02 a b c d e gate prior ports
  · exact return_03 a b c d e gate prior ports
  · exact return_04 a b c d e gate prior ports
  · exact return_05 a b c d e gate prior ports
  · exact return_06 a b c d e gate prior ports
  · exact return_07 a b c d e gate prior ports
  · exact return_08 a b c d e gate prior ports
  · exact return_09 a b c d e gate prior ports
  · exact return_10 a b c d e gate prior ports
  · exact return_11 a b c d e gate prior ports
  · exact return_12 a b c d e gate prior ports
  · exact return_13 a b c d e gate prior ports
  · exact return_14 a b c d e gate prior ports
  · exact return_15 a b c d e gate prior ports
  · exact return_16 a b c d e gate prior ports
  · exact return_17 a b c d e gate prior ports
  · exact return_18 a b c d e gate prior ports

theorem return_bounds (z a c e : Nat) (q22 q23 q24 q25 : List Nat)
    (p : ReturnProfile z a c e q22 q23 q24 q25) :
    a=0 ∧ 11≤z ∧ z≤16 := by
  refine ⟨p.1,?_⟩
  rcases p.2 with p | p | p | p | p | p <;> omega

def middle18 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16,8,10,17,v.val] a.val).take 10
def middle19 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (middle18 v a) b.val).take 10
def middle20 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (middle19 v a b) c.val).take 10
def middle21 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (middle20 v a b c) d.val).take 9

def MiddleInput (v a : Nat) : Prop :=
  (v=9 ∧ a=1) ∨ (v=10 ∧ a=0) ∨ (v=14 ∧ a=0) ∨ (v=14 ∧ a=1)

def MiddleCases (v a b c : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (v=9 ∧ a=1 ∧
    q18=[1,15,12,17,13,13,18,1,16,0] ∧ q19=[6,7,9,11,12,8,13,10,8,7] ∧
    q20=[12,15,9,3,5,18,7,1,17,14+c] ∧ q21=[9,5,13,8,14,16,8,9,13+c]) ∨
  (v=10 ∧ a=0 ∧
    q18=[1,15,12,17,13,13,18,1,16,1] ∧ q19=[6,7,9,11,12,8,13,10,8,8] ∧
    q20=[12,15,9,3,5,18,7,1,17,16+c] ∧ q21=[9,5,13,8,14,16,8,9,15+c]) ∨
  (v=14 ∧ a=0 ∧
    q18=[1,15,12,17,13,13,18,1,16,9] ∧ q19=[6,7,9,11,12,8,13,10,8,6+b] ∧
    q20=[12,15,9,3,5,18,7,1,17,12+2*b+c] ∧ q21=[9,5,13,8,14,16,8,9,11+2*b+c]) ∨
  (v=14 ∧ a=1 ∧
    q18=[1,15,12,17,13,13,18,1,16,10] ∧ q19=[6,7,9,11,12,8,13,10,8,8] ∧
    q20=[12,15,9,3,5,18,7,1,17,16+c] ∧ q21=[9,5,13,8,14,16,8,9,15+c])

def MiddleProfile (v a b c d : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  MiddleInput v a ∧ (q20.getD 9 0+d)/10=1 ∧
  MiddleCases v a b c q18 q19 q20 q21

private def MiddleGate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  (v.val+a.val)/10=1 →
  ((middle19 v a b).getD 9 0+c.val)/10=0 →
  11≤(middle21 v a b c d).getD 8 0 →
  (middle21 v a b c d).getD 8 0≤16 →
  MiddleProfile v.val a.val b.val c.val d.val
    (middle18 v a) (middle19 v a b) (middle20 v a b c) (middle21 v a b c d)

set_option synthInstance.maxSize 2048 in
private noncomputable instance (v a b c d : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (MiddleProfile v a b c d q18 q19 q20 q21) := by
  unfold MiddleProfile MiddleInput MiddleCases
  infer_instance

private noncomputable instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (MiddleGate v a b c d) := by
  unfold MiddleGate
  infer_instance

private theorem middle_00 : ∀ a b c d : Fin 2,
    MiddleGate 0 a b c d := by decide +kernel

private theorem middle_01 : ∀ a b c d : Fin 2,
    MiddleGate 1 a b c d := by decide +kernel

private theorem middle_02 : ∀ a b c d : Fin 2,
    MiddleGate 2 a b c d := by decide +kernel

private theorem middle_03 : ∀ a b c d : Fin 2,
    MiddleGate 3 a b c d := by decide +kernel

private theorem middle_04 : ∀ a b c d : Fin 2,
    MiddleGate 4 a b c d := by decide +kernel

private theorem middle_05 : ∀ a b c d : Fin 2,
    MiddleGate 5 a b c d := by decide +kernel

private theorem middle_06 : ∀ a b c d : Fin 2,
    MiddleGate 6 a b c d := by decide +kernel

private theorem middle_07 : ∀ a b c d : Fin 2,
    MiddleGate 7 a b c d := by decide +kernel

private theorem middle_08 : ∀ a b c d : Fin 2,
    MiddleGate 8 a b c d := by decide +kernel

private theorem middle_09 : ∀ a b c d : Fin 2,
    MiddleGate 9 a b c d := by decide +kernel

private theorem middle_10 : ∀ a b c d : Fin 2,
    MiddleGate 10 a b c d := by decide +kernel

private theorem middle_11 : ∀ a b c d : Fin 2,
    MiddleGate 11 a b c d := by decide +kernel

private theorem middle_12 : ∀ a b c d : Fin 2,
    MiddleGate 12 a b c d := by decide +kernel

private theorem middle_13 : ∀ a b c d : Fin 2,
    MiddleGate 13 a b c d := by decide +kernel

private theorem middle_14 : ∀ a b c d : Fin 2,
    MiddleGate 14 a b c d := by decide +kernel

private theorem middle_15 : ∀ a b c d : Fin 2,
    MiddleGate 15 a b c d := by decide +kernel

private theorem middle_16 : ∀ a b c d : Fin 2,
    MiddleGate 16 a b c d := by decide +kernel

private theorem middle_17 : ∀ a b c d : Fin 2,
    MiddleGate 17 a b c d := by decide +kernel

private theorem middle_18 : ∀ a b c d : Fin 2,
    MiddleGate 18 a b c d := by decide +kernel

theorem middle_certificate (v : Fin 19) (a b c d : Fin 2)
    (gate17 : (v.val+a.val)/10=1)
    (gate19 : ((middle19 v a b).getD 9 0+c.val)/10=0)
    (lower : 11≤(middle21 v a b c d).getD 8 0)
    (upper : (middle21 v a b c d).getD 8 0≤16) :
    MiddleProfile v.val a.val b.val c.val d.val
      (middle18 v a) (middle19 v a b) (middle20 v a b c) (middle21 v a b c d) := by
  have cover : v∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := v.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middle_00 a b c d gate17 gate19 lower upper
  · exact middle_01 a b c d gate17 gate19 lower upper
  · exact middle_02 a b c d gate17 gate19 lower upper
  · exact middle_03 a b c d gate17 gate19 lower upper
  · exact middle_04 a b c d gate17 gate19 lower upper
  · exact middle_05 a b c d gate17 gate19 lower upper
  · exact middle_06 a b c d gate17 gate19 lower upper
  · exact middle_07 a b c d gate17 gate19 lower upper
  · exact middle_08 a b c d gate17 gate19 lower upper
  · exact middle_09 a b c d gate17 gate19 lower upper
  · exact middle_10 a b c d gate17 gate19 lower upper
  · exact middle_11 a b c d gate17 gate19 lower upper
  · exact middle_12 a b c d gate17 gate19 lower upper
  · exact middle_13 a b c d gate17 gate19 lower upper
  · exact middle_14 a b c d gate17 gate19 lower upper
  · exact middle_15 a b c d gate17 gate19 lower upper
  · exact middle_16 a b c d gate17 gate19 lower upper
  · exact middle_17 a b c d gate17 gate19 lower upper
  · exact middle_18 a b c d gate17 gate19 lower upper

def early14 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,9,12,6,6,y.val] a.val).take 11
def early15 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (early14 y a) b.val).take 11
def early16 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (early15 y a b) c.val).take 11
def early17 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (early16 y a b c) d.val).take 10

def EarlyCases (y a c e : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  (y=13 ∧ a=0 ∧ c=1 ∧ e=1 ∧
    q14=[17,12,12,16,15,3,0,5,13,13,6] ∧
    q15=[8,11,6,10,13,9,3,5,9,8,10] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,1] ∧
    q17=[10,7,6,8,16,16,8,10,17,9]) ∨
  (y=17 ∧ a=1 ∧ c=1 ∧ e=1 ∧
    q14=[17,12,12,16,15,3,0,5,13,13,15] ∧
    q15=[8,11,6,10,13,9,3,5,9,8,10] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,1] ∧
    q17=[10,7,6,8,16,16,8,10,17,9]) ∨
  (y=13 ∧ a=1 ∧ c=0 ∧ e=0 ∧
    q14=[17,12,12,16,15,3,0,5,13,13,7] ∧
    q15=[8,11,6,10,13,9,3,5,9,8,11] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,2] ∧
    q17=[10,7,6,8,16,16,8,10,17,10]) ∨
  (y=18 ∧ a=0 ∧ c=0 ∧ e=0 ∧
    q14=[17,12,12,16,15,3,0,5,13,13,16] ∧
    q15=[8,11,6,10,13,9,3,5,9,8,11] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,2] ∧
    q17=[10,7,6,8,16,16,8,10,17,10])

private def EarlyGate (y : Fin 19) (a b c d e : Fin 2) : Prop :=
  (y.val+a.val)/10=1 →
  ((early15 y a b).getD 10 0+c.val)/10=1 →
  MiddleInput ((early17 y a b c d).getD 9 0) e.val →
  EarlyCases y.val a.val c.val e.val
    (early14 y a) (early15 y a b) (early16 y a b c) (early17 y a b c d)

set_option synthInstance.maxSize 2048 in
private noncomputable instance (y a c e : Nat) (q14 q15 q16 q17 : List Nat) :
    Decidable (EarlyCases y a c e q14 q15 q16 q17) := by
  unfold EarlyCases
  infer_instance

private noncomputable instance (y : Fin 19) (a b c d e : Fin 2) :
    Decidable (EarlyGate y a b c d e) := by
  unfold EarlyGate MiddleInput
  infer_instance

private theorem early_00 : ∀ a b c d e : Fin 2,
    EarlyGate 0 a b c d e := by decide +kernel

private theorem early_01 : ∀ a b c d e : Fin 2,
    EarlyGate 1 a b c d e := by decide +kernel

private theorem early_02 : ∀ a b c d e : Fin 2,
    EarlyGate 2 a b c d e := by decide +kernel

private theorem early_03 : ∀ a b c d e : Fin 2,
    EarlyGate 3 a b c d e := by decide +kernel

private theorem early_04 : ∀ a b c d e : Fin 2,
    EarlyGate 4 a b c d e := by decide +kernel

private theorem early_05 : ∀ a b c d e : Fin 2,
    EarlyGate 5 a b c d e := by decide +kernel

private theorem early_06 : ∀ a b c d e : Fin 2,
    EarlyGate 6 a b c d e := by decide +kernel

private theorem early_07 : ∀ a b c d e : Fin 2,
    EarlyGate 7 a b c d e := by decide +kernel

private theorem early_08 : ∀ a b c d e : Fin 2,
    EarlyGate 8 a b c d e := by decide +kernel

private theorem early_09 : ∀ a b c d e : Fin 2,
    EarlyGate 9 a b c d e := by decide +kernel

private theorem early_10 : ∀ a b c d e : Fin 2,
    EarlyGate 10 a b c d e := by decide +kernel

private theorem early_11 : ∀ a b c d e : Fin 2,
    EarlyGate 11 a b c d e := by decide +kernel

private theorem early_12 : ∀ a b c d e : Fin 2,
    EarlyGate 12 a b c d e := by decide +kernel

private theorem early_13 : ∀ a b c d e : Fin 2,
    EarlyGate 13 a b c d e := by decide +kernel

private theorem early_14 : ∀ a b c d e : Fin 2,
    EarlyGate 14 a b c d e := by decide +kernel

private theorem early_15 : ∀ a b c d e : Fin 2,
    EarlyGate 15 a b c d e := by decide +kernel

private theorem early_16 : ∀ a b c d e : Fin 2,
    EarlyGate 16 a b c d e := by decide +kernel

private theorem early_17 : ∀ a b c d e : Fin 2,
    EarlyGate 17 a b c d e := by decide +kernel

private theorem early_18 : ∀ a b c d e : Fin 2,
    EarlyGate 18 a b c d e := by decide +kernel

theorem early_certificate (y : Fin 19) (a b c d e : Fin 2)
    (gate13 : (y.val+a.val)/10=1)
    (gate15 : ((early15 y a b).getD 10 0+c.val)/10=1)
    (later : MiddleInput ((early17 y a b c d).getD 9 0) e.val) :
    EarlyCases y.val a.val c.val e.val
      (early14 y a) (early15 y a b) (early16 y a b c) (early17 y a b c d) := by
  have cover : y∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := y.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact early_00 a b c d e gate13 gate15 later
  · exact early_01 a b c d e gate13 gate15 later
  · exact early_02 a b c d e gate13 gate15 later
  · exact early_03 a b c d e gate13 gate15 later
  · exact early_04 a b c d e gate13 gate15 later
  · exact early_05 a b c d e gate13 gate15 later
  · exact early_06 a b c d e gate13 gate15 later
  · exact early_07 a b c d e gate13 gate15 later
  · exact early_08 a b c d e gate13 gate15 later
  · exact early_09 a b c d e gate13 gate15 later
  · exact early_10 a b c d e gate13 gate15 later
  · exact early_11 a b c d e gate13 gate15 later
  · exact early_12 a b c d e gate13 gate15 later
  · exact early_13 a b c d e gate13 gate15 later
  · exact early_14 a b c d e gate13 gate15 later
  · exact early_15 a b c d e gate13 gate15 later
  · exact early_16 a b c d e gate13 gate15 later
  · exact early_17 a b c d e gate13 gate15 later
  · exact early_18 a b c d e gate13 gate15 later

theorem early_ports (y a c e : Nat) (q14 q15 q16 q17 : List Nat)
    (p : EarlyCases y a c e q14 q15 q16 q17) :
    ((y=13 ∧ a=0 ∧ c=1) ∨ (y=17 ∧ a=1 ∧ c=1) ∨
     (y=13 ∧ a=1 ∧ c=0) ∨ (y=18 ∧ a=0 ∧ c=0)) ∧
    ((q17.getD 9 0=9 ∧ e=1) ∨ (q17.getD 9 0=10 ∧ e=0)) := by
  rcases p with p | p | p | p
  · rcases p with ⟨hy,ha,hc,he,_,_,_,hq⟩
    exact ⟨Or.inl ⟨hy,ha,hc⟩,Or.inl ⟨by rw [hq]; rfl,he⟩⟩
  · rcases p with ⟨hy,ha,hc,he,_,_,_,hq⟩
    exact ⟨Or.inr (Or.inl ⟨hy,ha,hc⟩),Or.inl ⟨by rw [hq]; rfl,he⟩⟩
  · rcases p with ⟨hy,ha,hc,he,_,_,_,hq⟩
    exact ⟨Or.inr (Or.inr (Or.inl ⟨hy,ha,hc⟩)),Or.inr ⟨by rw [hq]; rfl,he⟩⟩
  · rcases p with ⟨hy,ha,hc,he,_,_,_,hq⟩
    exact ⟨Or.inr (Or.inr (Or.inr ⟨hy,ha,hc⟩)),Or.inr ⟨by rw [hq]; rfl,he⟩⟩

theorem middle_target_bounds (v a b c d : Nat) (q18 q19 q20 q21 : List Nat)
    (p : MiddleProfile v a b c d q18 q19 q20 q21)
    (small : v=9 ∨ v=10) (hc : c≤1) :
    13≤q21.getD 8 0 ∧ q21.getD 8 0≤16 := by
  rcases p.2.2 with p | p | p | p
  · rcases p with ⟨_hv,_ha,_,_,_,hq⟩
    have value := congrArg (fun q : List Nat => q.getD 8 0) hq
    change q21.getD 8 0=13+c at value
    omega
  · rcases p with ⟨_hv,_ha,_,_,_,hq⟩
    have value := congrArg (fun q : List Nat => q.getD 8 0) hq
    change q21.getD 8 0=15+c at value
    omega
  · have hv := p.1
    omega
  · have hv := p.1
    omega

theorem return_high_cut (z a c e : Nat) (q22 q23 q24 q25 : List Nat)
    (p : ReturnProfile z a c e q22 q23 q24 q25) (lower : 13≤z) : c=1 := by
  rcases p.2 with p | p | p | p | p | p <;> omega

#print axioms return_certificate
#print axioms return_bounds
#print axioms middle_certificate
#print axioms early_certificate
#print axioms early_ports
#print axioms middle_target_bounds
#print axioms return_high_cut
end W20ScalarT240.Terminal13ReturnSevenEleventh
