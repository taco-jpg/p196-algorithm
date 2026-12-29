import P196.W20ScalarT240.Terminal13ReturnSevenEleventhAlgebra

namespace W20ScalarT240.Terminal13ReturnTenLow19Closed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem previous_middle_ten_zero (v a b c d : Nat)
    (q18 q19 q20 q21 : List Nat)
    (p : Terminal13ReturnSevenEleventh.MiddleProfile v a b c d q18 q19 q20 q21)
    (ten : v=10) (zero : c=0) :
    q21=[9,5,13,8,14,16,8,9,15] := by
  rcases p.2.2 with p | p | p | p
  · omega
  · rcases p with ⟨_,_,_,_,_,h21⟩
    simpa only [zero,Nat.add_zero] using h21
  · omega
  · omega

theorem previous_early_ten (y a c e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (p : Terminal13ReturnSevenEleventh.EarlyCases y a c e q14 q15 q16 q17)
    (ten : q17.getD 9 0=10) :
    c=0 ∧ ((y=13 ∧ a=1) ∨ (y=18 ∧ a=0)) := by
  rcases p with p | p | p | p
  · rcases p with ⟨_,_,_,_,_,_,_,h17⟩
    rw [h17] at ten
    change 9=10 at ten
    omega
  · rcases p with ⟨_,_,_,_,_,_,_,h17⟩
    rw [h17] at ten
    change 9=10 at ten
    omega
  · exact ⟨p.2.2.1,Or.inl ⟨p.1,p.2.1⟩⟩
  · exact ⟨p.2.2.1,Or.inr ⟨p.1,p.2.1⟩⟩

def late22 (t : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,15,t.val] a.val).take 10
def late23 (t : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (late22 t a) b.val).take 10

private def LateGate (t : Fin 19) (a b c : Fin 2) : Prop :=
  (t.val+a.val)/10=0 →
  ((late23 t a b).getD 9 0+c.val)/10=1 →
  t.val=8

private noncomputable instance (t : Fin 19) (a b c : Fin 2) :
    Decidable (LateGate t a b c) := by
  unfold LateGate
  infer_instance

theorem rejected_late_gate_control :
    (¬ LateGate 3 1 0 1) ∧
    (late22 3 1).getD 9 0=8 ∧ (late23 3 1 0).getD 9 0=9 := by
  decide +kernel

def late24 (t : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (late23 t a b) c.val).take 10
def late25 (t : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (late24 t a b c) d.val).take 9

private def LateReturnGate (t : Fin 19) (a b c d e : Fin 2) : Prop :=
  (t.val+a.val)/10=0 →
  ((late23 t a b).getD 9 0+c.val)/10=1 →
  ((late25 t a b c d).getD 8 0+e.val)/10=0 →
  t.val=8

private noncomputable instance (t : Fin 19) (a b c d e : Fin 2) :
    Decidable (LateReturnGate t a b c d e) := by
  unfold LateReturnGate
  infer_instance

private theorem late_return_00 : ∀ a b c d e : Fin 2,
    LateReturnGate 0 a b c d e := by decide +kernel

private theorem late_return_01 : ∀ a b c d e : Fin 2,
    LateReturnGate 1 a b c d e := by decide +kernel

private theorem late_return_02 : ∀ a b c d e : Fin 2,
    LateReturnGate 2 a b c d e := by decide +kernel

private theorem late_return_03 : ∀ a b c d e : Fin 2,
    LateReturnGate 3 a b c d e := by decide +kernel

private theorem late_return_04 : ∀ a b c d e : Fin 2,
    LateReturnGate 4 a b c d e := by decide +kernel

private theorem late_return_05 : ∀ a b c d e : Fin 2,
    LateReturnGate 5 a b c d e := by decide +kernel

private theorem late_return_06 : ∀ a b c d e : Fin 2,
    LateReturnGate 6 a b c d e := by decide +kernel

private theorem late_return_07 : ∀ a b c d e : Fin 2,
    LateReturnGate 7 a b c d e := by decide +kernel

private theorem late_return_08 : ∀ a b c d e : Fin 2,
    LateReturnGate 8 a b c d e := by decide +kernel

private theorem late_return_09 : ∀ a b c d e : Fin 2,
    LateReturnGate 9 a b c d e := by decide +kernel

private theorem late_return_10 : ∀ a b c d e : Fin 2,
    LateReturnGate 10 a b c d e := by decide +kernel

private theorem late_return_11 : ∀ a b c d e : Fin 2,
    LateReturnGate 11 a b c d e := by decide +kernel

private theorem late_return_12 : ∀ a b c d e : Fin 2,
    LateReturnGate 12 a b c d e := by decide +kernel

private theorem late_return_13 : ∀ a b c d e : Fin 2,
    LateReturnGate 13 a b c d e := by decide +kernel

private theorem late_return_14 : ∀ a b c d e : Fin 2,
    LateReturnGate 14 a b c d e := by decide +kernel

private theorem late_return_15 : ∀ a b c d e : Fin 2,
    LateReturnGate 15 a b c d e := by decide +kernel

private theorem late_return_16 : ∀ a b c d e : Fin 2,
    LateReturnGate 16 a b c d e := by decide +kernel

private theorem late_return_17 : ∀ a b c d e : Fin 2,
    LateReturnGate 17 a b c d e := by decide +kernel

private theorem late_return_18 : ∀ a b c d e : Fin 2,
    LateReturnGate 18 a b c d e := by decide +kernel

theorem late_certificate (t : Fin 19) (a b c d e : Fin 2)
    (gate21 : (t.val+a.val)/10=0)
    (gate23 : ((late23 t a b).getD 9 0+c.val)/10=1)
    (gate25 : ((late25 t a b c d).getD 8 0+e.val)/10=0) : t.val=8 := by
  have cover : t∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := t.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact late_return_00 a b c d e gate21 gate23 gate25
  · exact late_return_01 a b c d e gate21 gate23 gate25
  · exact late_return_02 a b c d e gate21 gate23 gate25
  · exact late_return_03 a b c d e gate21 gate23 gate25
  · exact late_return_04 a b c d e gate21 gate23 gate25
  · exact late_return_05 a b c d e gate21 gate23 gate25
  · exact late_return_06 a b c d e gate21 gate23 gate25
  · exact late_return_07 a b c d e gate21 gate23 gate25
  · exact late_return_08 a b c d e gate21 gate23 gate25
  · exact late_return_09 a b c d e gate21 gate23 gate25
  · exact late_return_10 a b c d e gate21 gate23 gate25
  · exact late_return_11 a b c d e gate21 gate23 gate25
  · exact late_return_12 a b c d e gate21 gate23 gate25
  · exact late_return_13 a b c d e gate21 gate23 gate25
  · exact late_return_14 a b c d e gate21 gate23 gate25
  · exact late_return_15 a b c d e gate21 gate23 gate25
  · exact late_return_16 a b c d e gate21 gate23 gate25
  · exact late_return_17 a b c d e gate21 gate23 gate25
  · exact late_return_18 a b c d e gate21 gate23 gate25

theorem previous_return_fifteen (z a c e : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal13ReturnSevenEleventh.ReturnProfile z a c e q22 q23 q24 q25)
    (fifteen : z=15) : e=0 := by
  rcases p.2 with p | p | p | p | p | p
  · omega
  · omega
  · omega
  · omega
  · exact p.2.2.1
  · omega

def middle18 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16,8,10,17,10,x.val] a.val).take 11
def middle19 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (middle18 x a) b.val).take 11
def middle20 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (middle19 x a b) c.val).take 11
def middle21 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (middle20 x a b c) d.val).take 10

def MiddleCases (x a c : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (x=1 ∧ a=1 ∧ c=0 ∧
    q18=[1,15,12,17,13,13,18,1,16,1,4] ∧
    q19=[6,7,9,11,12,8,13,10,8,8,5] ∧
    q20=[12,15,9,3,5,18,7,1,17,16,10] ∧
    q21=[9,5,13,8,14,16,8,9,15,8]) ∨
  (x=6 ∧ a=0 ∧ c=0 ∧
    q18=[1,15,12,17,13,13,18,1,16,1,13] ∧
    q19=[6,7,9,11,12,8,13,10,8,8,5] ∧
    q20=[12,15,9,3,5,18,7,1,17,16,10] ∧
    q21=[9,5,13,8,14,16,8,9,15,8])

private def MiddleGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((middle19 x a b).getD 10 0+c.val)/10=0 →
  (middle21 x a b c d).getD 9 0=8 →
  MiddleCases x.val a.val c.val
    (middle18 x a) (middle19 x a b) (middle20 x a b c) (middle21 x a b c d)

set_option synthInstance.maxSize 2048 in
private noncomputable instance (x a c : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (MiddleCases x a c q18 q19 q20 q21) := by
  unfold MiddleCases
  infer_instance

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (MiddleGate x a b c d) := by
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

theorem middle_certificate (x : Fin 19) (a b c d : Fin 2)
    (gate17 : (x.val+a.val)/10=0)
    (gate19 : ((middle19 x a b).getD 10 0+c.val)/10=0)
    (target : (middle21 x a b c d).getD 9 0=8) :
    MiddleCases x.val a.val c.val
      (middle18 x a) (middle19 x a b) (middle20 x a b c) (middle21 x a b c d) := by
  have cover : x∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := x.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middle_00 a b c d gate17 gate19 target
  · exact middle_01 a b c d gate17 gate19 target
  · exact middle_02 a b c d gate17 gate19 target
  · exact middle_03 a b c d gate17 gate19 target
  · exact middle_04 a b c d gate17 gate19 target
  · exact middle_05 a b c d gate17 gate19 target
  · exact middle_06 a b c d gate17 gate19 target
  · exact middle_07 a b c d gate17 gate19 target
  · exact middle_08 a b c d gate17 gate19 target
  · exact middle_09 a b c d gate17 gate19 target
  · exact middle_10 a b c d gate17 gate19 target
  · exact middle_11 a b c d gate17 gate19 target
  · exact middle_12 a b c d gate17 gate19 target
  · exact middle_13 a b c d gate17 gate19 target
  · exact middle_14 a b c d gate17 gate19 target
  · exact middle_15 a b c d gate17 gate19 target
  · exact middle_16 a b c d gate17 gate19 target
  · exact middle_17 a b c d gate17 gate19 target
  · exact middle_18 a b c d gate17 gate19 target

theorem middle_source (x a c : Nat) (q18 q19 q20 q21 : List Nat)
    (p : MiddleCases x a c q18 q19 q20 q21) : x=1 ∨ x=6 := by
  rcases p with p | p
  · exact Or.inl p.1
  · exact Or.inr p.1

def early13 (i : Fin 2) (z : Fin 19) : List Nat :=
  [8,6,6,8,7,11,9,12,6,6,13+5*i.val,z.val]
def early14 (i : Fin 2) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 (early13 i z) a.val).take 12
def early15 (i : Fin 2) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (early14 i z a) b.val).take 12
def early16 (i : Fin 2) (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (early15 i z a b) c.val).take 12
def early17 (i : Fin 2) (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (early16 i z a b c) d.val).take 11

def EarlyProfile (i b c : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  i=1 ∧ b=0 ∧ c=0 ∧
  q14=[17,12,12,16,15,3,0,5,13,13,16,9] ∧
  q15=[8,11,6,10,13,9,3,5,9,8,11,6] ∧
  q16=[17,2,14,1,7,9,7,10,18,17,2,13] ∧
  q17=[10,7,6,8,16,16,8,10,17,10,6]

private def EarlyGate (i : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10+i.val=1 →
  ((early15 i z a b).getD 11 0+c.val)/10=0 →
  ((early17 i z a b c d).getD 10 0=1 ∨
    (early17 i z a b c d).getD 10 0=6) →
  EarlyProfile i.val b.val c.val
    (early14 i z a) (early15 i z a b) (early16 i z a b c) (early17 i z a b c d)

set_option synthInstance.maxSize 2048 in
private noncomputable instance (i b c : Nat) (q14 q15 q16 q17 : List Nat) :
    Decidable (EarlyProfile i b c q14 q15 q16 q17) := by
  unfold EarlyProfile
  infer_instance

private noncomputable instance (i : Fin 2) (z : Fin 19) (a b c d : Fin 2) :
    Decidable (EarlyGate i z a b c d) := by
  unfold EarlyGate
  infer_instance

private theorem early_0_00 : ∀ a b c d : Fin 2,
    EarlyGate 0 0 a b c d := by decide +kernel

private theorem early_0_01 : ∀ a b c d : Fin 2,
    EarlyGate 0 1 a b c d := by decide +kernel

private theorem early_0_02 : ∀ a b c d : Fin 2,
    EarlyGate 0 2 a b c d := by decide +kernel

private theorem early_0_03 : ∀ a b c d : Fin 2,
    EarlyGate 0 3 a b c d := by decide +kernel

private theorem early_0_04 : ∀ a b c d : Fin 2,
    EarlyGate 0 4 a b c d := by decide +kernel

private theorem early_0_05 : ∀ a b c d : Fin 2,
    EarlyGate 0 5 a b c d := by decide +kernel

private theorem early_0_06 : ∀ a b c d : Fin 2,
    EarlyGate 0 6 a b c d := by decide +kernel

private theorem early_0_07 : ∀ a b c d : Fin 2,
    EarlyGate 0 7 a b c d := by decide +kernel

private theorem early_0_08 : ∀ a b c d : Fin 2,
    EarlyGate 0 8 a b c d := by decide +kernel

private theorem early_0_09 : ∀ a b c d : Fin 2,
    EarlyGate 0 9 a b c d := by decide +kernel

private theorem early_0_10 : ∀ a b c d : Fin 2,
    EarlyGate 0 10 a b c d := by decide +kernel

private theorem early_0_11 : ∀ a b c d : Fin 2,
    EarlyGate 0 11 a b c d := by decide +kernel

private theorem early_0_12 : ∀ a b c d : Fin 2,
    EarlyGate 0 12 a b c d := by decide +kernel

private theorem early_0_13 : ∀ a b c d : Fin 2,
    EarlyGate 0 13 a b c d := by decide +kernel

private theorem early_0_14 : ∀ a b c d : Fin 2,
    EarlyGate 0 14 a b c d := by decide +kernel

private theorem early_0_15 : ∀ a b c d : Fin 2,
    EarlyGate 0 15 a b c d := by decide +kernel

private theorem early_0_16 : ∀ a b c d : Fin 2,
    EarlyGate 0 16 a b c d := by decide +kernel

private theorem early_0_17 : ∀ a b c d : Fin 2,
    EarlyGate 0 17 a b c d := by decide +kernel

private theorem early_0_18 : ∀ a b c d : Fin 2,
    EarlyGate 0 18 a b c d := by decide +kernel

private theorem early_1_00 : ∀ a b c d : Fin 2,
    EarlyGate 1 0 a b c d := by decide +kernel

private theorem early_1_01 : ∀ a b c d : Fin 2,
    EarlyGate 1 1 a b c d := by decide +kernel

private theorem early_1_02 : ∀ a b c d : Fin 2,
    EarlyGate 1 2 a b c d := by decide +kernel

private theorem early_1_03 : ∀ a b c d : Fin 2,
    EarlyGate 1 3 a b c d := by decide +kernel

private theorem early_1_04 : ∀ a b c d : Fin 2,
    EarlyGate 1 4 a b c d := by decide +kernel

private theorem early_1_05 : ∀ a b c d : Fin 2,
    EarlyGate 1 5 a b c d := by decide +kernel

private theorem early_1_06 : ∀ a b c d : Fin 2,
    EarlyGate 1 6 a b c d := by decide +kernel

private theorem early_1_07 : ∀ a b c d : Fin 2,
    EarlyGate 1 7 a b c d := by decide +kernel

private theorem early_1_08 : ∀ a b c d : Fin 2,
    EarlyGate 1 8 a b c d := by decide +kernel

private theorem early_1_09 : ∀ a b c d : Fin 2,
    EarlyGate 1 9 a b c d := by decide +kernel

private theorem early_1_10 : ∀ a b c d : Fin 2,
    EarlyGate 1 10 a b c d := by decide +kernel

private theorem early_1_11 : ∀ a b c d : Fin 2,
    EarlyGate 1 11 a b c d := by decide +kernel

private theorem early_1_12 : ∀ a b c d : Fin 2,
    EarlyGate 1 12 a b c d := by decide +kernel

private theorem early_1_13 : ∀ a b c d : Fin 2,
    EarlyGate 1 13 a b c d := by decide +kernel

private theorem early_1_14 : ∀ a b c d : Fin 2,
    EarlyGate 1 14 a b c d := by decide +kernel

private theorem early_1_15 : ∀ a b c d : Fin 2,
    EarlyGate 1 15 a b c d := by decide +kernel

private theorem early_1_16 : ∀ a b c d : Fin 2,
    EarlyGate 1 16 a b c d := by decide +kernel

private theorem early_1_17 : ∀ a b c d : Fin 2,
    EarlyGate 1 17 a b c d := by decide +kernel

private theorem early_1_18 : ∀ a b c d : Fin 2,
    EarlyGate 1 18 a b c d := by decide +kernel

theorem early_certificate (i : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (gate13 : (z.val+a.val)/10+i.val=1)
    (gate15 : ((early15 i z a b).getD 11 0+c.val)/10=0)
    (target : (early17 i z a b c d).getD 10 0=1 ∨
      (early17 i z a b c d).getD 10 0=6) :
    EarlyProfile i.val b.val c.val
      (early14 i z a) (early15 i z a b) (early16 i z a b c) (early17 i z a b c d) := by
  have icases : i=(0 : Fin 2) ∨ i=(1 : Fin 2) := by
    have bound := i.isLt
    simp only [Fin.ext_iff]
    omega
  rcases icases with rfl | rfl
  ·
    have cover : z∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
      have bound := z.isLt
      simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
    rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact early_0_00 a b c d gate13 gate15 target
    · exact early_0_01 a b c d gate13 gate15 target
    · exact early_0_02 a b c d gate13 gate15 target
    · exact early_0_03 a b c d gate13 gate15 target
    · exact early_0_04 a b c d gate13 gate15 target
    · exact early_0_05 a b c d gate13 gate15 target
    · exact early_0_06 a b c d gate13 gate15 target
    · exact early_0_07 a b c d gate13 gate15 target
    · exact early_0_08 a b c d gate13 gate15 target
    · exact early_0_09 a b c d gate13 gate15 target
    · exact early_0_10 a b c d gate13 gate15 target
    · exact early_0_11 a b c d gate13 gate15 target
    · exact early_0_12 a b c d gate13 gate15 target
    · exact early_0_13 a b c d gate13 gate15 target
    · exact early_0_14 a b c d gate13 gate15 target
    · exact early_0_15 a b c d gate13 gate15 target
    · exact early_0_16 a b c d gate13 gate15 target
    · exact early_0_17 a b c d gate13 gate15 target
    · exact early_0_18 a b c d gate13 gate15 target
  ·
    have cover : z∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
      have bound := z.isLt
      simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
    rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact early_1_00 a b c d gate13 gate15 target
    · exact early_1_01 a b c d gate13 gate15 target
    · exact early_1_02 a b c d gate13 gate15 target
    · exact early_1_03 a b c d gate13 gate15 target
    · exact early_1_04 a b c d gate13 gate15 target
    · exact early_1_05 a b c d gate13 gate15 target
    · exact early_1_06 a b c d gate13 gate15 target
    · exact early_1_07 a b c d gate13 gate15 target
    · exact early_1_08 a b c d gate13 gate15 target
    · exact early_1_09 a b c d gate13 gate15 target
    · exact early_1_10 a b c d gate13 gate15 target
    · exact early_1_11 a b c d gate13 gate15 target
    · exact early_1_12 a b c d gate13 gate15 target
    · exact early_1_13 a b c d gate13 gate15 target
    · exact early_1_14 a b c d gate13 gate15 target
    · exact early_1_15 a b c d gate13 gate15 target
    · exact early_1_16 a b c d gate13 gate15 target
    · exact early_1_17 a b c d gate13 gate15 target
    · exact early_1_18 a b c d gate13 gate15 target

theorem low14 (l : Fin 2) :
    (norm [17,12,12,16,15,3,0,5,13,13,16,9] l.val).2=1 := by
  have lowCases : l.val=0 ∨ l.val=1 := by
    have bound := l.isLt
    omega
  rcases lowCases with h | h <;> rw [h] <;> rfl

#print axioms previous_middle_ten_zero
#print axioms previous_early_ten
#print axioms rejected_late_gate_control
#print axioms previous_return_fifteen
#print axioms late_certificate
#print axioms middle_certificate
#print axioms middle_source
#print axioms early_certificate
#print axioms low14
end W20ScalarT240.Terminal13ReturnTenLow19Closed
