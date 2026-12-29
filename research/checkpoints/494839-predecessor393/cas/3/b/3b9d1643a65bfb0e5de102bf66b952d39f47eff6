import P196.W20ScalarT240.Terminal13ReturnSevenEleventhAlgebra

namespace W20ScalarT240.Terminal13TenEleventhJoined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def out18 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16,8,10,17,10,x.val] a.val).take 11
def out19 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (out18 x a) b.val).take 11
def out20 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (out19 x a b) c.val).take 11
def out21 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (out20 x a b c) d.val).take 10

def LowSources (x a b : Nat) (q18 : List Nat) : Prop :=
  (x=4 ∧ a=0 ∧ b=0 ∧ q18=[1,15,12,17,13,13,18,1,16,1,9]) ∨
  (x=9 ∧ a=0 ∧ b=0 ∧ q18=[1,15,12,17,13,13,18,1,16,1,9]) ∨
  (x=8 ∧ a=1 ∧ q18=[1,15,12,17,13,13,18,1,16,1,18])

def OutProfile (x a b c d : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (c=1 ∧ d=1 ∧
    q19=[6,7,9,11,12,8,13,10,8,8,9] ∧
    q20=[12,15,9,3,5,18,7,1,17,17,9]) ∨
  (c=0 ∧ LowSources x a b q18 ∧
    q19=[6,7,9,11,12,8,13,10,8,8,10] ∧
    q20=[12,15,9,3,5,18,7,1,17,17,0] ∧
    q21=[9,5,13,8,14,16,8,9,16,8])

set_option synthInstance.maxSize 8192 in
private noncomputable instance (x a b c d : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (OutProfile x a b c d q18 q19 q20 q21) := by
  unfold OutProfile LowSources
  infer_instance

private def OutGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((out19 x a b).getD 10 0+c.val)/10=1 →
  (out21 x a b c d).getD 9 0=8 →
  OutProfile x.val a.val b.val c.val d.val
    (out18 x a) (out19 x a b) (out20 x a b c) (out21 x a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (OutGate x a b c d) := by
  unfold OutGate
  infer_instance

private theorem out_00 : ∀ a b c d : Fin 2,
    OutGate 0 a b c d := by decide +kernel

private theorem out_01 : ∀ a b c d : Fin 2,
    OutGate 1 a b c d := by decide +kernel

private theorem out_02 : ∀ a b c d : Fin 2,
    OutGate 2 a b c d := by decide +kernel

private theorem out_03 : ∀ a b c d : Fin 2,
    OutGate 3 a b c d := by decide +kernel

private theorem out_04 : ∀ a b c d : Fin 2,
    OutGate 4 a b c d := by decide +kernel

private theorem out_05 : ∀ a b c d : Fin 2,
    OutGate 5 a b c d := by decide +kernel

private theorem out_06 : ∀ a b c d : Fin 2,
    OutGate 6 a b c d := by decide +kernel

private theorem out_07 : ∀ a b c d : Fin 2,
    OutGate 7 a b c d := by decide +kernel

private theorem out_08 : ∀ a b c d : Fin 2,
    OutGate 8 a b c d := by decide +kernel

private theorem out_09 : ∀ a b c d : Fin 2,
    OutGate 9 a b c d := by decide +kernel

private theorem out_10 : ∀ a b c d : Fin 2,
    OutGate 10 a b c d := by decide +kernel

private theorem out_11 : ∀ a b c d : Fin 2,
    OutGate 11 a b c d := by decide +kernel

private theorem out_12 : ∀ a b c d : Fin 2,
    OutGate 12 a b c d := by decide +kernel

private theorem out_13 : ∀ a b c d : Fin 2,
    OutGate 13 a b c d := by decide +kernel

private theorem out_14 : ∀ a b c d : Fin 2,
    OutGate 14 a b c d := by decide +kernel

private theorem out_15 : ∀ a b c d : Fin 2,
    OutGate 15 a b c d := by decide +kernel

private theorem out_16 : ∀ a b c d : Fin 2,
    OutGate 16 a b c d := by decide +kernel

private theorem out_17 : ∀ a b c d : Fin 2,
    OutGate 17 a b c d := by decide +kernel

private theorem out_18 : ∀ a b c d : Fin 2,
    OutGate 18 a b c d := by decide +kernel

theorem out_certificate (x : Fin 19) (a b c d : Fin 2)
    (gate17 : (x.val+a.val)/10=0)
    (gate19 : ((out19 x a b).getD 10 0+c.val)/10=1)
    (value21 : (out21 x a b c d).getD 9 0=8) :
    OutProfile x.val a.val b.val c.val d.val
      (out18 x a) (out19 x a b) (out20 x a b c) (out21 x a b c d) := by
  have cover : x∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := x.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact out_00 a b c d gate17 gate19 value21
  · exact out_01 a b c d gate17 gate19 value21
  · exact out_02 a b c d gate17 gate19 value21
  · exact out_03 a b c d gate17 gate19 value21
  · exact out_04 a b c d gate17 gate19 value21
  · exact out_05 a b c d gate17 gate19 value21
  · exact out_06 a b c d gate17 gate19 value21
  · exact out_07 a b c d gate17 gate19 value21
  · exact out_08 a b c d gate17 gate19 value21
  · exact out_09 a b c d gate17 gate19 value21
  · exact out_10 a b c d gate17 gate19 value21
  · exact out_11 a b c d gate17 gate19 value21
  · exact out_12 a b c d gate17 gate19 value21
  · exact out_13 a b c d gate17 gate19 value21
  · exact out_14 a b c d gate17 gate19 value21
  · exact out_15 a b c d gate17 gate19 value21
  · exact out_16 a b c d gate17 gate19 value21
  · exact out_17 a b c d gate17 gate19 value21
  · exact out_18 a b c d gate17 gate19 value21

theorem low19 : ∀ l : Fin 2,
    (norm [6,7,9,11,12,8,13,10,8,8,9] l.val).2=0 := by
  decide +kernel

theorem low20 : ∀ l : Fin 2,
    (norm [12,15,9,3,5,18,7,1,17,17,9] l.val).2=1 := by
  decide +kernel

theorem low17 : ∀ l : Fin 2,
    (norm [10,7,6,8,16,16,8,10,17,10,9] l.val).2=1 := by
  decide +kernel

theorem low18 : ∀ l : Fin 2,
    (norm [1,15,12,17,13,13,18,1,16,1,9] l.val).2=0 := by
  decide +kernel

theorem early_low (y a c e : Nat) (q14 q15 q16 q17 : List Nat)
    (p : Terminal13ReturnSevenEleventh.EarlyCases y a c e q14 q15 q16 q17)
    (he : e=0) :
    c=0 ∧ q15=[8,11,6,10,13,9,3,5,9,8,11] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,2] ∧
    ((y=13 ∧ a=1 ∧ q14=[17,12,12,16,15,3,0,5,13,13,7]) ∨
     (y=18 ∧ a=0 ∧ q14=[17,12,12,16,15,3,0,5,13,13,16])) := by
  rcases p with first | second | third | fourth
  · omega
  · omega
  · obtain ⟨hy,ha,hc,_,h14,h15,h16,_⟩ := third
    exact ⟨hc,h15,h16,Or.inl ⟨hy,ha,h14⟩⟩
  · obtain ⟨hy,ha,hc,_,h14,h15,h16,_⟩ := fourth
    exact ⟨hc,h15,h16,Or.inr ⟨hy,ha,h14⟩⟩

def incoming15 (i : Fin 2) (u : Fin 19) (b : Fin 2) : List Nat :=
  (step 14 [17,12,12,16,15,3,0,5,13,13,7+9*i.val,u.val] b.val).take 12

theorem incoming_lower : ∀ (i : Fin 2) (u : Fin 19) (b : Fin 2),
    6≤(incoming15 i u b).getD 11 0 := by
  decide +kernel

def tail16 (v : Fin 19) (c : Fin 2) : List Nat :=
  (step 15 [8,11,6,10,13,9,3,5,9,8,11,v.val] c.val).take 12
def tail17 (v : Fin 19) (c d : Fin 2) : List Nat :=
  (step 16 (tail16 v c) d.val).take 11

private def TailGate (v : Fin 19) (c d : Fin 2) : Prop :=
  6≤v.val → (v.val+c.val)/10=0 →
  ((tail17 v c d).getD 10 0=4 ∨ (tail17 v c d).getD 10 0=8) →
  v.val=7 ∧ c.val=0 ∧
  tail16 v c=[17,2,14,1,7,9,7,10,18,17,2,15] ∧
  tail17 v c d=[10,7,6,8,16,16,8,10,17,10,8]

private noncomputable instance (v : Fin 19) (c d : Fin 2) :
    Decidable (TailGate v c d) := by
  unfold TailGate
  infer_instance

private theorem tail_checked : ∀ (v : Fin 19) (c d : Fin 2), TailGate v c d := by
  decide +kernel

theorem tail_certificate (v : Fin 19) (c d : Fin 2)
    (lower : 6≤v.val) (gate15 : (v.val+c.val)/10=0)
    (values17 : (tail17 v c d).getD 10 0=4 ∨ (tail17 v c d).getD 10 0=8) :
    v.val=7 ∧ c.val=0 ∧
    tail16 v c=[17,2,14,1,7,9,7,10,18,17,2,15] ∧
    tail17 v c d=[10,7,6,8,16,16,8,10,17,10,8] :=
  tail_checked v c d lower gate15 values17

#print axioms out_certificate
#print axioms low19
#print axioms low20
#print axioms low17
#print axioms low18
#print axioms early_low
#print axioms incoming_lower
#print axioms tail_certificate
end W20ScalarT240.Terminal13TenEleventhJoined
