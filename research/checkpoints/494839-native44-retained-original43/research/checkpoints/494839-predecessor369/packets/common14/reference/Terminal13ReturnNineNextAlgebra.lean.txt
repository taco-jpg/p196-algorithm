import P196.W20ScalarT240.Terminal13ReturnSevenEleventhAlgebra

namespace W20ScalarT240.Terminal13ReturnNineNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem previous_early_nine (y a c e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (p : Terminal13ReturnSevenEleventh.EarlyCases y a c e q14 q15 q16 q17)
    (nine : q17.getD 9 0=9) :
    c=1 ∧ e=1 ∧ ((y=13 ∧ a=0) ∨ (y=17 ∧ a=1)) ∧
    q15=[8,11,6,10,13,9,3,5,9,8,10] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,1] ∧
    q17=[10,7,6,8,16,16,8,10,17,9] := by
  rcases p with p | p | p | p
  · rcases p with ⟨hy,ha,hc,he,_,h15,h16,h17⟩
    exact ⟨hc,he,Or.inl ⟨hy,ha⟩,h15,h16,h17⟩
  · rcases p with ⟨hy,ha,hc,he,_,h15,h16,h17⟩
    exact ⟨hc,he,Or.inr ⟨hy,ha⟩,h15,h16,h17⟩
  · have h17 := p.2.2.2.2.2.2.2
    rw [h17] at nine
    change 10=9 at nine
    omega
  · have h17 := p.2.2.2.2.2.2.2
    rw [h17] at nine
    change 10=9 at nine
    omega

def early14 (i : Fin 2) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,9,12,6,6,13+4*i.val,z.val] a.val).take 12
def early15 (i : Fin 2) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (early14 i z a) b.val).take 12
def early16 (i : Fin 2) (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (early15 i z a b) c.val).take 12
def early17 (i : Fin 2) (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (early16 i z a b c) d.val).take 11

def EarlyCases (c d e : Nat) (q15 q16 q17 : List Nat) : Prop :=
  (c=1 ∧ e=1 ∧
    q15=[8,11,6,10,13,9,3,5,9,8,10,13] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,1,8] ∧
    q17=[10,7,6,8,16,16,8,10,17,9,9]) ∨
  (c=0 ∧ d=0 ∧
    q15=[8,11,6,10,13,9,3,5,9,8,10,14] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,1,9] ∧
    q17=[10,7,6,8,16,16,8,10,17,9,10]) ∨
  (c=0 ∧ d=1 ∧
    q15=[8,11,6,10,13,9,3,5,9,8,10,14] ∧
    q16=[17,2,14,1,7,9,7,10,18,17,1,9] ∧
    q17=[10,7,6,8,16,16,8,10,17,9,11])

set_option synthInstance.maxSize 8192 in
private noncomputable instance (c d e : Nat) (q15 q16 q17 : List Nat) :
    Decidable (EarlyCases c d e q15 q16 q17) := by
  unfold EarlyCases
  infer_instance

private def EarlyGate (i : Fin 2) (z : Fin 19) (a b c d e : Fin 2) : Prop :=
  (z.val+a.val)/10=i.val →
  ((early15 i z a b).getD 11 0+c.val)/10=1 →
  ((early17 i z a b c d).getD 10 0+e.val)/10=1 →
  EarlyCases c.val d.val e.val
    (early15 i z a b) (early16 i z a b c) (early17 i z a b c d)

private noncomputable instance (i : Fin 2) (z : Fin 19) (a b c d e : Fin 2) :
    Decidable (EarlyGate i z a b c d e) := by
  unfold EarlyGate
  infer_instance

private theorem early_00 : ∀ i a b c d e : Fin 2,
    EarlyGate i 0 a b c d e := by decide +kernel

private theorem early_01 : ∀ i a b c d e : Fin 2,
    EarlyGate i 1 a b c d e := by decide +kernel

private theorem early_02 : ∀ i a b c d e : Fin 2,
    EarlyGate i 2 a b c d e := by decide +kernel

private theorem early_03 : ∀ i a b c d e : Fin 2,
    EarlyGate i 3 a b c d e := by decide +kernel

private theorem early_04 : ∀ i a b c d e : Fin 2,
    EarlyGate i 4 a b c d e := by decide +kernel

private theorem early_05 : ∀ i a b c d e : Fin 2,
    EarlyGate i 5 a b c d e := by decide +kernel

private theorem early_06 : ∀ i a b c d e : Fin 2,
    EarlyGate i 6 a b c d e := by decide +kernel

private theorem early_07 : ∀ i a b c d e : Fin 2,
    EarlyGate i 7 a b c d e := by decide +kernel

private theorem early_08 : ∀ i a b c d e : Fin 2,
    EarlyGate i 8 a b c d e := by decide +kernel

private theorem early_09 : ∀ i a b c d e : Fin 2,
    EarlyGate i 9 a b c d e := by decide +kernel

private theorem early_10 : ∀ i a b c d e : Fin 2,
    EarlyGate i 10 a b c d e := by decide +kernel

private theorem early_11 : ∀ i a b c d e : Fin 2,
    EarlyGate i 11 a b c d e := by decide +kernel

private theorem early_12 : ∀ i a b c d e : Fin 2,
    EarlyGate i 12 a b c d e := by decide +kernel

private theorem early_13 : ∀ i a b c d e : Fin 2,
    EarlyGate i 13 a b c d e := by decide +kernel

private theorem early_14 : ∀ i a b c d e : Fin 2,
    EarlyGate i 14 a b c d e := by decide +kernel

private theorem early_15 : ∀ i a b c d e : Fin 2,
    EarlyGate i 15 a b c d e := by decide +kernel

private theorem early_16 : ∀ i a b c d e : Fin 2,
    EarlyGate i 16 a b c d e := by decide +kernel

private theorem early_17 : ∀ i a b c d e : Fin 2,
    EarlyGate i 17 a b c d e := by decide +kernel

private theorem early_18 : ∀ i a b c d e : Fin 2,
    EarlyGate i 18 a b c d e := by decide +kernel

theorem early_certificate (i : Fin 2) (z : Fin 19) (a b c d e : Fin 2)
    (gate13 : (z.val+a.val)/10=i.val)
    (gate15 : ((early15 i z a b).getD 11 0+c.val)/10=1)
    (gate17 : ((early17 i z a b c d).getD 10 0+e.val)/10=1) :
    EarlyCases c.val d.val e.val
      (early15 i z a b) (early16 i z a b c) (early17 i z a b c d) := by
  have cover : z∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := z.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact early_00 i a b c d e gate13 gate15 gate17
  · exact early_01 i a b c d e gate13 gate15 gate17
  · exact early_02 i a b c d e gate13 gate15 gate17
  · exact early_03 i a b c d e gate13 gate15 gate17
  · exact early_04 i a b c d e gate13 gate15 gate17
  · exact early_05 i a b c d e gate13 gate15 gate17
  · exact early_06 i a b c d e gate13 gate15 gate17
  · exact early_07 i a b c d e gate13 gate15 gate17
  · exact early_08 i a b c d e gate13 gate15 gate17
  · exact early_09 i a b c d e gate13 gate15 gate17
  · exact early_10 i a b c d e gate13 gate15 gate17
  · exact early_11 i a b c d e gate13 gate15 gate17
  · exact early_12 i a b c d e gate13 gate15 gate17
  · exact early_13 i a b c d e gate13 gate15 gate17
  · exact early_14 i a b c d e gate13 gate15 gate17
  · exact early_15 i a b c d e gate13 gate15 gate17
  · exact early_16 i a b c d e gate13 gate15 gate17
  · exact early_17 i a b c d e gate13 gate15 gate17
  · exact early_18 i a b c d e gate13 gate15 gate17

theorem early_values (c d e : Nat) (q15 q16 q17 : List Nat)
    (p : EarlyCases c d e q15 q16 q17) :
    q17.getD 10 0=9 ∨ q17.getD 10 0=10 ∨ q17.getD 10 0=11 := by
  rcases p with p | p | p
  · rw [p.2.2.2.2]
    exact Or.inl rfl
  · rw [p.2.2.2.2]
    exact Or.inr (Or.inl rfl)
  · rw [p.2.2.2.2]
    exact Or.inr (Or.inr rfl)

def middle18 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16,8,10,17,9,x.val] a.val).take 11
def middle19 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (middle18 x a) b.val).take 11
def middle20 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (middle19 x a b) c.val).take 11
def middle21 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (middle20 x a b c) d.val).take 10

def MiddleCases (x a c d e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (x=9 ∧ a=1 ∧
    q18=[1,15,12,17,13,13,18,1,16,0,0] ∧
    q19=[6,7,9,11,12,8,13,10,8,7,0] ∧
    q20=[12,15,9,3,5,18,7,1,17,14,c] ∧
    q21=[9,5,13,8,14,16,8,9,13,5+c]) ∨
  (x=10 ∧ a=0 ∧
    q18=[1,15,12,17,13,13,18,1,16,0,1] ∧
    q19=[6,7,9,11,12,8,13,10,8,7,1] ∧
    q20=[12,15,9,3,5,18,7,1,17,14,2+c] ∧
    q21=[9,5,13,8,14,16,8,9,13,7+c]) ∨
  (x=10 ∧ a=1 ∧ c=0 ∧ e=0 ∧
    q18=[1,15,12,17,13,13,18,1,16,0,2] ∧
    q19=[6,7,9,11,12,8,13,10,8,7,2] ∧
    q20=[12,15,9,3,5,18,7,1,17,14,4] ∧
    q21=[9,5,13,8,14,16,8,9,13,9]) ∨
  (x=11 ∧ a=1 ∧ c=1 ∧
    q18=[1,15,12,17,13,13,18,1,16,0,4] ∧
    q19=[6,7,9,11,12,8,13,10,8,7,4] ∧
    q20=[12,15,9,3,5,18,7,1,17,14,9] ∧
    q21=[9,5,13,8,14,16,8,9,13,4+d])

def MiddleProfile (x a c d e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (q19.getD 10 0+c)/10=0 ∧ MiddleCases x a c d e q18 q19 q20 q21

set_option synthInstance.maxSize 8192 in
private noncomputable instance (x a c d e : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (MiddleCases x a c d e q18 q19 q20 q21) := by
  unfold MiddleCases
  infer_instance

private noncomputable instance (x a c d e : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (MiddleProfile x a c d e q18 q19 q20 q21) := by
  unfold MiddleProfile
  infer_instance

private def MiddleGate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((middle21 x a b c d).getD 9 0+e.val)/10=0 →
  MiddleProfile x.val a.val c.val d.val e.val
    (middle18 x a) (middle19 x a b) (middle20 x a b c) (middle21 x a b c d)

private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (MiddleGate x a b c d e) := by
  unfold MiddleGate
  infer_instance

private theorem middle_nine : ∀ a b c d e : Fin 2,
    MiddleGate 9 a b c d e := by decide +kernel
private theorem middle_ten : ∀ a b c d e : Fin 2,
    MiddleGate 10 a b c d e := by decide +kernel
private theorem middle_eleven : ∀ a b c d e : Fin 2,
    MiddleGate 11 a b c d e := by decide +kernel

theorem middle_certificate (x : Fin 19) (a b c d e : Fin 2)
    (hx : x.val=9 ∨ x.val=10 ∨ x.val=11)
    (gate17 : (x.val+a.val)/10=1)
    (gate21 : ((middle21 x a b c d).getD 9 0+e.val)/10=0) :
    MiddleProfile x.val a.val c.val d.val e.val
      (middle18 x a) (middle19 x a b) (middle20 x a b c) (middle21 x a b c d) := by
  have choice : x=(9 : Fin 19) ∨ x=(10 : Fin 19) ∨ x=(11 : Fin 19) := by
    rcases hx with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases choice with rfl | rfl | rfl
  · exact middle_nine a b c d e gate17 gate21
  · exact middle_ten a b c d e gate17 gate21
  · exact middle_eleven a b c d e gate17 gate21

theorem middle_eleven_high (x a c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (p : MiddleProfile x a c d e q18 q19 q20 q21) (eleven : x=11) : a=1 := by
  rcases p.2 with p | p | p | p
  · omega
  · omega
  · omega
  · exact p.2.1

theorem middle_refined_ports (x a c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (p : MiddleProfile x a c d e q18 q19 q20 q21)
    (small : x=9 ∨ x=10) (one : a=1) :
    (x=9 ∧ q21=[9,5,13,8,14,16,8,9,13,5+c]) ∨
    (x=10 ∧ c=0 ∧ e=0 ∧ q21=[9,5,13,8,14,16,8,9,13,9]) := by
  rcases p.2 with p | p | p | p
  · exact Or.inl ⟨p.1,p.2.2.2.2.2⟩
  · omega
  · exact Or.inr ⟨p.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.2.2.2⟩
  · omega

theorem low15 (l : Fin 2) :
    (norm [8,11,6,10,13,9,3,5,9,8,10,14] l.val).2=1 := by
  have choice : l=(0 : Fin 2) ∨ l=(1 : Fin 2) := by
    have bound := l.isLt
    simp only [Fin.ext_iff]
    omega
  rcases choice with rfl | rfl <;> decide +kernel

theorem low16 (l : Fin 2) :
    (norm [17,2,14,1,7,9,7,10,18,17,1,9] l.val).2=0 := by
  have choice : l=(0 : Fin 2) ∨ l=(1 : Fin 2) := by
    have bound := l.isLt
    simp only [Fin.ext_iff]
    omega
  rcases choice with rfl | rfl <;> decide +kernel

#print axioms previous_early_nine
#print axioms early_certificate
#print axioms early_values
#print axioms middle_certificate
#print axioms middle_eleven_high
#print axioms middle_refined_ports
#print axioms low15
#print axioms low16
end W20ScalarT240.Terminal13ReturnNineNext
