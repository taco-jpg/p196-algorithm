import P196.W20ScalarT240.Terminal13ReturnSevenEleventhAlgebra

namespace W20ScalarT240.Terminal13TenFourteenNinth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem middle_ten (v a b c d : Nat) (q18 q19 q20 q21 : List Nat)
    (p : Terminal13ReturnSevenEleventh.MiddleProfile v a b c d q18 q19 q20 q21)
    (hv : v=10) (hc : c=1) :
    q18=[1,15,12,17,13,13,18,1,16,1] ∧
    q19=[6,7,9,11,12,8,13,10,8,8] ∧
    q20=[12,15,9,3,5,18,7,1,17,17] ∧
    q21=[9,5,13,8,14,16,8,9,16] := by
  rcases p.2.2 with low | ten | fourteen0 | fourteen1
  · omega
  · obtain ⟨_,_,h18,h19,h20,h21⟩ := ten
    exact ⟨h18,h19,by simpa only [hc] using h20,by simpa only [hc] using h21⟩
  · omega
  · omega

theorem return_sixteen (z a c e : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal13ReturnSevenEleventh.ReturnProfile z a c e q22 q23 q24 q25)
    (hz : z=16) :
    c=1 ∧ e=1 ∧
    q22=[18,11,6,18,9,13,18,9,12] ∧
    q23=[16,11,8,15,9,4,13,9,3] ∧
    q24=[14,3,18,10,9,10,6,9,8] ∧
    q25=[8,12,10,1,1,7,15,17] := by
  rcases p.2 with p11 | p12 | p13 | p14 | p15 | p16
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact p16.2

def late26 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,15,17,w.val] a.val).take 9
def late27 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 26 (late26 w a) b.val).take 9
def late28 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 27 (late27 w a b) c.val).take 9
def late29 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 28 (late28 w a b c) d.val).take 8

def LateProfile (w a c : Nat) (q26 q27 q28 q29 : List Nat) : Prop :=
  ((w=12 ∧ a=0 ∧ q26=[17,5,1,3,2,15,11,16,5]) ∨
   (w=16 ∧ a=1 ∧ q26=[17,5,1,3,2,15,11,16,14])) ∧
  c=0 ∧ q27=[14,13,6,4,5,8,8,9,12] ∧
  q28=[9,7,13,8,10,16,17,9,4] ∧ q29=[17,11,12,9,8,15,7,14]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (w a c : Nat) (q26 q27 q28 q29 : List Nat) :
    Decidable (LateProfile w a c q26 q27 q28 q29) := by
  unfold LateProfile
  infer_instance

private def LateGate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=1 →
  ((late27 w a b).getD 8 0+c.val)/10=1 →
  ((late28 w a b c).getD 8 0+d.val)/10=0 →
  (late29 w a b c d).getD 7 0=14 →
  LateProfile w.val a.val c.val
    (late26 w a) (late27 w a b) (late28 w a b c) (late29 w a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (LateGate w a b c d) := by
  unfold LateGate
  infer_instance

private theorem late_00 : ∀ a b c d : Fin 2,
    LateGate 0 a b c d := by decide +kernel

private theorem late_01 : ∀ a b c d : Fin 2,
    LateGate 1 a b c d := by decide +kernel

private theorem late_02 : ∀ a b c d : Fin 2,
    LateGate 2 a b c d := by decide +kernel

private theorem late_03 : ∀ a b c d : Fin 2,
    LateGate 3 a b c d := by decide +kernel

private theorem late_04 : ∀ a b c d : Fin 2,
    LateGate 4 a b c d := by decide +kernel

private theorem late_05 : ∀ a b c d : Fin 2,
    LateGate 5 a b c d := by decide +kernel

private theorem late_06 : ∀ a b c d : Fin 2,
    LateGate 6 a b c d := by decide +kernel

private theorem late_07 : ∀ a b c d : Fin 2,
    LateGate 7 a b c d := by decide +kernel

private theorem late_08 : ∀ a b c d : Fin 2,
    LateGate 8 a b c d := by decide +kernel

private theorem late_09 : ∀ a b c d : Fin 2,
    LateGate 9 a b c d := by decide +kernel

private theorem late_10 : ∀ a b c d : Fin 2,
    LateGate 10 a b c d := by decide +kernel

private theorem late_11 : ∀ a b c d : Fin 2,
    LateGate 11 a b c d := by decide +kernel

private theorem late_12 : ∀ a b c d : Fin 2,
    LateGate 12 a b c d := by decide +kernel

private theorem late_13 : ∀ a b c d : Fin 2,
    LateGate 13 a b c d := by decide +kernel

private theorem late_14 : ∀ a b c d : Fin 2,
    LateGate 14 a b c d := by decide +kernel

private theorem late_15 : ∀ a b c d : Fin 2,
    LateGate 15 a b c d := by decide +kernel

private theorem late_16 : ∀ a b c d : Fin 2,
    LateGate 16 a b c d := by decide +kernel

private theorem late_17 : ∀ a b c d : Fin 2,
    LateGate 17 a b c d := by decide +kernel

private theorem late_18 : ∀ a b c d : Fin 2,
    LateGate 18 a b c d := by decide +kernel

theorem late_certificate (w : Fin 19) (a b c d : Fin 2)
    (gate25 : (w.val+a.val)/10=1)
    (gate27 : ((late27 w a b).getD 8 0+c.val)/10=1)
    (gate28 : ((late28 w a b c).getD 8 0+d.val)/10=0)
    (value29 : (late29 w a b c d).getD 7 0=14) :
    LateProfile w.val a.val c.val
      (late26 w a) (late27 w a b) (late28 w a b c) (late29 w a b c d) := by
  have cover : w∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := w.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact late_00 a b c d gate25 gate27 gate28 value29
  · exact late_01 a b c d gate25 gate27 gate28 value29
  · exact late_02 a b c d gate25 gate27 gate28 value29
  · exact late_03 a b c d gate25 gate27 gate28 value29
  · exact late_04 a b c d gate25 gate27 gate28 value29
  · exact late_05 a b c d gate25 gate27 gate28 value29
  · exact late_06 a b c d gate25 gate27 gate28 value29
  · exact late_07 a b c d gate25 gate27 gate28 value29
  · exact late_08 a b c d gate25 gate27 gate28 value29
  · exact late_09 a b c d gate25 gate27 gate28 value29
  · exact late_10 a b c d gate25 gate27 gate28 value29
  · exact late_11 a b c d gate25 gate27 gate28 value29
  · exact late_12 a b c d gate25 gate27 gate28 value29
  · exact late_13 a b c d gate25 gate27 gate28 value29
  · exact late_14 a b c d gate25 gate27 gate28 value29
  · exact late_15 a b c d gate25 gate27 gate28 value29
  · exact late_16 a b c d gate25 gate27 gate28 value29
  · exact late_17 a b c d gate25 gate27 gate28 value29
  · exact late_18 a b c d gate25 gate27 gate28 value29

def early22 (p : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,16,p.val] a.val).take 10
def early23 (p : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (early22 p a) b.val).take 10
def early24 (p : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (early23 p a b) c.val).take 10
def early25 (p : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (early24 p a b c) d.val).take 9

def EarlyProfile (p a c : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  p=8 ∧ a=1 ∧ c=0 ∧
  q22=[18,11,6,18,9,13,18,9,12,18] ∧
  q23=[16,11,8,15,9,4,13,9,3,12] ∧
  q24=[14,3,18,10,9,10,6,9,8,4] ∧ q25=[8,12,10,1,1,7,15,17,12]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (p a c : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (EarlyProfile p a c q22 q23 q24 q25) := by
  unfold EarlyProfile
  infer_instance

private def EarlyGate (p : Fin 19) (a b c d : Fin 2) : Prop :=
  (p.val+a.val)/10=0 →
  ((early23 p a b).getD 9 0+c.val)/10=1 →
  ((early25 p a b c d).getD 8 0=12 ∨ (early25 p a b c d).getD 8 0=16) →
  EarlyProfile p.val a.val c.val
    (early22 p a) (early23 p a b) (early24 p a b c) (early25 p a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (p : Fin 19) (a b c d : Fin 2) :
    Decidable (EarlyGate p a b c d) := by
  unfold EarlyGate
  infer_instance

private theorem early_00 : ∀ a b c d : Fin 2,
    EarlyGate 0 a b c d := by decide +kernel

private theorem early_01 : ∀ a b c d : Fin 2,
    EarlyGate 1 a b c d := by decide +kernel

private theorem early_02 : ∀ a b c d : Fin 2,
    EarlyGate 2 a b c d := by decide +kernel

private theorem early_03 : ∀ a b c d : Fin 2,
    EarlyGate 3 a b c d := by decide +kernel

private theorem early_04 : ∀ a b c d : Fin 2,
    EarlyGate 4 a b c d := by decide +kernel

private theorem early_05 : ∀ a b c d : Fin 2,
    EarlyGate 5 a b c d := by decide +kernel

private theorem early_06 : ∀ a b c d : Fin 2,
    EarlyGate 6 a b c d := by decide +kernel

private theorem early_07 : ∀ a b c d : Fin 2,
    EarlyGate 7 a b c d := by decide +kernel

private theorem early_08 : ∀ a b c d : Fin 2,
    EarlyGate 8 a b c d := by decide +kernel

private theorem early_09 : ∀ a b c d : Fin 2,
    EarlyGate 9 a b c d := by decide +kernel

private theorem early_10 : ∀ a b c d : Fin 2,
    EarlyGate 10 a b c d := by decide +kernel

private theorem early_11 : ∀ a b c d : Fin 2,
    EarlyGate 11 a b c d := by decide +kernel

private theorem early_12 : ∀ a b c d : Fin 2,
    EarlyGate 12 a b c d := by decide +kernel

private theorem early_13 : ∀ a b c d : Fin 2,
    EarlyGate 13 a b c d := by decide +kernel

private theorem early_14 : ∀ a b c d : Fin 2,
    EarlyGate 14 a b c d := by decide +kernel

private theorem early_15 : ∀ a b c d : Fin 2,
    EarlyGate 15 a b c d := by decide +kernel

private theorem early_16 : ∀ a b c d : Fin 2,
    EarlyGate 16 a b c d := by decide +kernel

private theorem early_17 : ∀ a b c d : Fin 2,
    EarlyGate 17 a b c d := by decide +kernel

private theorem early_18 : ∀ a b c d : Fin 2,
    EarlyGate 18 a b c d := by decide +kernel

theorem early_certificate (p : Fin 19) (a b c d : Fin 2)
    (gate21 : (p.val+a.val)/10=0)
    (gate23 : ((early23 p a b).getD 9 0+c.val)/10=1)
    (values25 : (early25 p a b c d).getD 8 0=12 ∨
      (early25 p a b c d).getD 8 0=16) :
    EarlyProfile p.val a.val c.val
      (early22 p a) (early23 p a b) (early24 p a b c) (early25 p a b c d) := by
  have cover : p∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := p.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact early_00 a b c d gate21 gate23 values25
  · exact early_01 a b c d gate21 gate23 values25
  · exact early_02 a b c d gate21 gate23 values25
  · exact early_03 a b c d gate21 gate23 values25
  · exact early_04 a b c d gate21 gate23 values25
  · exact early_05 a b c d gate21 gate23 values25
  · exact early_06 a b c d gate21 gate23 values25
  · exact early_07 a b c d gate21 gate23 values25
  · exact early_08 a b c d gate21 gate23 values25
  · exact early_09 a b c d gate21 gate23 values25
  · exact early_10 a b c d gate21 gate23 values25
  · exact early_11 a b c d gate21 gate23 values25
  · exact early_12 a b c d gate21 gate23 values25
  · exact early_13 a b c d gate21 gate23 values25
  · exact early_14 a b c d gate21 gate23 values25
  · exact early_15 a b c d gate21 gate23 values25
  · exact early_16 a b c d gate21 gate23 values25
  · exact early_17 a b c d gate21 gate23 values25
  · exact early_18 a b c d gate21 gate23 values25

#print axioms middle_ten
#print axioms return_sixteen
#print axioms late_certificate
#print axioms early_certificate
end W20ScalarT240.Terminal13TenFourteenNinth
