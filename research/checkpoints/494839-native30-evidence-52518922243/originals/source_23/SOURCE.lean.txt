import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13SevenElevenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row23 (u : Fin 19) (b : Fin 2) : List Nat :=
  (step 22 [18,11,6,18,9,13,18,9,12,18,u.val] b.val).take 11

def row24 (u : Fin 19) (b c : Fin 2) : List Nat :=
  (step 23 (row23 u b) c.val).take 11

def row25 (u : Fin 19) (b c d : Fin 2) : List Nat :=
  (step 24 (row24 u b c) d.val).take 10

private def Gate (u : Fin 19) (b c d e : Fin 2) : Prop :=
  ((row23 u b).getD 10 0+c.val)/10=0 →
  ((row25 u b c d).getD 9 0+e.val)/10=0 →
  False

set_option synthInstance.maxSize 8192 in
private noncomputable instance (u : Fin 19) (b c d e : Fin 2) :
    Decidable (Gate u b c d e) := by
  unfold Gate
  infer_instance

private theorem cell_00 : ∀ b c d e : Fin 2,
    Gate 0 b c d e := by decide +kernel

private theorem cell_01 : ∀ b c d e : Fin 2,
    Gate 1 b c d e := by decide +kernel

private theorem cell_02 : ∀ b c d e : Fin 2,
    Gate 2 b c d e := by decide +kernel

private theorem cell_03 : ∀ b c d e : Fin 2,
    Gate 3 b c d e := by decide +kernel

private theorem cell_04 : ∀ b c d e : Fin 2,
    Gate 4 b c d e := by decide +kernel

private theorem cell_05 : ∀ b c d e : Fin 2,
    Gate 5 b c d e := by decide +kernel

private theorem cell_06 : ∀ b c d e : Fin 2,
    Gate 6 b c d e := by decide +kernel

private theorem cell_07 : ∀ b c d e : Fin 2,
    Gate 7 b c d e := by decide +kernel

private theorem cell_08 : ∀ b c d e : Fin 2,
    Gate 8 b c d e := by decide +kernel

private theorem cell_09 : ∀ b c d e : Fin 2,
    Gate 9 b c d e := by decide +kernel

private theorem cell_10 : ∀ b c d e : Fin 2,
    Gate 10 b c d e := by decide +kernel

private theorem cell_11 : ∀ b c d e : Fin 2,
    Gate 11 b c d e := by decide +kernel

private theorem cell_12 : ∀ b c d e : Fin 2,
    Gate 12 b c d e := by decide +kernel

private theorem cell_13 : ∀ b c d e : Fin 2,
    Gate 13 b c d e := by decide +kernel

private theorem cell_14 : ∀ b c d e : Fin 2,
    Gate 14 b c d e := by decide +kernel

private theorem cell_15 : ∀ b c d e : Fin 2,
    Gate 15 b c d e := by decide +kernel

private theorem cell_16 : ∀ b c d e : Fin 2,
    Gate 16 b c d e := by decide +kernel

private theorem cell_17 : ∀ b c d e : Fin 2,
    Gate 17 b c d e := by decide +kernel

private theorem cell_18 : ∀ b c d e : Fin 2,
    Gate 18 b c d e := by decide +kernel

theorem certificate (u : Fin 19) (b c d e : Fin 2)
    (gate23 : ((row23 u b).getD 10 0+c.val)/10=0)
    (gate25 : ((row25 u b c d).getD 9 0+e.val)/10=0) : False := by
  have cover : u∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := u.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_00 b c d e gate23 gate25
  · exact cell_01 b c d e gate23 gate25
  · exact cell_02 b c d e gate23 gate25
  · exact cell_03 b c d e gate23 gate25
  · exact cell_04 b c d e gate23 gate25
  · exact cell_05 b c d e gate23 gate25
  · exact cell_06 b c d e gate23 gate25
  · exact cell_07 b c d e gate23 gate25
  · exact cell_08 b c d e gate23 gate25
  · exact cell_09 b c d e gate23 gate25
  · exact cell_10 b c d e gate23 gate25
  · exact cell_11 b c d e gate23 gate25
  · exact cell_12 b c d e gate23 gate25
  · exact cell_13 b c d e gate23 gate25
  · exact cell_14 b c d e gate23 gate25
  · exact cell_15 b c d e gate23 gate25
  · exact cell_16 b c d e gate23 gate25
  · exact cell_17 b c d e gate23 gate25
  · exact cell_18 b c d e gate23 gate25

#print axioms certificate
end W20ScalarT240.Terminal13SevenElevenClosed
