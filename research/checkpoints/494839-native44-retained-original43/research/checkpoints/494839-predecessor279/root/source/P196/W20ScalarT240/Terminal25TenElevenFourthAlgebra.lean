import P196.W20ScalarT240.Terminal25TripleFutureAlgebra

namespace W20ScalarT240.Terminal25TenElevenFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (v x a : Nat) : List Nat :=
  (step 25 [8,12,v,x] a).take 4
def row27 (v x a b : Nat) : List Nat :=
  (step 26 (row26 v x a) b).take 4
def row28 (v x a b c : Nat) : List Nat :=
  (step 27 (row27 v x a b) c).take 4
def row29 (v x a b c d : Nat) : List Nat :=
  (step 28 (row28 v x a b c) d).take 3

def RelativeThird (h r : Nat) : Prop :=
  r=10*h+2 ∨ r=10*h+3 ∨ r=10*h+6 ∨ r=10*h+7 ∨ r=10*h+8

def TenSmallProfile (x a c h : Nat)
    (q26 q27 q28 q29 : List Nat) : Prop :=
  x=1 ∧ a=0 ∧ c=0 ∧ h=1 ∧
  q26=[17,5,1,3] ∧ q27=[14,13,6,4] ∧
  q28=[9,7,13,8] ∧ q29=[17,11,12]

def ElevenProfile (x a c d h : Nat)
    (q26 q27 q28 q29 : List Nat) : Prop :=
  ((x=2 ∧ a=1 ∧ q26=[17,5,3,6]) ∨
   (x=7 ∧ a=0 ∧ q26=[17,5,3,15])) ∧
  c=1 ∧ d=0 ∧ h=0 ∧ q27=[14,13,8,9] ∧
  q28=[9,7,18,9] ∧ q29=[17,16,8]

def TenSmallGate (x a b c d h : Fin 2) : Prop :=
  Terminal25TripleFuture.Entry 10 ((x.val+a.val)/10)
    ((row29 10 x.val a.val b.val c.val d.val).getD 1 0) h.val →
  RelativeThird h.val ((row29 10 x.val a.val b.val c.val d.val).getD 2 0) →
  TenSmallProfile x.val a.val c.val h.val
    (row26 10 x.val a.val) (row27 10 x.val a.val b.val)
    (row28 10 x.val a.val b.val c.val) (row29 10 x.val a.val b.val c.val d.val)

def ElevenGate (x : Fin 19) (a b c d h : Fin 2) : Prop :=
  Terminal25TripleFuture.Entry 11 ((x.val+a.val)/10)
    ((row29 11 x.val a.val b.val c.val d.val).getD 1 0) h.val →
  RelativeThird h.val ((row29 11 x.val a.val b.val c.val d.val).getD 2 0) →
  ElevenProfile x.val a.val c.val d.val h.val
    (row26 11 x.val a.val) (row27 11 x.val a.val b.val)
    (row28 11 x.val a.val b.val c.val) (row29 11 x.val a.val b.val c.val d.val)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x a b c d h : Fin 2) :
    Decidable (TenSmallGate x a b c d h) := by
  unfold TenSmallGate Terminal25TripleFuture.Entry RelativeThird TenSmallProfile
  infer_instance

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d h : Fin 2) :
    Decidable (ElevenGate x a b c d h) := by
  unfold ElevenGate Terminal25TripleFuture.Entry RelativeThird ElevenProfile
  infer_instance

theorem ten_small_certificate : ∀ x a b c d h : Fin 2,
    TenSmallGate x a b c d h := by
  decide +kernel

private theorem eleven_cell_0 : ∀ a b c d h : Fin 2,
    ElevenGate 0 a b c d h := by
  decide +kernel

private theorem eleven_cell_1 : ∀ a b c d h : Fin 2,
    ElevenGate 1 a b c d h := by
  decide +kernel

private theorem eleven_cell_2 : ∀ a b c d h : Fin 2,
    ElevenGate 2 a b c d h := by
  decide +kernel

private theorem eleven_cell_3 : ∀ a b c d h : Fin 2,
    ElevenGate 3 a b c d h := by
  decide +kernel

private theorem eleven_cell_4 : ∀ a b c d h : Fin 2,
    ElevenGate 4 a b c d h := by
  decide +kernel

private theorem eleven_cell_5 : ∀ a b c d h : Fin 2,
    ElevenGate 5 a b c d h := by
  decide +kernel

private theorem eleven_cell_6 : ∀ a b c d h : Fin 2,
    ElevenGate 6 a b c d h := by
  decide +kernel

private theorem eleven_cell_7 : ∀ a b c d h : Fin 2,
    ElevenGate 7 a b c d h := by
  decide +kernel

private theorem eleven_cell_8 : ∀ a b c d h : Fin 2,
    ElevenGate 8 a b c d h := by
  decide +kernel

private theorem eleven_cell_9 : ∀ a b c d h : Fin 2,
    ElevenGate 9 a b c d h := by
  decide +kernel

private theorem eleven_cell_10 : ∀ a b c d h : Fin 2,
    ElevenGate 10 a b c d h := by
  decide +kernel

private theorem eleven_cell_11 : ∀ a b c d h : Fin 2,
    ElevenGate 11 a b c d h := by
  decide +kernel

private theorem eleven_cell_12 : ∀ a b c d h : Fin 2,
    ElevenGate 12 a b c d h := by
  decide +kernel

private theorem eleven_cell_13 : ∀ a b c d h : Fin 2,
    ElevenGate 13 a b c d h := by
  decide +kernel

private theorem eleven_cell_14 : ∀ a b c d h : Fin 2,
    ElevenGate 14 a b c d h := by
  decide +kernel

private theorem eleven_cell_15 : ∀ a b c d h : Fin 2,
    ElevenGate 15 a b c d h := by
  decide +kernel

private theorem eleven_cell_16 : ∀ a b c d h : Fin 2,
    ElevenGate 16 a b c d h := by
  decide +kernel

private theorem eleven_cell_17 : ∀ a b c d h : Fin 2,
    ElevenGate 17 a b c d h := by
  decide +kernel

private theorem eleven_cell_18 : ∀ a b c d h : Fin 2,
    ElevenGate 18 a b c d h := by
  decide +kernel

theorem eleven_certificate : ∀ x : Fin 19, ∀ a b c d h : Fin 2,
    ElevenGate x a b c d h := by
  intro x a b c d h
  rcases x with ⟨x,hx⟩
  have cases_x : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases cases_x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eleven_cell_0 a b c d h
  · exact eleven_cell_1 a b c d h
  · exact eleven_cell_2 a b c d h
  · exact eleven_cell_3 a b c d h
  · exact eleven_cell_4 a b c d h
  · exact eleven_cell_5 a b c d h
  · exact eleven_cell_6 a b c d h
  · exact eleven_cell_7 a b c d h
  · exact eleven_cell_8 a b c d h
  · exact eleven_cell_9 a b c d h
  · exact eleven_cell_10 a b c d h
  · exact eleven_cell_11 a b c d h
  · exact eleven_cell_12 a b c d h
  · exact eleven_cell_13 a b c d h
  · exact eleven_cell_14 a b c d h
  · exact eleven_cell_15 a b c d h
  · exact eleven_cell_16 a b c d h
  · exact eleven_cell_17 a b c d h
  · exact eleven_cell_18 a b c d h

#print axioms ten_small_certificate
#print axioms eleven_certificate
end W20ScalarT240.Terminal25TenElevenFourth
