import P196.W20ScalarT240.Terminal25TenElevenFourthAlgebra
namespace W20ScalarT240.Terminal25OtherFourth
open ExceptionalPrefix Terminal76Boundary Terminal25TenElevenFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sourceThird (j : Fin 3) : Nat := [14,15,16].getD j.val 0

def Profile (v x a c d h : Nat) (q26 q27 q28 q29 : List Nat) : Prop :=
  (v=14 ∧ h=1 ∧
    ((x=11 ∧ a=0 ∧ c=0 ∧ q26=[17,5,10,3] ∧ q27=[14,13,6,4] ∧
      q28=[9,7,13,8] ∧ q29=[17,11,12]) ∨
     (x=13 ∧ a=0 ∧ c=1 ∧ q26=[17,5,10,7] ∧ q27=[14,13,6,8] ∧
      q28=[9,7,13,17] ∧ q29=[17,11,12]) ∨
     (x=13 ∧ a=1 ∧ c=0 ∧ q26=[17,5,10,8] ∧ q27=[14,13,6,9] ∧
      q28=[9,7,13,18] ∧ q29=[17,11,13]) ∨
     (x=15 ∧ a=1 ∧ c=0 ∧ q26=[17,5,10,12] ∧ q27=[14,13,6,4] ∧
      q28=[9,7,13,8] ∧ q29=[17,11,12]) ∨
     (x=17 ∧ a=1 ∧ c=1 ∧ q26=[17,5,10,16] ∧ q27=[14,13,6,8] ∧
      q28=[9,7,13,17] ∧ q29=[17,11,12]) ∨
     (x=18 ∧ a=0 ∧ c=0 ∧ q26=[17,5,10,17] ∧ q27=[14,13,6,9] ∧
      q28=[9,7,13,18] ∧ q29=[17,11,13]))) ∨
  (v=15 ∧ c=1 ∧ d=0 ∧ h=0 ∧
    ((x=12 ∧ a=1 ∧ q26=[17,5,12,6]) ∨
     (x=17 ∧ a=0 ∧ q26=[17,5,12,15])) ∧
    q27=[14,13,8,9] ∧ q28=[9,7,18,9] ∧ q29=[17,16,8])

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v x a c d h : Nat) (q26 q27 q28 q29 : List Nat) :
    Decidable (Profile v x a c d h q26 q27 q28 q29) := by
  unfold Profile
  infer_instance

def Gate (j : Fin 3) (x : Fin 19) (a b c d h : Fin 2) : Prop :=
  Terminal25TripleFuture.Entry (sourceThird j) ((x.val+a.val)/10)
    ((row29 (sourceThird j) x.val a.val b.val c.val d.val).getD 1 0) h.val →
  RelativeThird h.val
    ((row29 (sourceThird j) x.val a.val b.val c.val d.val).getD 2 0) →
  Profile (sourceThird j) x.val a.val c.val d.val h.val
    (row26 (sourceThird j) x.val a.val) (row27 (sourceThird j) x.val a.val b.val)
    (row28 (sourceThird j) x.val a.val b.val c.val)
    (row29 (sourceThird j) x.val a.val b.val c.val d.val)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j : Fin 3) (x : Fin 19) (a b c d h : Fin 2) :
    Decidable (Gate j x a b c d h) := by
  unfold Gate Terminal25TripleFuture.Entry RelativeThird
  infer_instance

private theorem cell_0_0 : ∀ a b c d h : Fin 2, Gate 0 0 a b c d h := by
  decide +kernel

private theorem cell_0_1 : ∀ a b c d h : Fin 2, Gate 0 1 a b c d h := by
  decide +kernel

private theorem cell_0_2 : ∀ a b c d h : Fin 2, Gate 0 2 a b c d h := by
  decide +kernel

private theorem cell_0_3 : ∀ a b c d h : Fin 2, Gate 0 3 a b c d h := by
  decide +kernel

private theorem cell_0_4 : ∀ a b c d h : Fin 2, Gate 0 4 a b c d h := by
  decide +kernel

private theorem cell_0_5 : ∀ a b c d h : Fin 2, Gate 0 5 a b c d h := by
  decide +kernel

private theorem cell_0_6 : ∀ a b c d h : Fin 2, Gate 0 6 a b c d h := by
  decide +kernel

private theorem cell_0_7 : ∀ a b c d h : Fin 2, Gate 0 7 a b c d h := by
  decide +kernel

private theorem cell_0_8 : ∀ a b c d h : Fin 2, Gate 0 8 a b c d h := by
  decide +kernel

private theorem cell_0_9 : ∀ a b c d h : Fin 2, Gate 0 9 a b c d h := by
  decide +kernel

private theorem cell_0_10 : ∀ a b c d h : Fin 2, Gate 0 10 a b c d h := by
  decide +kernel

private theorem cell_0_11 : ∀ a b c d h : Fin 2, Gate 0 11 a b c d h := by
  decide +kernel

private theorem cell_0_12 : ∀ a b c d h : Fin 2, Gate 0 12 a b c d h := by
  decide +kernel

private theorem cell_0_13 : ∀ a b c d h : Fin 2, Gate 0 13 a b c d h := by
  decide +kernel

private theorem cell_0_14 : ∀ a b c d h : Fin 2, Gate 0 14 a b c d h := by
  decide +kernel

private theorem cell_0_15 : ∀ a b c d h : Fin 2, Gate 0 15 a b c d h := by
  decide +kernel

private theorem cell_0_16 : ∀ a b c d h : Fin 2, Gate 0 16 a b c d h := by
  decide +kernel

private theorem cell_0_17 : ∀ a b c d h : Fin 2, Gate 0 17 a b c d h := by
  decide +kernel

private theorem cell_0_18 : ∀ a b c d h : Fin 2, Gate 0 18 a b c d h := by
  decide +kernel

private theorem cell_1_0 : ∀ a b c d h : Fin 2, Gate 1 0 a b c d h := by
  decide +kernel

private theorem cell_1_1 : ∀ a b c d h : Fin 2, Gate 1 1 a b c d h := by
  decide +kernel

private theorem cell_1_2 : ∀ a b c d h : Fin 2, Gate 1 2 a b c d h := by
  decide +kernel

private theorem cell_1_3 : ∀ a b c d h : Fin 2, Gate 1 3 a b c d h := by
  decide +kernel

private theorem cell_1_4 : ∀ a b c d h : Fin 2, Gate 1 4 a b c d h := by
  decide +kernel

private theorem cell_1_5 : ∀ a b c d h : Fin 2, Gate 1 5 a b c d h := by
  decide +kernel

private theorem cell_1_6 : ∀ a b c d h : Fin 2, Gate 1 6 a b c d h := by
  decide +kernel

private theorem cell_1_7 : ∀ a b c d h : Fin 2, Gate 1 7 a b c d h := by
  decide +kernel

private theorem cell_1_8 : ∀ a b c d h : Fin 2, Gate 1 8 a b c d h := by
  decide +kernel

private theorem cell_1_9 : ∀ a b c d h : Fin 2, Gate 1 9 a b c d h := by
  decide +kernel

private theorem cell_1_10 : ∀ a b c d h : Fin 2, Gate 1 10 a b c d h := by
  decide +kernel

private theorem cell_1_11 : ∀ a b c d h : Fin 2, Gate 1 11 a b c d h := by
  decide +kernel

private theorem cell_1_12 : ∀ a b c d h : Fin 2, Gate 1 12 a b c d h := by
  decide +kernel

private theorem cell_1_13 : ∀ a b c d h : Fin 2, Gate 1 13 a b c d h := by
  decide +kernel

private theorem cell_1_14 : ∀ a b c d h : Fin 2, Gate 1 14 a b c d h := by
  decide +kernel

private theorem cell_1_15 : ∀ a b c d h : Fin 2, Gate 1 15 a b c d h := by
  decide +kernel

private theorem cell_1_16 : ∀ a b c d h : Fin 2, Gate 1 16 a b c d h := by
  decide +kernel

private theorem cell_1_17 : ∀ a b c d h : Fin 2, Gate 1 17 a b c d h := by
  decide +kernel

private theorem cell_1_18 : ∀ a b c d h : Fin 2, Gate 1 18 a b c d h := by
  decide +kernel

private theorem cell_2_0 : ∀ a b c d h : Fin 2, Gate 2 0 a b c d h := by
  decide +kernel

private theorem cell_2_1 : ∀ a b c d h : Fin 2, Gate 2 1 a b c d h := by
  decide +kernel

private theorem cell_2_2 : ∀ a b c d h : Fin 2, Gate 2 2 a b c d h := by
  decide +kernel

private theorem cell_2_3 : ∀ a b c d h : Fin 2, Gate 2 3 a b c d h := by
  decide +kernel

private theorem cell_2_4 : ∀ a b c d h : Fin 2, Gate 2 4 a b c d h := by
  decide +kernel

private theorem cell_2_5 : ∀ a b c d h : Fin 2, Gate 2 5 a b c d h := by
  decide +kernel

private theorem cell_2_6 : ∀ a b c d h : Fin 2, Gate 2 6 a b c d h := by
  decide +kernel

private theorem cell_2_7 : ∀ a b c d h : Fin 2, Gate 2 7 a b c d h := by
  decide +kernel

private theorem cell_2_8 : ∀ a b c d h : Fin 2, Gate 2 8 a b c d h := by
  decide +kernel

private theorem cell_2_9 : ∀ a b c d h : Fin 2, Gate 2 9 a b c d h := by
  decide +kernel

private theorem cell_2_10 : ∀ a b c d h : Fin 2, Gate 2 10 a b c d h := by
  decide +kernel

private theorem cell_2_11 : ∀ a b c d h : Fin 2, Gate 2 11 a b c d h := by
  decide +kernel

private theorem cell_2_12 : ∀ a b c d h : Fin 2, Gate 2 12 a b c d h := by
  decide +kernel

private theorem cell_2_13 : ∀ a b c d h : Fin 2, Gate 2 13 a b c d h := by
  decide +kernel

private theorem cell_2_14 : ∀ a b c d h : Fin 2, Gate 2 14 a b c d h := by
  decide +kernel

private theorem cell_2_15 : ∀ a b c d h : Fin 2, Gate 2 15 a b c d h := by
  decide +kernel

private theorem cell_2_16 : ∀ a b c d h : Fin 2, Gate 2 16 a b c d h := by
  decide +kernel

private theorem cell_2_17 : ∀ a b c d h : Fin 2, Gate 2 17 a b c d h := by
  decide +kernel

private theorem cell_2_18 : ∀ a b c d h : Fin 2, Gate 2 18 a b c d h := by
  decide +kernel

private theorem part_0 (x : Fin 19) (a b c d h : Fin 2) : Gate 0 x a b c d h := by
  rcases x with ⟨x,hx⟩
  have cases_x : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases cases_x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_0_0 a b c d h
  · exact cell_0_1 a b c d h
  · exact cell_0_2 a b c d h
  · exact cell_0_3 a b c d h
  · exact cell_0_4 a b c d h
  · exact cell_0_5 a b c d h
  · exact cell_0_6 a b c d h
  · exact cell_0_7 a b c d h
  · exact cell_0_8 a b c d h
  · exact cell_0_9 a b c d h
  · exact cell_0_10 a b c d h
  · exact cell_0_11 a b c d h
  · exact cell_0_12 a b c d h
  · exact cell_0_13 a b c d h
  · exact cell_0_14 a b c d h
  · exact cell_0_15 a b c d h
  · exact cell_0_16 a b c d h
  · exact cell_0_17 a b c d h
  · exact cell_0_18 a b c d h

private theorem part_1 (x : Fin 19) (a b c d h : Fin 2) : Gate 1 x a b c d h := by
  rcases x with ⟨x,hx⟩
  have cases_x : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases cases_x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_1_0 a b c d h
  · exact cell_1_1 a b c d h
  · exact cell_1_2 a b c d h
  · exact cell_1_3 a b c d h
  · exact cell_1_4 a b c d h
  · exact cell_1_5 a b c d h
  · exact cell_1_6 a b c d h
  · exact cell_1_7 a b c d h
  · exact cell_1_8 a b c d h
  · exact cell_1_9 a b c d h
  · exact cell_1_10 a b c d h
  · exact cell_1_11 a b c d h
  · exact cell_1_12 a b c d h
  · exact cell_1_13 a b c d h
  · exact cell_1_14 a b c d h
  · exact cell_1_15 a b c d h
  · exact cell_1_16 a b c d h
  · exact cell_1_17 a b c d h
  · exact cell_1_18 a b c d h

private theorem part_2 (x : Fin 19) (a b c d h : Fin 2) : Gate 2 x a b c d h := by
  rcases x with ⟨x,hx⟩
  have cases_x : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases cases_x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_2_0 a b c d h
  · exact cell_2_1 a b c d h
  · exact cell_2_2 a b c d h
  · exact cell_2_3 a b c d h
  · exact cell_2_4 a b c d h
  · exact cell_2_5 a b c d h
  · exact cell_2_6 a b c d h
  · exact cell_2_7 a b c d h
  · exact cell_2_8 a b c d h
  · exact cell_2_9 a b c d h
  · exact cell_2_10 a b c d h
  · exact cell_2_11 a b c d h
  · exact cell_2_12 a b c d h
  · exact cell_2_13 a b c d h
  · exact cell_2_14 a b c d h
  · exact cell_2_15 a b c d h
  · exact cell_2_16 a b c d h
  · exact cell_2_17 a b c d h
  · exact cell_2_18 a b c d h

theorem certificate : ∀ j : Fin 3, ∀ x : Fin 19, ∀ a b c d h : Fin 2,
    Gate j x a b c d h := by
  intro j x a b c d h
  rcases j with ⟨j,hj⟩
  have cases_j : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases_j with rfl | rfl | rfl
  · exact part_0 x a b c d h
  · exact part_1 x a b c d h
  · exact part_2 x a b c d h

theorem profile_sixteen_excluded (x a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Profile 16 x a c d h q26 q27 q28 q29) : False := by
  rcases p with p | p <;> omega

theorem profile_fifteen_future (x a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Profile 15 x a c d h q26 q27 q28 q29) :
    c=1 ∧ d=0 ∧ h=0 ∧
    ((x=12 ∧ a=1) ∨ (x=17 ∧ a=0)) ∧
    q27=[14,13,8,9] ∧ q28=[9,7,18,9] ∧ q29=[17,16,8] := by
  rcases p with p | p
  · omega
  · obtain ⟨_,hc,hd,hh,choices,hq27,hq28,hq29⟩ := p
    refine ⟨hc,hd,hh,?_,hq27,hq28,hq29⟩
    rcases choices with q | q
    · exact Or.inl ⟨q.1,q.2.1⟩
    · exact Or.inr ⟨q.1,q.2.1⟩

#print axioms certificate
#print axioms profile_sixteen_excluded
#print axioms profile_fifteen_future
end W20ScalarT240.Terminal25OtherFourth
