import P196.W20ScalarT240.Terminal25TenElevenFourthAlgebra
namespace W20ScalarT240.Terminal25TenFull
open Terminal25TenElevenFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Profile (x a c h : Nat) (q26 q27 q28 q29 : List Nat) : Prop :=
  h=1 ∧
  ((x=1 ∧ a=0 ∧ c=0 ∧ q26=[17,5,1,3] ∧ q27=[14,13,6,4] ∧ q28=[9,7,13,8] ∧ q29=[17,11,12]) ∨
   (x=3 ∧ a=0 ∧ c=1 ∧ q26=[17,5,1,7] ∧ q27=[14,13,6,8] ∧ q28=[9,7,13,17] ∧ q29=[17,11,12]) ∨
   (x=3 ∧ a=1 ∧ c=0 ∧ q26=[17,5,1,8] ∧ q27=[14,13,6,9] ∧ q28=[9,7,13,18] ∧ q29=[17,11,13]) ∨
   (x=5 ∧ a=1 ∧ c=0 ∧ q26=[17,5,1,12] ∧ q27=[14,13,6,4] ∧ q28=[9,7,13,8] ∧ q29=[17,11,12]) ∨
   (x=7 ∧ a=1 ∧ c=1 ∧ q26=[17,5,1,16] ∧ q27=[14,13,6,8] ∧ q28=[9,7,13,17] ∧ q29=[17,11,12]) ∨
   (x=8 ∧ a=0 ∧ c=0 ∧ q26=[17,5,1,17] ∧ q27=[14,13,6,9] ∧ q28=[9,7,13,18] ∧ q29=[17,11,13]))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x a c h : Nat) (q26 q27 q28 q29 : List Nat) :
    Decidable (Profile x a c h q26 q27 q28 q29) := by
  unfold Profile
  infer_instance

def Gate (i : Fin 17) (a b c d h : Fin 2) : Prop :=
  Terminal25TripleFuture.Entry 10 ((2+i.val+a.val)/10)
    ((row29 10 (2+i.val) a.val b.val c.val d.val).getD 1 0) h.val →
  RelativeThird h.val ((row29 10 (2+i.val) a.val b.val c.val d.val).getD 2 0) →
  Profile (2+i.val) a.val c.val h.val
    (row26 10 (2+i.val) a.val) (row27 10 (2+i.val) a.val b.val)
    (row28 10 (2+i.val) a.val b.val c.val) (row29 10 (2+i.val) a.val b.val c.val d.val)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i : Fin 17) (a b c d h : Fin 2) :
    Decidable (Gate i a b c d h) := by
  unfold Gate Terminal25TripleFuture.Entry RelativeThird
  infer_instance

private theorem cell_0 : ∀ a b c d h : Fin 2, Gate 0 a b c d h := by
  decide +kernel

private theorem cell_1 : ∀ a b c d h : Fin 2, Gate 1 a b c d h := by
  decide +kernel

private theorem cell_2 : ∀ a b c d h : Fin 2, Gate 2 a b c d h := by
  decide +kernel

private theorem cell_3 : ∀ a b c d h : Fin 2, Gate 3 a b c d h := by
  decide +kernel

private theorem cell_4 : ∀ a b c d h : Fin 2, Gate 4 a b c d h := by
  decide +kernel

private theorem cell_5 : ∀ a b c d h : Fin 2, Gate 5 a b c d h := by
  decide +kernel

private theorem cell_6 : ∀ a b c d h : Fin 2, Gate 6 a b c d h := by
  decide +kernel

private theorem cell_7 : ∀ a b c d h : Fin 2, Gate 7 a b c d h := by
  decide +kernel

private theorem cell_8 : ∀ a b c d h : Fin 2, Gate 8 a b c d h := by
  decide +kernel

private theorem cell_9 : ∀ a b c d h : Fin 2, Gate 9 a b c d h := by
  decide +kernel

private theorem cell_10 : ∀ a b c d h : Fin 2, Gate 10 a b c d h := by
  decide +kernel

private theorem cell_11 : ∀ a b c d h : Fin 2, Gate 11 a b c d h := by
  decide +kernel

private theorem cell_12 : ∀ a b c d h : Fin 2, Gate 12 a b c d h := by
  decide +kernel

private theorem cell_13 : ∀ a b c d h : Fin 2, Gate 13 a b c d h := by
  decide +kernel

private theorem cell_14 : ∀ a b c d h : Fin 2, Gate 14 a b c d h := by
  decide +kernel

private theorem cell_15 : ∀ a b c d h : Fin 2, Gate 15 a b c d h := by
  decide +kernel

private theorem cell_16 : ∀ a b c d h : Fin 2, Gate 16 a b c d h := by
  decide +kernel

theorem complement_certificate (i : Fin 17) (a b c d h : Fin 2) : Gate i a b c d h := by
  rcases i with ⟨i,hi⟩
  have cases_i : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 := by omega
  rcases cases_i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_0 a b c d h
  · exact cell_1 a b c d h
  · exact cell_2 a b c d h
  · exact cell_3 a b c d h
  · exact cell_4 a b c d h
  · exact cell_5 a b c d h
  · exact cell_6 a b c d h
  · exact cell_7 a b c d h
  · exact cell_8 a b c d h
  · exact cell_9 a b c d h
  · exact cell_10 a b c d h
  · exact cell_11 a b c d h
  · exact cell_12 a b c d h
  · exact cell_13 a b c d h
  · exact cell_14 a b c d h
  · exact cell_15 a b c d h
  · exact cell_16 a b c d h

private theorem of_small (x a c h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : TenSmallProfile x a c h q26 q27 q28 q29) :
    Profile x a c h q26 q27 q28 q29 := by
  obtain ⟨hx,ha,hc,hh,h26,h27,h28,h29⟩ := p
  exact ⟨hh,Or.inl ⟨hx,ha,hc,h26,h27,h28,h29⟩⟩

theorem certificate (x : Fin 19) (a b c d h : Fin 2)
    (entry : Terminal25TripleFuture.Entry 10 ((x.val+a.val)/10)
      ((row29 10 x.val a.val b.val c.val d.val).getD 1 0) h.val)
    (relative : RelativeThird h.val ((row29 10 x.val a.val b.val c.val d.val).getD 2 0)) :
    Profile x.val a.val c.val h.val
      (row26 10 x.val a.val) (row27 10 x.val a.val b.val)
      (row28 10 x.val a.val b.val c.val) (row29 10 x.val a.val b.val c.val d.val) := by
  by_cases small : x.val<2
  · let X : Fin 2 := ⟨x.val,small⟩
    exact of_small _ _ _ _ _ _ _ _ (ten_small_certificate X a b c d h entry relative)
  · have xb := x.isLt
    let I : Fin 17 := ⟨x.val-2,by omega⟩
    have xx : 2+I.val=x.val := by
      change 2+(x.val-2)=x.val
      omega
    have result := complement_certificate I a b c d h
      (by simpa only [xx] using entry) (by simpa only [xx] using relative)
    simpa only [xx] using result

theorem profile_return (x a c h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Profile x a c h q26 q27 q28 q29) :
    q29=[17,11,12] ∨ q29=[17,11,13] := by
  rcases p.2 with p | p | p | p | p | p
  · exact Or.inl p.2.2.2.2.2.2
  · exact Or.inl p.2.2.2.2.2.2
  · exact Or.inr p.2.2.2.2.2.2
  · exact Or.inl p.2.2.2.2.2.2
  · exact Or.inl p.2.2.2.2.2.2
  · exact Or.inr p.2.2.2.2.2.2

#print axioms complement_certificate
#print axioms certificate
#print axioms profile_return
end W20ScalarT240.Terminal25TenFull
