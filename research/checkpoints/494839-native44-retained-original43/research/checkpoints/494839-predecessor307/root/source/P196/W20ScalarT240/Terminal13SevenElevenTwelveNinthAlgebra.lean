import P196.W20ScalarT240.Terminal13SevenElevenEighthAlgebra

namespace W20ScalarT240.Terminal13SevenElevenTwelveNinth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seventh_eight_ports (r a b c d : Nat) (q18 q19 q20 q21 : List Nat)
    (h : Terminal17SixteenSeventh.Profile r 8 a b c d q18 q19 q20 q21) :
    a=1 ∧ c=1 := by
  rcases h with h | h
  · exact ⟨h.2.2.1,h.2.2.2.1⟩
  · rcases h.2.2.2.2.2 with h | h | h
    · have impossible : (8 : Nat)=11 := h.1
      cases impossible
    · have impossible : (8 : Nat)=14 := h.1
      cases impossible
    · have impossible : (8 : Nat)=16 := h.1
      cases impossible

theorem step17_eight_nine :
    (step 17 [10,7,6,8,16,16,8,9] 1).take 8=[1,15,12,17,13,13,18,9] := by
  decide +kernel

theorem step18_eight_nine : ∀ b : Fin 2,
    (step 18 [1,15,12,17,13,13,18,9] b.val).take 8=
      [6,7,9,11,12,8,13,8+b.val] := by
  decide +kernel

theorem prior_twelve_ports (x a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (h : Terminal13SevenElevenEighth.Profile x a b c d e q14 q15 q16 q17)
    (hx : x=12) : a=0 ∧ c=0 ∧ e=1 := by
  rcases h with h | h | h | h
  · have impossible : (9 : Nat)=12 := h.1.symm.trans hx
    cases impossible
  · have impossible : (10 : Nat)=12 := h.1.symm.trans hx
    cases impossible
  · have impossible : (11 : Nat)=12 := h.1.symm.trans hx
    cases impossible
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

def row14 (z : Nat) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,9,12,z] a.val).take 9

def row15 (z : Nat) (a b : Fin 2) : List Nat :=
  (step 14 (row14 z a) b.val).take 9

def row16 (z : Nat) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 z a b) c.val).take 9

def row17 (z : Nat) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 z a b c) d.val).take 8

def Profile (z a b c d e : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  (z=1 ∧ a=0 ∧ c=1 ∧ e=1 ∧
    q14=[17,12,12,16,15,3,0,5,3] ∧ q15=[8,11,6,10,13,9,3,5,8] ∧
    q16=[17,2,14,1,7,9,7,10,17] ∧ q17=[10,7,6,8,16,16,8,9]) ∨
  (z=5 ∧ a=1 ∧ c=1 ∧ e=1 ∧
    q14=[17,12,12,16,15,3,0,5,12] ∧ q15=[8,11,6,10,13,9,3,5,8] ∧
    q16=[17,2,14,1,7,9,7,10,17] ∧ q17=[10,7,6,8,16,16,8,9]) ∨
  (z=1 ∧ a=1 ∧ c=0 ∧
    q14=[17,12,12,16,15,3,0,5,4] ∧ q15=[8,11,6,10,13,9,3,5,9] ∧
    q16=[17,2,14,1,7,9,7,10,18] ∧ q17=[10,7,6,8,16,16,8,10]) ∨
  (z=6 ∧ a=0 ∧ c=0 ∧
    q14=[17,12,12,16,15,3,0,5,13] ∧ q15=[8,11,6,10,13,9,3,5,9] ∧
    q16=[17,2,14,1,7,9,7,10,18] ∧ q17=[10,7,6,8,16,16,8,10])

def ReducedProfile (z a c : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  c=0 ∧ q15=[8,11,6,10,13,9,3,5,9] ∧
  q16=[17,2,14,1,7,9,7,10,18] ∧ q17=[10,7,6,8,16,16,8,10] ∧
  ((z=1 ∧ a=1 ∧ q14=[17,12,12,16,15,3,0,5,4]) ∨
   (z=6 ∧ a=0 ∧ q14=[17,12,12,16,15,3,0,5,13]))

private def Gate (z : Nat) (a b c d e : Fin 2) : Prop :=
  (z+a.val)/10=0 →
  ((row15 z a b).getD 8 0+c.val)/10=0 →
  ((row17 z a b c d).getD 7 0+e.val)/10=1 →
  Profile z a.val b.val c.val d.val e.val
    (row14 z a) (row15 z a b) (row16 z a b c) (row17 z a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (z : Nat) (a b c d e : Fin 2) :
    Decidable (Gate z a b c d e) := by
  unfold Gate Profile
  infer_instance

private theorem at_zero : ∀ a b c d e : Fin 2, Gate 0 a b c d e := by
  decide +kernel
private theorem at_one : ∀ a b c d e : Fin 2, Gate 1 a b c d e := by
  decide +kernel
private theorem at_two : ∀ a b c d e : Fin 2, Gate 2 a b c d e := by
  decide +kernel
private theorem at_three : ∀ a b c d e : Fin 2, Gate 3 a b c d e := by
  decide +kernel
private theorem at_four : ∀ a b c d e : Fin 2, Gate 4 a b c d e := by
  decide +kernel
private theorem at_five : ∀ a b c d e : Fin 2, Gate 5 a b c d e := by
  decide +kernel
private theorem at_six : ∀ a b c d e : Fin 2, Gate 6 a b c d e := by
  decide +kernel
private theorem at_seven : ∀ a b c d e : Fin 2, Gate 7 a b c d e := by
  decide +kernel
private theorem at_eight : ∀ a b c d e : Fin 2, Gate 8 a b c d e := by
  decide +kernel
private theorem at_nine : ∀ a b c d e : Fin 2, Gate 9 a b c d e := by
  decide +kernel

private theorem source_bound (z a : Nat) (h : (z+a)/10=0) : z≤9 := by omega

private theorem source_cases (z : Nat) (h : z≤9) :
    z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 := by
  omega

theorem certificate (z : Nat) (a b c d e : Fin 2)
    (gate13 : (z+a.val)/10=0)
    (gate15 : ((row15 z a b).getD 8 0+c.val)/10=0)
    (gate17 : ((row17 z a b c d).getD 7 0+e.val)/10=1) :
    Profile z a.val b.val c.val d.val e.val
      (row14 z a) (row15 z a b) (row16 z a b c) (row17 z a b c d) := by
  have bound := source_bound z a.val gate13
  rcases source_cases z bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at_zero a b c d e gate13 gate15 gate17
  · exact at_one a b c d e gate13 gate15 gate17
  · exact at_two a b c d e gate13 gate15 gate17
  · exact at_three a b c d e gate13 gate15 gate17
  · exact at_four a b c d e gate13 gate15 gate17
  · exact at_five a b c d e gate13 gate15 gate17
  · exact at_six a b c d e gate13 gate15 gate17
  · exact at_seven a b c d e gate13 gate15 gate17
  · exact at_eight a b c d e gate13 gate15 gate17
  · exact at_nine a b c d e gate13 gate15 gate17

theorem profile_reduce (z a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (h : Profile z a b c d e q14 q15 q16 q17)
    (hn : q17≠[10,7,6,8,16,16,8,9]) : ReducedProfile z a c q14 q15 q16 q17 := by
  rcases h with h | h | h | h
  · exact False.elim (hn h.2.2.2.2.2.2.2)
  · exact False.elim (hn h.2.2.2.2.2.2.2)
  · rcases h with ⟨hz,ha,hc,q14h,q15h,q16h,q17h⟩
    exact ⟨hc,q15h,q16h,q17h,Or.inl ⟨hz,ha,q14h⟩⟩
  · rcases h with ⟨hz,ha,hc,q14h,q15h,q16h,q17h⟩
    exact ⟨hc,q15h,q16h,q17h,Or.inr ⟨hz,ha,q14h⟩⟩

theorem reduced_pairs (z a c : Nat) (q14 q15 q16 q17 : List Nat)
    (h : ReducedProfile z a c q14 q15 q16 q17) :
    (z=1 ∧ a=1) ∨ (z=6 ∧ a=0) := by
  rcases h.2.2.2.2 with h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr ⟨h.1,h.2.1⟩

#print axioms seventh_eight_ports
#print axioms step17_eight_nine
#print axioms step18_eight_nine
#print axioms prior_twelve_ports
#print axioms certificate
#print axioms profile_reduce
#print axioms reduced_pairs
end W20ScalarT240.Terminal13SevenElevenTwelveNinth
