import P196.W20ScalarT240.Terminal17SixteenSeventhClosed

namespace W20ScalarT240.Terminal13SevenElevenEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (x : Nat) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,9,x] a.val).take 8

def row15 (x : Nat) (a b : Fin 2) : List Nat :=
  (step 14 (row14 x a) b.val).take 8

def row16 (x : Nat) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 x a b) c.val).take 8

def row17 (x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 x a b c) d.val).take 7

def Profile (x a b c d e : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  (x=9 ∧ a=1 ∧ c=1 ∧ e=1 ∧
    q14=[17,12,12,16,15,3,0,0] ∧ q15=[8,11,6,10,13,9,3,0] ∧
    q16=[17,2,14,1,7,9,7,1] ∧ q17=[10,7,6,8,16,16,8]) ∨
  (x=10 ∧ a=1 ∧ c=0 ∧ e=1 ∧
    q14=[17,12,12,16,15,3,0,2] ∧ q15=[8,11,6,10,13,9,3,2] ∧
    q16=[17,2,14,1,7,9,7,4] ∧ q17=[10,7,6,8,16,16,11]) ∨
  (x=11 ∧ a=1 ∧ c=1 ∧ d=0 ∧ e=0 ∧
    q14=[17,12,12,16,15,3,0,4] ∧ q15=[8,11,6,10,13,9,3,4] ∧
    q16=[17,2,14,1,7,9,7,9] ∧ q17=[10,7,6,8,16,16,16]) ∨
  (x=12 ∧ a=0 ∧ c=0 ∧ e=1 ∧
    q14=[17,12,12,16,15,3,0,5] ∧ q15=[8,11,6,10,13,9,3,5] ∧
    q16=[17,2,14,1,7,9,7,10] ∧ q17=[10,7,6,8,16,16,8])

def FourPairCover (x a : Nat) : Prop :=
  (x=9 ∧ a=1) ∨ (x=10 ∧ a=1) ∨ (x=11 ∧ a=1) ∨ (x=12 ∧ a=0)

def CutModes (x h : Nat) : Prop :=
  (h=0 ∧ (x=9 ∨ x=12)) ∨ (h=1 ∧ (x=10 ∨ x=11))

private def Gate (x : Nat) (a b c d e : Fin 2) : Prop :=
  (x+a.val)/10=1 →
  ((row15 x a b).getD 7 0+c.val)/10=0 →
  Terminal17SixteenSeventhClosed.ThreePairCover ((row17 x a b c d).getD 6 0) e.val →
  (x=12 → a.val=0) →
  Profile x a.val b.val c.val d.val e.val
    (row14 x a) (row15 x a b) (row16 x a b c) (row17 x a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Nat) (a b c d e : Fin 2) :
    Decidable (Gate x a b c d e) := by
  unfold Gate Profile Terminal17SixteenSeventhClosed.ThreePairCover
  infer_instance

private theorem at_nine : ∀ a b c d e : Fin 2, Gate 9 a b c d e := by
  decide +kernel

private theorem at_ten : ∀ a b c d e : Fin 2, Gate 10 a b c d e := by
  decide +kernel

private theorem at_eleven : ∀ a b c d e : Fin 2, Gate 11 a b c d e := by
  decide +kernel

private theorem at_twelve : ∀ a b c d e : Fin 2, Gate 12 a b c d e := by
  decide +kernel

theorem certificate (x : Nat) (a b c d e : Fin 2)
    (lo : 9≤x) (hi : x≤12)
    (gate13 : (x+a.val)/10=1)
    (gate15 : ((row15 x a b).getD 7 0+c.val)/10=0)
    (prior : Terminal17SixteenSeventhClosed.ThreePairCover
      ((row17 x a b c d).getD 6 0) e.val)
    (twelve : x=12 → a.val=0) :
    Profile x a.val b.val c.val d.val e.val
      (row14 x a) (row15 x a b) (row16 x a b c) (row17 x a b c d) := by
  have hx : x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
  rcases hx with rfl | rfl | rfl | rfl
  · exact at_nine a b c d e gate13 gate15 prior twelve
  · exact at_ten a b c d e gate13 gate15 prior twelve
  · exact at_eleven a b c d e gate13 gate15 prior twelve
  · exact at_twelve a b c d e gate13 gate15 prior twelve

theorem profile_pairs (x a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (h : Profile x a b c d e q14 q15 q16 q17) : FourPairCover x a := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩))

theorem profile_cut_modes (x a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (h : Profile x a b c d e q14 q15 q16 q17) :
    CutModes x ((q17.getD 6 0+e)/10) := by
  rcases h with h | h | h | h
  · rcases h with ⟨rfl,_ha,_hc,rfl,_q14,_q15,_q16,rfl⟩
    exact Or.inl ⟨rfl,Or.inl rfl⟩
  · rcases h with ⟨rfl,_ha,_hc,rfl,_q14,_q15,_q16,rfl⟩
    exact Or.inr ⟨rfl,Or.inl rfl⟩
  · rcases h with ⟨rfl,_ha,_hc,_hd,rfl,_q14,_q15,_q16,rfl⟩
    exact Or.inr ⟨rfl,Or.inr rfl⟩
  · rcases h with ⟨rfl,_ha,_hc,rfl,_q14,_q15,_q16,rfl⟩
    exact Or.inl ⟨rfl,Or.inr rfl⟩

#print axioms certificate
#print axioms profile_pairs
#print axioms profile_cut_modes
end W20ScalarT240.Terminal13SevenElevenEighth
