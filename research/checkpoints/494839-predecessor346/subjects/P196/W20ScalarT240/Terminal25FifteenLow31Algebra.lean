import P196.W20ScalarT240.Terminal25TwoSevenHighProfileAlgebra

namespace W20ScalarT240.Terminal25FifteenLow31
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row31 (i : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 30 [15,4,5,9,18,5+4*i.val,x.val] a.val).take 7
def row32 (i : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 31 (row31 i x a) b.val).take 7
def row33 (i : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 32 (row32 i x a b) c.val).take 6

def SmallProfile (q33 : List Nat) : Prop :=
  q33=[10,1,2,11,9,q33.getD 5 0] ∧ q33.getD 5 0≤3

private def Gate (i : Fin 2) (x : Fin 19) (a b c : Fin 2) : Prop :=
  (i.val=1 → (x.val+a.val)/10=1) →
  ((row31 i x a).getD 6 0+b.val)/10=1 →
  (row33 i x a b c).getD 4 0=9 →
  SmallProfile (row33 i x a b c)

private noncomputable instance (i : Fin 2) (x : Fin 19) (a b c : Fin 2) :
    Decidable (Gate i x a b c) := by
  unfold Gate SmallProfile
  infer_instance

private theorem cell_00 : ∀ i a b c : Fin 2, Gate i 0 a b c := by
  decide +kernel

private theorem cell_01 : ∀ i a b c : Fin 2, Gate i 1 a b c := by
  decide +kernel

private theorem cell_02 : ∀ i a b c : Fin 2, Gate i 2 a b c := by
  decide +kernel

private theorem cell_03 : ∀ i a b c : Fin 2, Gate i 3 a b c := by
  decide +kernel

private theorem cell_04 : ∀ i a b c : Fin 2, Gate i 4 a b c := by
  decide +kernel

private theorem cell_05 : ∀ i a b c : Fin 2, Gate i 5 a b c := by
  decide +kernel

private theorem cell_06 : ∀ i a b c : Fin 2, Gate i 6 a b c := by
  decide +kernel

private theorem cell_07 : ∀ i a b c : Fin 2, Gate i 7 a b c := by
  decide +kernel

private theorem cell_08 : ∀ i a b c : Fin 2, Gate i 8 a b c := by
  decide +kernel

private theorem cell_09 : ∀ i a b c : Fin 2, Gate i 9 a b c := by
  decide +kernel

private theorem cell_10 : ∀ i a b c : Fin 2, Gate i 10 a b c := by
  decide +kernel

private theorem cell_11 : ∀ i a b c : Fin 2, Gate i 11 a b c := by
  decide +kernel

private theorem cell_12 : ∀ i a b c : Fin 2, Gate i 12 a b c := by
  decide +kernel

private theorem cell_13 : ∀ i a b c : Fin 2, Gate i 13 a b c := by
  decide +kernel

private theorem cell_14 : ∀ i a b c : Fin 2, Gate i 14 a b c := by
  decide +kernel

private theorem cell_15 : ∀ i a b c : Fin 2, Gate i 15 a b c := by
  decide +kernel

private theorem cell_16 : ∀ i a b c : Fin 2, Gate i 16 a b c := by
  decide +kernel

private theorem cell_17 : ∀ i a b c : Fin 2, Gate i 17 a b c := by
  decide +kernel

private theorem cell_18 : ∀ i a b c : Fin 2, Gate i 18 a b c := by
  decide +kernel

private theorem values19 : ∀ x : Fin 19,
    x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
  decide +kernel

theorem certificate (i : Fin 2) (x : Fin 19) (a b c : Fin 2)
    (gate30 : i.val=1 → (x.val+a.val)/10=1)
    (gate31 : ((row31 i x a).getD 6 0+b.val)/10=1)
    (nine : (row33 i x a b c).getD 4 0=9) :
    SmallProfile (row33 i x a b c) := by
  rcases values19 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_00 i a b c gate30 gate31 nine
  · exact cell_01 i a b c gate30 gate31 nine
  · exact cell_02 i a b c gate30 gate31 nine
  · exact cell_03 i a b c gate30 gate31 nine
  · exact cell_04 i a b c gate30 gate31 nine
  · exact cell_05 i a b c gate30 gate31 nine
  · exact cell_06 i a b c gate30 gate31 nine
  · exact cell_07 i a b c gate30 gate31 nine
  · exact cell_08 i a b c gate30 gate31 nine
  · exact cell_09 i a b c gate30 gate31 nine
  · exact cell_10 i a b c gate30 gate31 nine
  · exact cell_11 i a b c gate30 gate31 nine
  · exact cell_12 i a b c gate30 gate31 nine
  · exact cell_13 i a b c gate30 gate31 nine
  · exact cell_14 i a b c gate30 gate31 nine
  · exact cell_15 i a b c gate30 gate31 nine
  · exact cell_16 i a b c gate30 gate31 nine
  · exact cell_17 i a b c gate30 gate31 nine
  · exact cell_18 i a b c gate30 gate31 nine

theorem source_high_nine : ∀ b d : Fin 2,
    Terminal25TwoSevenHighProfile.row30 1 1 b 0 d 1=[15,4,5,9,18,9] := by
  decide +kernel

theorem source_high_five : ∀ b d : Fin 2,
    Terminal25TwoSevenHighProfile.row30 1 0 b 0 d 1=[15,4,5,9,18,5] := by
  decide +kernel

theorem source_low_rows : ∀ b d f h : Fin 2,
    Terminal25TwoSevenHighProfile.row29 1 1 b 1 d=[17,11,12,9,8,15] ∧
    Terminal25TwoSevenHighProfile.row30 1 1 b 1 d 0=[15,4,5,9,18,10] ∧
    Terminal25TwoSevenHighProfile.row31 1 1 b 1 d 0 f=[8,10,9,15,8,10] ∧
    Terminal25TwoSevenHighProfile.row32 1 1 b 1 d 0 f 0=[18,1,0,11,18,0] ∧
    Terminal25TwoSevenHighProfile.row33 1 1 b 1 d 0 f 0 h=[10,1,2,11,9] := by
  decide +kernel

#print axioms certificate
#print axioms source_high_nine
#print axioms source_high_five
#print axioms source_low_rows
end W20ScalarT240.Terminal25FifteenLow31
