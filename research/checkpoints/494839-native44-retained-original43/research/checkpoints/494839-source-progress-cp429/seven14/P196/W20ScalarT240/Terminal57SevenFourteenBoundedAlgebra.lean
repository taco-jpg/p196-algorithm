import P196.W20ScalarT240.Terminal57SevenFourthFifthAlgebra

namespace W20ScalarT240.Terminal57SevenFourteenBounded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (y : Nat) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,7,14,y] a.val).take 6
def row59 (y : Nat) (a b : Fin 2) : List Nat :=
  (step 58 (row58 y a) b.val).take 6
def row60 (y : Nat) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 y a b) c.val).take 6
def row61 (y : Nat) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 y a b c) d.val).take 5

theorem sixth58_image (y : Nat) (a : Fin 2) :
    (row58 y a).getD 5 0=(y+1)%10+(y+a.val)%10 := by
  rfl

/-- Only the two SAME quotient gates are used in this symbolic bound. -/
theorem source_range (y a b : Nat) (hy : y≤18) (ha : a≤1) (hb : b≤1)
    (first : (y+a)/10=1)
    (second : ((y+1)%10+(y+a)%10+b)/10=0) :
    9≤y ∧ y≤14 := by
  have lower : 9≤y := by omega
  have upper : y≤14 := by
    by_cases h : y≤14
    · exact h
    · have q1 : (y+1)/10=1 := by omega
      have h1 := Nat.mod_add_div (y+1) 10
      have h2 := Nat.mod_add_div (y+a) 10
      omega
  exact ⟨lower,upper⟩

def FourteenFields (a b c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  a=0 ∧ b=0 ∧ c=1 ∧
  q58=[16,18,14,15,9,9] ∧
  q59=[15,16,14,11,5,9] ∧
  q60=[11,14,10,3,12,9] ∧
  (q61=[7,6,4,6,2] ∨ q61=[7,6,4,6,3])
private instance (a b c : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (FourteenFields a b c q58 q59 q60 q61) := by
  unfold FourteenFields
  infer_instance

private def FourteenGate (a b c d : Fin 2) : Prop :=
  ((row58 14 a).getD 5 0+b.val)/10=0 →
  ((row59 14 a b).getD 5 0+c.val)/10=1 →
  FourteenFields a.val b.val c.val
    (row58 14 a) (row59 14 a b) (row60 14 a b c) (row61 14 a b c d)
private instance (a b c d : Fin 2) : Decidable (FourteenGate a b c d) := by
  unfold FourteenGate
  infer_instance

/-- Sixteen new cut6 cells at the fixed sixth57=14. -/
private theorem checked_fourteen : ∀ a b c d : Fin 2, FourteenGate a b c d := by
  decide +kernel

theorem fourteen_fields (a b c d : Fin 2)
    (second : ((row58 14 a).getD 5 0+b.val)/10=0)
    (third : ((row59 14 a b).getD 5 0+c.val)/10=1) :
    FourteenFields a.val b.val c.val
      (row58 14 a) (row59 14 a b) (row60 14 a b c) (row61 14 a b c d) :=
  checked_fourteen a b c d second third

def NineFields (a c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  a=1 ∧ c=1 ∧
  q58=[16,18,14,15,9,0] ∧
  q59=[15,16,14,11,5,10] ∧
  q60=[11,14,10,3,12,1] ∧ q61=[7,6,4,6,4]
private instance (a c : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (NineFields a c q58 q59 q60 q61) := by
  unfold NineFields
  infer_instance

private def NineGate (a b c d : Fin 2) : Prop :=
  (9+a.val)/10=1 →
  (row61 9 a b c d).getD 4 0≠3 →
  NineFields a.val c.val
    (row58 9 a) (row59 9 a b) (row60 9 a b c) (row61 9 a b c d)
private instance (a b c d : Fin 2) : Decidable (NineGate a b c d) := by
  unfold NineGate
  infer_instance

/-- Sixteen new cut6 cells at the fixed sixth57=9. -/
private theorem checked_nine : ∀ a b c d : Fin 2, NineGate a b c d := by
  decide +kernel

theorem nine_fields (a b c d : Fin 2)
    (first : (9+a.val)/10=1)
    (not_three : (row61 9 a b c d).getD 4 0≠3) :
    NineFields a.val c.val
      (row58 9 a) (row59 9 a b) (row60 9 a b c) (row61 9 a b c d) :=
  checked_nine a b c d first not_three

#print axioms sixth58_image
#print axioms source_range
#print axioms fourteen_fields
#print axioms nine_fields
end W20ScalarT240.Terminal57SevenFourteenBounded
