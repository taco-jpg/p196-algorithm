import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5TenSixFourFiveSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def row6 (n a : Nat) : List Nat :=
  (step 5 [7,10,6,5,4,5,n] a).take 7
def row7 (n a b : Nat) : List Nat :=
  (step 6 (row6 n a) b).take 7
def row8 (n a b c : Nat) : List Nat :=
  (step 7 (row7 n a b) c).take 7
def row9 (n a b c d : Nat) : List Nat :=
  (step 8 (row8 n a b c) d).take 6
def row10 (n a b c d e : Nat) : List Nat :=
  (step 9 (row9 n a b c d) e).take 6
def row11 (n a b c d e f : Nat) : List Nat :=
  (step 10 (row10 n a b c d e) f).take 6

def SourceGates (n a b c : Nat) : Prop :=
  (n+a)/10=0 ∧ ((row7 n a b).getD 6 0+c)/10=0

private instance (n a b c : Nat) : Decidable (SourceGates n a b c) := by
  unfold SourceGates
  infer_instance

private theorem finite_source :
    ∀ (n : Fin 19) (a b c : Fin 2),
      SourceGates n.val a.val b.val c.val → n.val≤8 := by
  decide +kernel

theorem source_bound (n : Nat) (hn : n≤18) (a b c : Fin 2)
    (gates : SourceGates n a.val b.val c.val) : n≤8 :=
  finite_source ⟨n,by omega⟩ a b c gates

private theorem finite_rows :
    ∀ (n : Fin 9) (a b : Fin 2),
      row6 n.val a.val=[15,0,13,10,8,10,2*n.val+a.val] ∧
      row7 n.val a.val b.val=
        [10,6,4,5,9,9,(2*n.val+a.val+1)%10+(2*n.val+a.val+b.val)/10] := by
  decide +kernel

theorem source_rows (n : Nat) (hn : n≤8) (a b : Fin 2) :
    row6 n a.val=[15,0,13,10,8,10,2*n+a.val] ∧
    row7 n a.val b.val=
      [10,6,4,5,9,9,(2*n+a.val+1)%10+(2*n+a.val+b.val)/10] :=
  finite_rows ⟨n,by omega⟩ a b

theorem sixth_source_not_high :
    ∀ a b c d e f : Fin 2,
      (row11 6 a.val b.val c.val d.val e.val f.val).getD 5 0≠14 ∧
      (row11 6 a.val b.val c.val d.val e.val f.val).getD 5 0≠18 := by
  decide +kernel

theorem four_source_low_exit (c : Nat) (hc : c≤1) :
    (norm [7,10,6,5,4,5,4] c).2=0 := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem nine_image_low_exit (c : Nat) (hc : c≤1) :
    (norm [15,0,13,10,8,10,9] c).2=1 := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem source_width_seven_impossible (base n : Nat) (a b : Fin 2)
    (hb : base=0 ∨ base=80 ∨ base=160) (hn : n≤8)
    (tail5 : n=scalar (base+5))
    (tail6 : (row6 n a.val).getD 6 0=scalar (base+6))
    (tail7 : (row7 n a.val b.val).getD 6 0=scalar (base+7)) : False := by
  have rows := source_rows n hn a b
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  rcases hb with rfl | rfl | rfl
  · change n=4 at tail5
    rw [rows.1] at tail6
    rw [rows.2] at tail7
    change 2*n+a.val=8 at tail6
    change (2*n+a.val+1)%10+(2*n+a.val+b.val)/10=16 at tail7
    have a0 : a.val=0 := by omega
    rw [tail5,a0] at tail7
    omega
  · change n=16 at tail5
    omega
  · change n=10 at tail5
    omega

#print axioms source_bound
#print axioms source_rows
#print axioms sixth_source_not_high
#print axioms four_source_low_exit
#print axioms nine_image_low_exit
#print axioms source_width_seven_impossible
end W20ScalarT240.Terminal5TenSixFourFiveSeventh
