import P196.W20ScalarT240.Terminal61SixFourFourthAlgebra
import P196.W20ScalarT240.Terminal61SixFourEightFifthAlgebra

namespace W20ScalarT240.Terminal61SixFourEightSmall
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Nat) (a : Fin 2) : List Nat :=
  (step 61 [7,6,4,8,x] a.val).take 5
def row63 (x : Nat) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5
def row64 (x : Nat) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 5
def row65 (x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

/-- This only projects the existing complete fourth-column profile. -/
theorem profile_eight_low_rows
    (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c h q62 q63 q64 q65)
    (hr : r=8) (ha : a=0) :
    c=1 ∧ q62=[15,12,8,16] ∧ q63=[7,9,11,15] ∧
    q64=[15,9,3,12] ∧ q65=[5,13,6] := by
  rcases p with p | p | p | p | p | p
  · rcases p.1 with p | p <;> omega
  · rcases p.1 with p | p <;> omega
  · rcases p.1 with p | p <;> omega
  · rcases p.1 with p | p <;> omega
  · refine ⟨p.2.1,?_,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩
    simpa only [ha] using p.2.2.2.1
  · rcases p.1 with p | p <;> omega

private def FourGate (a b c d : Fin 2) : Prop :=
  ((row63 4 a b).getD 4 0+c.val)/10=1 →
    (row65 4 a b c d).getD 3 0∈[5,6]

private def FiveGate (a b c d : Fin 2) : Prop :=
  ((row63 5 a b).getD 4 0+c.val)/10=1 →
    a.val=1 ∧ c.val=1 ∧
    row62 5 a=[15,12,8,16,11] ∧
    row63 5 a b=[7,9,11,15,9] ∧
    row64 5 a b c=[15,9,3,12,0] ∧
    row65 5 a b c d=[5,13,6,3]

private noncomputable instance (a b c d : Fin 2) : Decidable (FourGate a b c d) := by
  unfold FourGate
  infer_instance
private noncomputable instance (a b c d : Fin 2) : Decidable (FiveGate a b c d) := by
  unfold FiveGate
  infer_instance

/-- Only the two previously unclassified source-cut arms are checked.
The opposite source cuts reuse the accepted EightFifth obstruction below. -/
private theorem checked_four : ∀ b c d : Fin 2, FourGate 0 b c d := by
  decide +kernel
private theorem checked_five : ∀ b c d : Fin 2, FiveGate 1 b c d := by
  decide +kernel

theorem four_output (a b c d : Fin 2)
    (gate : ((row63 4 a b).getD 4 0+c.val)/10=1) :
    (row65 4 a b c d).getD 3 0∈[5,6] := by
  by_cases a0 : a.val=0
  · have eq : a=(0 : Fin 2) := Fin.ext a0
    subst a
    exact checked_four b c d gate
  · have a1 : a.val=1 := by have ha := a.isLt; omega
    have fixed62 : row62 4 a=[15,12,8,16,9] := by
      simpa only [row62,a1] using Terminal61SixFourEightFifth.row62_fixed (0 : Fin 2)
    have fixed63 : row63 4 a b=Terminal61SixFourEightFifth.row63 0 b := by
      change (step 62 (row62 4 a) b.val).take 5=
        (step 62 [15,12,8,16,9] b.val).take 5
      rw [fixed62]
    have old := Terminal61SixFourEightFifth.row63_cut_zero (0 : Fin 2) b c
    rw [fixed63] at gate
    omega

theorem five_fields (a b c d : Fin 2)
    (gate : ((row63 5 a b).getD 4 0+c.val)/10=1) :
    a.val=1 ∧ c.val=1 ∧
    row62 5 a=[15,12,8,16,11] ∧
    row63 5 a b=[7,9,11,15,9] ∧
    row64 5 a b c=[15,9,3,12,0] ∧
    row65 5 a b c d=[5,13,6,3] := by
  by_cases a1 : a.val=1
  · have eq : a=(1 : Fin 2) := Fin.ext a1
    subst a
    exact checked_five b c d gate
  · have a0 : a.val=0 := by have ha := a.isLt; omega
    have fixed62 : row62 5 a=[15,12,8,16,10] := by
      simpa only [row62,a0] using Terminal61SixFourEightFifth.row62_fixed (1 : Fin 2)
    have fixed63 : row63 5 a b=Terminal61SixFourEightFifth.row63 1 b := by
      change (step 62 (row62 5 a) b.val).take 5=
        (step 62 [15,12,8,16,10] b.val).take 5
      rw [fixed62]
    have old := Terminal61SixFourEightFifth.row63_cut_zero (1 : Fin 2) b c
    rw [fixed63] at gate
    omega


def next62 (y e : Nat) : Nat := y%10+(y+e)%10
def next63 (u f : Nat) : Nat := (u+1)%10+(11+(u+f)/10)%10

theorem sixth62_image (y e : Nat) :
    ((step 61 [7,6,4,8,5,y] e).take 6).getD 5 0=next62 y e := rfl
theorem sixth63_image (u f : Nat) :
    ((step 62 [15,12,8,16,11,u] f).take 6).getD 5 0=next63 u f := rfl

theorem sixth_lower (y e f g : Nat)
    (hy : y≤18) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (first : (y+e)/10=1)
    (last : (next63 (next62 y e) f+g)/10=1) : 11≤y := by
  by_cases lower : 11≤y
  · exact lower
  have y10 : y≤10 := by omega
  have ports : (y=9 ∧ e=1) ∨ y=10 := by omega
  have u : next62 y e=0 ∨ next62 y e=1 ∨ next62 y e=9 := by
    rcases ports with ⟨rfl,rfl⟩ | rfl
    · exact Or.inr (Or.inr rfl)
    · have bit : e=0 ∨ e=1 := by omega
      rcases bit with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have upper : next63 (next62 y e) f≤3 := by
    rcases u with u | u | u
    all_goals
      unfold next63
      rw [u]
      have bit : f=0 ∨ f=1 := by omega
      rcases bit with rfl | rfl <;> decide
  omega

#print axioms profile_eight_low_rows
#print axioms four_output
#print axioms five_fields
#print axioms sixth62_image
#print axioms sixth63_image
#print axioms sixth_lower
end W20ScalarT240.Terminal61SixFourEightSmall
