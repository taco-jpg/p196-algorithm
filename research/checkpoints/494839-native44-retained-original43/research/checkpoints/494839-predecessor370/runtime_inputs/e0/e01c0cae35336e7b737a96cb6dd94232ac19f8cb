import P196.W20ScalarT240.Terminal17EightTenNinthReturnAlgebra
import P196.W20ScalarT240.Terminal21EightReturnCarryAlgebra

namespace W20ScalarT240.Terminal17ReturnSevenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev row19 := Terminal17EightTenNinthReturn.row19
abbrev row20 := Terminal17EightTenNinthReturn.row20
abbrev row21 := Terminal17EightTenNinthReturn.row21

def EarlyProfile (n a c d : Nat) (q19 q20 q21 : List Nat) : Prop :=
  q21.getD 7 0≤11 ∧
  q21=[9,5,13,8,14,16,8,q21.getD 7 0] ∧
  (9≤q21.getD 7 0 →
    (n=1 ∧ a=1 ∧ q21.getD 7 0=9+c) ∨
    (n=2 ∧ a=0 ∧ c=0 ∧ q21.getD 7 0=10+d ∧
      q19=[6,7,9,11,12,8,13,10,9] ∧
      q20=[12,15,9,3,5,18,7,1,9]))

private def EarlyGate (n : Fin 3) (a b c d : Fin 2) : Prop :=
  (row21 n a b c d).getD 6 0=8 →
  EarlyProfile n.val a.val c.val d.val
    (row19 n a b) (row20 n a b c) (row21 n a b c d)

private noncomputable instance (n : Fin 3) (a b c d : Fin 2) :
    Decidable (EarlyGate n a b c d) := by
  unfold EarlyGate EarlyProfile
  infer_instance

private theorem early_00 : ∀ b c d : Fin 2, EarlyGate 0 0 b c d := by
  decide +kernel

private theorem early_01 : ∀ b c d : Fin 2, EarlyGate 0 1 b c d := by
  decide +kernel

private theorem early_10 : ∀ b c d : Fin 2, EarlyGate 1 0 b c d := by
  decide +kernel

private theorem early_11 : ∀ b c d : Fin 2, EarlyGate 1 1 b c d := by
  decide +kernel

private theorem early_20 : ∀ b c d : Fin 2, EarlyGate 2 0 b c d := by
  decide +kernel

private theorem early_21 : ∀ b c d : Fin 2, EarlyGate 2 1 b c d := by
  decide +kernel

private theorem values3 : ∀ n : Fin 3, n=0 ∨ n=1 ∨ n=2 := by
  decide +kernel
private theorem bits2 : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

theorem early_certificate (n : Fin 3) (a b c d : Fin 2)
    (eight : (row21 n a b c d).getD 6 0=8) :
    EarlyProfile n.val a.val c.val d.val
      (row19 n a b) (row20 n a b c) (row21 n a b c d) := by
  rcases values3 n with rfl | rfl | rfl <;> rcases bits2 a with rfl | rfl
  · exact early_00 b c d eight
  · exact early_01 b c d eight
  · exact early_10 b c d eight
  · exact early_11 b c d eight
  · exact early_20 b c d eight
  · exact early_21 b c d eight

def InputSelection (x e : Nat) : Prop :=
  (x=9 ∧ e=1) ∨ (x=10 ∧ e=0)

private def as19 (x : Fin 12) : Fin 19 :=
  ⟨x.val,Nat.lt_of_lt_of_le x.isLt (by decide : 12≤19)⟩

private def InputGate (x : Fin 12) (e f g h : Fin 2) : Prop :=
  (Terminal21EightReturnCarry.row25 (as19 x) e f g h).getD 5 0=7 →
  InputSelection x.val e.val

private noncomputable instance (x : Fin 12) (e f g h : Fin 2) :
    Decidable (InputGate x e f g h) := by
  unfold InputGate InputSelection
  infer_instance

private theorem input_00 : ∀ e f g h : Fin 2, InputGate 0 e f g h := by
  decide +kernel

private theorem input_01 : ∀ e f g h : Fin 2, InputGate 1 e f g h := by
  decide +kernel

private theorem input_02 : ∀ e f g h : Fin 2, InputGate 2 e f g h := by
  decide +kernel

private theorem input_03 : ∀ e f g h : Fin 2, InputGate 3 e f g h := by
  decide +kernel

private theorem input_04 : ∀ e f g h : Fin 2, InputGate 4 e f g h := by
  decide +kernel

private theorem input_05 : ∀ e f g h : Fin 2, InputGate 5 e f g h := by
  decide +kernel

private theorem input_06 : ∀ e f g h : Fin 2, InputGate 6 e f g h := by
  decide +kernel

private theorem input_07 : ∀ e f g h : Fin 2, InputGate 7 e f g h := by
  decide +kernel

private theorem input_08 : ∀ e f g h : Fin 2, InputGate 8 e f g h := by
  decide +kernel

private theorem input_09 : ∀ e f g h : Fin 2, InputGate 9 e f g h := by
  decide +kernel

private theorem input_10 : ∀ e f g h : Fin 2, InputGate 10 e f g h := by
  decide +kernel

private theorem input_11 : ∀ e f g h : Fin 2, InputGate 11 e f g h := by
  decide +kernel

private theorem values12 : ∀ x : Fin 12,
    x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 := by
  decide +kernel

private theorem input_closed (x : Fin 12) (e f g h : Fin 2) :
    InputGate x e f g h := by
  rcases values12 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact input_00 e f g h
  · exact input_01 e f g h
  · exact input_02 e f g h
  · exact input_03 e f g h
  · exact input_04 e f g h
  · exact input_05 e f g h
  · exact input_06 e f g h
  · exact input_07 e f g h
  · exact input_08 e f g h
  · exact input_09 e f g h
  · exact input_10 e f g h
  · exact input_11 e f g h

theorem input_certificate (x : Fin 19) (e f g h : Fin 2)
    (xb : x.val≤11)
    (seven : (Terminal21EightReturnCarry.row25 x e f g h).getD 5 0=7) :
    InputSelection x.val e.val := by
  let small : Fin 12 := ⟨x.val,Nat.lt_succ_of_le xb⟩
  have same : as19 small=x := Fin.ext rfl
  have gate : (Terminal21EightReturnCarry.row25 (as19 small) e f g h).getD 5 0=7 := by
    simpa only [same] using seven
  exact input_closed small e f g h gate

def Branches (n a c d e : Nat) (q19 q20 q21 : List Nat) : Prop :=
  (n=1 ∧ a=1 ∧ e+c=1 ∧ q21.getD 7 0=9+c) ∨
  (n=2 ∧ a=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧
    q19=[6,7,9,11,12,8,13,10,9] ∧
    q20=[12,15,9,3,5,18,7,1,9])

theorem combine (n a c d e : Nat) (q19 q20 q21 : List Nat)
    (early : EarlyProfile n a c d q19 q20 q21)
    (input : InputSelection (q21.getD 7 0) e) :
    Branches n a c d e q19 q20 q21 := by
  have lower : 9≤q21.getD 7 0 := by
    rcases input with input | input <;> omega
  rcases early.2.2 lower with one | two
  · rcases one with ⟨n1,a1,value⟩
    refine Or.inl ⟨n1,a1,?_,value⟩
    rcases input with input | input <;> omega
  · rcases two with ⟨n2,a0,c0,value,q19,q20⟩
    have cuts : d=0 ∧ e=0 := by
      rcases input with input | input <;> omega
    exact Or.inr ⟨n2,a0,c0,cuts.1,cuts.2,q19,q20⟩

theorem low19_exit (l : Nat) (hl : l≤1) :
    (norm [6,7,9,11,12,8,13,10,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

theorem low20_exit (l : Nat) (hl : l≤1) :
    (norm [12,15,9,3,5,18,7,1,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

#print axioms early_certificate
#print axioms input_certificate
#print axioms combine
#print axioms low19_exit
#print axioms low20_exit
end W20ScalarT240.Terminal17ReturnSevenIncoming
