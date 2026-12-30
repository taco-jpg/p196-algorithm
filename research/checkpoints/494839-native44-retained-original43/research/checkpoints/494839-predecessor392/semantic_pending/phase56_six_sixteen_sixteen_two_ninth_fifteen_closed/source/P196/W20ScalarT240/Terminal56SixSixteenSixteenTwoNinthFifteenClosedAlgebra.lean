import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoNinthFifteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row61 (m : Fin 2) : List Nat := [7,6,8,14,8,8,7,9+m.val]
def row62 (m : Fin 2) : List Nat :=
  (step 61 (row61 m) (1-m.val)).take 8
def row63 (m b : Fin 2) : List Nat :=
  (step 62 (row62 m) b.val).take 8
def row64 (m b c : Fin 2) : List Nat :=
  (step 63 (row63 m b) c.val).take 8
def row65 (m b c d : Fin 2) : List Nat :=
  (step 64 (row64 m b c) d.val).take 7

private def FutureGate (m b c d e : Fin 2) : Prop :=
  ((row65 m b c d).getD 6 0+e.val)/10=0 →
    m.val=0 ∧ b.val=0 ∧ c.val=0 ∧ e.val=0 ∧
      row65 m b c d=[5,13,8,10,8,10,9]

private noncomputable instance (m b c d e : Fin 2) :
    Decidable (FutureGate m b c d e) := by
  unfold FutureGate
  infer_instance

private theorem future_checked :
    ∀ m b c d e : Fin 2, FutureGate m b c d e := by
  decide +kernel

theorem future61_certificate (m b c d e : Fin 2)
    (gate : ((row65 m b c d).getD 6 0+e.val)/10=0) :
    m.val=0 ∧ b.val=0 ∧ c.val=0 ∧ e.val=0 ∧
      row65 m b c d=[5,13,8,10,8,10,9] :=
  future_checked m b c d e gate

theorem sixty_five_literal :
    (step 65 [5,13,8,10,8,10,9] 0).take 7=[11,6,18,0,18,0,9] := by
  decide +kernel

theorem sixty_six_literal (b : Fin 2) :
    (step 66 [11,6,18,0,18,0,9] b.val).take 7=
      [11,8,15,9,9,9,9+b.val] := by
  revert b
  decide +kernel

theorem last_zero_ports (b c : Nat) (hb : b≤1) (hc : c≤1)
    (gate : (9+b+c)/10=0) : b=0 ∧ c=0 := by
  omega

theorem sum_one_complement (a b : Nat) (h : a+b=1) : b=1-a := by
  omega

theorem small_ten_ports (a b c d u v w z : Nat)
    (selected : Terminal56SixSixteenSixteenTwoEightLate.Small65Port
      10 a b c d u v w z) :
    a=0 ∧ c=0 ∧ u=0 ∧ v=9 := by
  simp only [Terminal56SixSixteenSixteenTwoEightLate.Small65Port] at selected
  omega

theorem source_fourteen (z a b c u v w r e f g s t : Nat)
    (selected : Terminal56SixSixteenSixteenTwoEightTenth.SourcePort
      z a b c u v w r e f g s t)
    (excluded : r≠15) :
    z=4 ∧ a=1 ∧ b=0 ∧ c=1 ∧ u=9 ∧ v=7 ∧ w=15 ∧
      r=14 ∧ e=1 ∧ s=9 ∧ t=7+f := by
  simp only [Terminal56SixSixteenSixteenTwoEightTenth.SourcePort] at selected
  omega

#print axioms future61_certificate
#print axioms sixty_five_literal
#print axioms sixty_six_literal
#print axioms last_zero_ports
#print axioms sum_one_complement
#print axioms small_ten_ports
#print axioms source_fourteen
end W20ScalarT240.Terminal56SixSixteenSixteenTwoNinthFifteenClosed
