import P196.W20ScalarT240.Terminal13SevenTenThirteenSeventeenAlgebra
import P196.W20ScalarT240.Terminal29FourthAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenSeventeenFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (s a : Nat) : List Nat :=
  Terminal13SevenTenThirteenSeventeen.return26 s a
def row27 (s a b : Nat) : List Nat :=
  Terminal13SevenTenThirteenSeventeen.return27 s a b
def row28 (s a b c : Nat) : List Nat :=
  (step 27 (row27 s a b) c).take 5
def row29 (s a b c d : Nat) : List Nat :=
  (step 28 (row28 s a b c) d).take 4

theorem trace_nine_zero : ∀ b c d : Fin 2,
    row26 9 0=[17,5,10,7,9] ∧
    row27 9 0 b.val=[14,13,6,8,16+b.val] ∧
    row28 9 0 b.val c.val=[9,7,13,17,12+2*b.val+c.val] ∧
    row29 9 0 b.val c.val d.val=[17,11,12,11+2*b.val+c.val] := by
  decide +kernel

theorem trace_nine_one : ∀ b c d : Fin 2,
    row26 9 1=[17,5,10,8,0] ∧
    row27 9 1 b.val=[14,13,6,9,8] ∧
    row28 9 1 b.val c.val=[9,7,13,18,16+c.val] ∧
    row29 9 1 b.val c.val d.val=[17,11,13,16+c.val] := by
  decide +kernel

theorem trace_ten : ∀ b d : Fin 2,
    row26 10 0=[17,5,10,8,1] ∧
    row27 10 0 b.val=[14,13,6,9,9] ∧
    row28 10 0 b.val 0=[9,7,13,18,18] ∧
    row29 10 0 b.val 0 d.val=[17,11,13,18] := by
  decide +kernel

theorem trace_fourteen : ∀ b d : Fin 2,
    row26 14 1=[17,5,10,8,10] ∧
    row27 14 1 b.val=[14,13,6,9,9] ∧
    row28 14 1 b.val 0=[9,7,13,18,18] ∧
    row29 14 1 b.val 0 d.val=[17,11,13,18] := by
  decide +kernel

theorem seventeen_bad : ∀ a b c d : Fin 2,
    Terminal33TripleFuture.ThirdCover 1 1
      ((Terminal29Fourth.row33 1 17 a b c d).getD 2 0) →
    Terminal29Fourth.Bad33 1 1
      ((Terminal29Fourth.row33 1 17 a b c d).getD 2 0) := by
  unfold Terminal33TripleFuture.ThirdCover Terminal29Fourth.Bad33
  decide +kernel

def Refined (s p a b c : Nat) (q29 : List Nat) : Prop :=
  (s=9 ∧ p=0 ∧ a=0 ∧ b+c=1 ∧ q29=[17,11,12,12+b]) ∨
  (s=9 ∧ p=1 ∧ a=1 ∧ c=0 ∧ q29=[17,11,13,16]) ∨
  (s=10 ∧ p=1 ∧ a=0 ∧ c=0 ∧ q29=[17,11,13,18]) ∨
  (s=14 ∧ p=1 ∧ a=1 ∧ c=0 ∧ q29=[17,11,13,18])

theorem refined_ports (s p a b c : Nat) (q29 : List Nat) (hb : b≤1)
    (r : Refined s p a b c q29) :
    q29.getD 2 0=12+p ∧
    (q29.getD 3 0=12 ∨ q29.getD 3 0=13 ∨
      q29.getD 3 0=16 ∨ q29.getD 3 0=18) := by
  rcases r with r | r | r | r
  · rw [r.2.2.2.2,r.2.1]
    change 12=12+0 ∧ (12+b=12 ∨ 12+b=13 ∨ 12+b=16 ∨ 12+b=18)
    omega
  · rw [r.2.2.2.2,r.2.1]
    decide
  · rw [r.2.2.2.2,r.2.1]
    decide
  · rw [r.2.2.2.2,r.2.1]
    decide

#print axioms trace_nine_zero
#print axioms trace_nine_one
#print axioms trace_ten
#print axioms trace_fourteen
#print axioms seventeen_bad
#print axioms refined_ports
end W20ScalarT240.Terminal13SevenTenThirteenSeventeenFuture
