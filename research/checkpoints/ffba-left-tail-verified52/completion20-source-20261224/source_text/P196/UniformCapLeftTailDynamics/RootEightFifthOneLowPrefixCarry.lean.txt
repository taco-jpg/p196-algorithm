import P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixLater
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveFourteenNine

/-! The actual fifth-one low arm has phase-four prefix carry one.
The generic phase-five exclusion removes the zero case; the existing
whole-prefix carry lift supplies the same phase-five prefix exit zero. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open FifthOneLowPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace FifthOneLowPrefix

def LowCarryOneTrace (Q : Nat → List Nat) : Prop :=
  let C := prefix5 (Q 4)
  let V := phaseFourPrefix C
  exitCarry C 0=1 ∧
  V=ShiftedZeroPrefix.word C (1+exitCarry C.reverse 0) ∧
  exitCarry V 1=0 ∧
  Q 5=V++[15,9,9,10] ∧
  Q 6=N152CarrySeparation.NeutralRunInverse.aligned V 1 1++[11,0,0,2]

end FifthOneLowPrefix

theorem returning_left_root_eight_fifth_one_low_carry_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (p : Nat)
    (hroot : Q 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (Q 4)=5) :
    (p=2 ∨ p=11) ∧ LowPrefixTrace Q ∧ LowLaterTrace Q ∧
      LowCarryOneTrace Q := by
  obtain ⟨hp,htrace,hlater⟩ :=
    returning_left_root_eight_fifth_one_low_later_prefix Q h P p hroot hlow4
  have ht := hlater
  dsimp only [LowLaterTrace] at ht
  rcases ht with ⟨hc,_,hrow5,hrow6,_,_,hreset⟩
  have hw7 : 7≤(Q 0).length := by
    rw [hroot]
    simp
  have hw : 5≤(Q 0).length := Nat.le_trans (by decide : 5≤7) hw7
  have hc1 : exitCarry (prefix5 (Q 4)) 0=1 := by
    by_cases hc0 : exitCarry (prefix5 (Q 4)) 0=0
    · have hrow0 := hrow5
      rw [hc0] at hrow0
      change Q 5=phaseFourPrefix (prefix5 (Q 4))++[14,9,9,10] at hrow0
      exact False.elim (returning_phase5_fourteen_nine_rejected
        Q h hw (phaseFourPrefix (prefix5 (Q 4))) hrow0)
    · omega
  obtain ⟨hword,hb0⟩ := hreset hc1
  have hrow5' : Q 5=phaseFourPrefix (prefix5 (Q 4))++[15,9,9,10] := by
    rw [hc1] at hrow5
    exact hrow5
  have hrow6' : Q 6=
      N152CarrySeparation.NeutralRunInverse.aligned
        (phaseFourPrefix (prefix5 (Q 4))) 1 1++[11,0,0,2] := by
    rw [hc1,hb0] at hrow6
    exact hrow6
  refine ⟨hp,htrace,hlater,?_⟩
  dsimp only [LowCarryOneTrace]
  exact ⟨hc1,hword,hb0,hrow5',hrow6'⟩

theorem checked_left_root_eight_fifth_one_low_carry_one
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (p : Nat)
    (hroot : rowFn rows 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (rowFn rows 4)=5) :
    (p=2 ∨ p=11) ∧ LowPrefixTrace (rowFn rows) ∧
      LowLaterTrace (rowFn rows) ∧ LowCarryOneTrace (rowFn rows) :=
  returning_left_root_eight_fifth_one_low_carry_one (rowFn rows)
    (returning_left_of_checked 0 rows h) P p hroot hlow4

#print axioms returning_left_root_eight_fifth_one_low_carry_one
#print axioms checked_left_root_eight_fifth_one_low_carry_one
end UniformCapLeftTailDynamics
