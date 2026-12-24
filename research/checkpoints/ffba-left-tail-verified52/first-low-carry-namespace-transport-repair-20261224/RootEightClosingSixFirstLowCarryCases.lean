import P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPrefix
import P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTen

/-! The SAME closing-six root obeys one of three necessary later carry patterns.
This composes original-row prefix identities with the actual D10/D11 restriction. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal OpeningSixthContinuationInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def ClosingSixFirstLowCarryCases (k c u a7 a9 a10 : Nat) : Prop :=
  (k=0 ∧ c=1 ∧ u=0 ∧ a7=0 ∧ a9=0 ∧ a10=1) ∨
  (k=1 ∧ c=0 ∧ u=1 ∧ a7=0 ∧ a9=1) ∨
  (k=1 ∧ c=1 ∧ u=2 ∧ a7=1 ∧ a9=0 ∧ a10=1)

private theorem join_first_low_cases (k c u a7 a9 a10 : Nat)
    (hfirst : (k=0 ∧ c=1 ∧ u=0) ∨ (k=1 ∧ u=1+c))
    (hlater : PhaseFiveNineTen.TailCases u a7 a9 a10) :
    ClosingSixFirstLowCarryCases k c u a7 a9 a10 := by
  unfold PhaseFiveNineTen.TailCases at hlater
  unfold ClosingSixFirstLowCarryCases
  omega

/-- No free prefix port is introduced: k is the SAME phase-three prefix exit,
and c is the SAME phase-five prefix exit, with the actual prefix equality retained. -/
theorem returning_left_root_eight_fifth_six_twelve_carry_cases
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2]) :
    let R := prefix5 (Q 1)
    let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
    let C := ClosingSixFirstLow.phase2Prefix B
    let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
    let k := exitCarry C 1
    let E := ClosingSixFirstLow.phase4Prefix D k
    exitCarry R 1=0 ∧ bounded C ∧ bounded E ∧ k≤1 ∧
    prefix4 (Q 3)=C ∧ prefix3 (Q 5)=E ∧
    thirdInlet Q 5=exitCarry E 1 ∧
    ClosingSixFirstLowCarryCases k (exitCarry E 1) (tail2 (Q 6))
      (thirdOutlet Q 7) (thirdOutlet Q 9) (thirdOutlet Q 10) := by
  let R := prefix5 (Q 1)
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
  let C := ClosingSixFirstLow.phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
  let k := exitCarry C 1
  let E := ClosingSixFirstLow.phase4Prefix D k
  have hin1 := returning_left_root_eight_fifth_six_twelve_first_inlet_zero Q h P0 hroot
  have ht := returning_left_root_eight_fifth_six_twelve_first_low_prefix Q h P0 hroot hin1
  rcases ht with ⟨_,_,hRexit,_,_,_,_,_,hCprefix,hk,_,hrow4,_,hrow5,hEprefix,
    _,_,_,_,hCb,_,hEb⟩
  change exitCarry R 1=0 at hRexit
  change prefix4 (Q 3)=C at hCprefix
  change k≤1 at hk
  change Q 4=D++[5+k,4,14,14] at hrow4
  change Q 5=E++[9+k,9,10] at hrow5
  change prefix3 (Q 5)=E at hEprefix
  change bounded C at hCb
  change bounded E at hEb
  have hwidth : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hs4 : prefix3 (Q 4)=D++[5+k] ∧ tail2 (Q 4)=4 ∧
      tail1 (Q 4)=14 ∧ tail0 (Q 4)=14 := by
    have hcat : Q 4=(D++[5+k])++[4,14,14] :=
      hrow4.trans (List.append_assoc D [5+k] [4,14,14]).symm
    rw [hcat]
    exact opening_append_tails (D++[5+k]) 4 14 14
  have hs5 : prefix3 (Q 5)=E ∧ tail2 (Q 5)=9+k ∧
      tail1 (Q 5)=9 ∧ tail0 (Q 5)=10 := by
    rw [hrow5]
    exact opening_append_tails E (9+k) 9 10
  have hinlet : thirdInlet Q 5=exitCarry E 1 := by
    change exitCarry (prefix3 (Q 5)) 1=exitCarry E 1
    rw [hEprefix]
  have hcases := returning_phase5_nine_ten_carry_cases Q h hwidth k hk
    hs4.2.2.1 hs4.2.2.2 hs5.2.1 hs5.2.2.1 hs5.2.2.2
  rw [hinlet] at hcases
  exact ⟨hRexit,hCb,hEb,hk,hCprefix,hEprefix,hinlet,
    join_first_low_cases k (exitCarry E 1) (tail2 (Q 6))
      (thirdOutlet Q 7) (thirdOutlet Q 9) (thirdOutlet Q 10)
      hcases.1 hcases.2⟩

theorem checked_left_root_eight_fifth_six_twelve_carry_cases
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2]) :
    let R := prefix5 ((rowFn rows) 1)
    let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
    let C := ClosingSixFirstLow.phase2Prefix B
    let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
    let k := exitCarry C 1
    let E := ClosingSixFirstLow.phase4Prefix D k
    exitCarry R 1=0 ∧ bounded C ∧ bounded E ∧ k≤1 ∧
    prefix4 ((rowFn rows) 3)=C ∧ prefix3 ((rowFn rows) 5)=E ∧
    thirdInlet (rowFn rows) 5=exitCarry E 1 ∧
    ClosingSixFirstLowCarryCases k (exitCarry E 1) (tail2 ((rowFn rows) 6))
      (thirdOutlet (rowFn rows) 7) (thirdOutlet (rowFn rows) 9)
      (thirdOutlet (rowFn rows) 10) :=
  returning_left_root_eight_fifth_six_twelve_carry_cases (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_twelve_carry_cases
#print axioms checked_left_root_eight_fifth_six_twelve_carry_cases
end UniformCapLeftTailDynamics
