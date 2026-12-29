import P196.NeutralNineCap.EightBulkLateTwentyFiveUniversal
import P196.NeutralNineCap.EightBulkLateTwentyEightBoundary

/-! A stronger actual phase25/26/27/28 profile, by direct specialization
of the already accepted late_tail_fibers theorem. No finite scalar
enumeration is repeated. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentyFiveUniversal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingCorrelatedLateFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.late_tail_fibers))
macro "existingCorrelatedTerminal26" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentyFiveUniversal
    `NeutralNineCap.EightBulkLateTwentyFiveUniversal.actual_terminal_pair))
macro "existingCorrelatedActualStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentyEightBoundary
    `NeutralNineCap.EightBulkLateTwentyEightBoundary.actual_tail_equation))
macro "existingCorrelatedBoundary28" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentyEightBoundary
    `NeutralNineCap.EightBulkLateTwentyEightBoundary.actual_twenty_seven_twenty_eight_boundary))

/-- Time+10 and column+2 identify the accepted scalar fiber with actual26..28.
In raw16, L15(4) is the actual EXIT25 at tail index6, not the entering last bit. -/
private theorem actual_shifted_late_fiber
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    ((tailCell k R 27 5=0 ∧ tailLow k R 27 5=1) ∨
     (tailCell k R 27 5=5 ∧ tailLow k R 27 5=0)) ∧
    (tailCell k R 26 4=4 ∨ tailCell k R 26 4=9 ∨ tailCell k R 26 4=13) := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have uniform := returning_late_twenty_five_profile k R hk h hw
  have last26 : tailCell k R 26 5=10 := (cap 26 5 (by decide)).trans uniform.2.1
  have laws26 := existingCorrelatedTerminal26 k R hk h hw
  have laws28 := existingCorrelatedBoundary28 k R hk h hw
  let A := fun u i => tailCell k R (u+10) (i+2)
  let L := fun u i => tailLow k R (u+10) (i+2)
  let H := fun u i => tailHigh k R (u+10) (i+2)
  have boundA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (fullRow k R (u+10))
      (existingPhaseElevenEdge k R hk h (u+10)).1 (2+(R 0).length+(i+2))
  have boundL (u i : Nat) : L u i≤1 := tr.low_bound (u+10) (i+2)
  have low (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    simpa only [A,L,Nat.add_assoc,Nat.reduceAdd] using
      tr.low (u+10) (i+2) (by omega)
  have high (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    simpa only [A,H,Nat.add_assoc,Nat.reduceAdd] using
      tr.high (u+10) (i+2) (by omega)
  have h16 : H 16 4=1 := by simpa only [H,Nat.reduceAdd] using tr.high_end 26
  have h17 : H 17 4=0 := by simpa only [H,Nat.reduceAdd] using tr.high_end 27
  have even26 := existingCorrelatedActualStep k R hk h 26 5 (by decide) (by decide) (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,ite_true] at even26
  have odd27 := existingCorrelatedActualStep k R hk h 27 5 (by decide) (by decide) (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,Nat.one_ne_zero,ite_false] at odd27
  have ev : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 := by
    simpa only [A,L,H,Nat.reduceAdd] using even26
  have od : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10 := by
    simpa only [A,L,H,Nat.reduceAdd] using odd27
  have raw : A 16 3=10+L 15 4 := by
    simpa only [A,L,Nat.reduceAdd,laws26.1,Nat.add_zero] using last26
  have scan26 : tailLow k R 26 6=
      (tailCell k R 26 5+tailLow k R 26 5)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 26 5 (by decide)
  have term26 : 2=L 16 4+(A 16 3+1)%10 := by
    simpa only [A,L,Nat.reduceAdd,scan26] using laws26.2.1
  have scan28 : tailLow k R 28 6=
      (tailCell k R 28 5+tailLow k R 28 5)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 28 5 (by decide)
  have term28 : 1=L 18 4+A 18 3%10 := by
    simpa only [A,L,Nat.reduceAdd,scan28] using laws28.2
  have exit27 : L 17 4=0 := by
    simpa only [L,Nat.reduceAdd] using laws28.1
  have out := existingCorrelatedLateFiber A L H boundA boundL low high
    h16 h17 ev od raw term26 term28 exit27
  simpa only [A,L,Nat.reduceAdd] using out.2.2

private theorem two_cell_preimages (b l d : Nat)
    (hl : l≤1) (step : d=2*b+l) (fiber : d=4 ∨ d=9 ∨ d=13) :
    (b=2 ∧ l=0 ∧ d=4) ∨ (b=4 ∧ l=1 ∧ d=9) ∨
    (b=6 ∧ l=1 ∧ d=13) := by omega

/-- The three actual phase25 predecessors retain their phase26..28 correlations. -/
theorem returning_phase_twenty_five_correlated_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 ∧
    ((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=2 ∧
      tailLow k R 25 4=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 2=4 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 27 1=5 ∧
      tailLow k R 27 5=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 28 1=10) ∨
     (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=4 ∧
      tailLow k R 25 4=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 2=9 ∧
      tailLow k R 26 4=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 27 1=0 ∧
      tailLow k R 27 5=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 28 1=1) ∨
     (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=6 ∧
      tailLow k R 25 4=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 2=13 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 27 1=5 ∧
      tailLow k R 27 5=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 28 1=10)) := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have uniform := returning_late_twenty_five_profile k R hk h hw
  have fiber := actual_shifted_late_fiber k R hk h hw
  have last25 : tailCell k R 25 5=5 := (cap 25 5 (by decide)).trans uniform.1
  have last26 : tailCell k R 26 5=10 := (cap 26 5 (by decide)).trans uniform.2.1
  have low25 : tailLow k R 25 5=0 := uniform.2.2.1
  have scan25 : (tailCell k R 25 4+tailLow k R 25 4)/10=0 :=
    (tr.low 25 4 (by decide)).symm.trans low25
  have small25 : tailCell k R 25 4+tailLow k R 25 4<10 := by omega
  have cell25 : tailCell k R 25 4<10 := by omega
  have h256 : tailHigh k R 25 6=0 := tr.high_end 25
  have h255 : tailHigh k R 25 5=0 := by
    simpa only [last25,h256] using tr.high 25 5 (by decide)
  have doubled : tailCell k R 26 4=2*tailCell k R 25 4+tailLow k R 25 4 := by
    have eqn := existingCorrelatedActualStep k R hk h 25 4 (by decide) (by decide) (by rfl)
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,Nat.one_ne_zero,ite_false,
      h255,Nat.add_zero,Nat.mod_eq_of_lt small25,Nat.mod_eq_of_lt cell25] at eqn
    omega
  have h266 : tailHigh k R 26 6=1 := tr.high_end 26
  have h265 : tailHigh k R 26 5=1 := by
    simpa only [last26,h266] using tr.high 26 5 (by decide)
  have scan26 : tailLow k R 26 5=(tailCell k R 26 4+tailLow k R 26 4)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 26 4 (by decide)
  have next27 : tailCell k R 27 5=(10+tailLow k R 26 5)%10+(tailCell k R 26 4+1)%10 := by
    have eqn := existingCorrelatedActualStep k R hk h 26 5 (by decide) (by decide) (by rfl)
    simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,ite_true,last26,h265] using eqn
  have h276 : tailHigh k R 27 6=0 := tr.high_end 27
  have next28 : tailCell k R 28 5=
      (tailCell k R 27 5+tailLow k R 27 5)%10+tailCell k R 27 5%10 := by
    have eqn := existingCorrelatedActualStep k R hk h 27 5 (by decide) (by decide) (by rfl)
    simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,Nat.one_ne_zero,
      ite_false,h276,Nat.add_zero] using eqn
  have fiveLow (a : tailCell k R 27 5=5) : tailLow k R 27 5=0 := by
    rcases fiber.1 with zero | five <;> omega
  have zeroLow (a : tailCell k R 27 5=0) : tailLow k R 27 5=1 := by
    rcases fiber.1 with zero | five <;> omega
  have middleBound := tr.low_bound 26 4
  have pairs := two_cell_preimages (tailCell k R 25 4) (tailLow k R 25 4) (tailCell k R 26 4)
    (tr.low_bound 25 4) doubled fiber.2
  refine ⟨uniform.1,uniform.2.1,low25,?_⟩
  rcases pairs with ⟨b2,l0,d4⟩ | ⟨b4,l1,d9⟩ | ⟨b6,l1,d13⟩
  · have incoming : tailLow k R 26 5=0 := by
      have eqn := scan26
      simp only [d4] at eqn
      omega
    have a27 : tailCell k R 27 5=5 := by
      simpa only [incoming,d4] using next27
    have lo27 := fiveLow a27
    have a28 : tailCell k R 28 5=10 := by
      simpa only [a27,lo27] using next28
    exact Or.inl ⟨(cap 25 4 (by decide)).symm.trans b2,l0,
      (cap 26 4 (by decide)).symm.trans d4,
      (cap 27 5 (by decide)).symm.trans a27,lo27,
      (cap 28 5 (by decide)).symm.trans a28⟩
  · have incoming : tailLow k R 26 5=tailLow k R 26 4 := by
      have eqn := scan26
      simp only [d9] at eqn
      omega
    have lastMiddle : tailCell k R 27 5=tailLow k R 26 4 := by
      have eqn := next27
      simp only [incoming,d9,Nat.reduceAdd,Nat.reduceMod] at eqn
      omega
    have middleZero : tailLow k R 26 4=0 := by
      rcases fiber.1 with zero | five <;> omega
    have a27 : tailCell k R 27 5=0 := lastMiddle.trans middleZero
    have lo27 := zeroLow a27
    have a28 : tailCell k R 28 5=1 := by
      simpa only [a27,lo27] using next28
    exact Or.inr (Or.inl ⟨(cap 25 4 (by decide)).symm.trans b4,l1,
      (cap 26 4 (by decide)).symm.trans d9,middleZero,
      (cap 27 5 (by decide)).symm.trans a27,lo27,
      (cap 28 5 (by decide)).symm.trans a28⟩)
  · have incoming : tailLow k R 26 5=1 := by
      have eqn := scan26
      simp only [d13] at eqn
      omega
    have a27 : tailCell k R 27 5=5 := by
      simpa only [incoming,d13] using next27
    have lo27 := fiveLow a27
    have a28 : tailCell k R 28 5=10 := by
      simpa only [a27,lo27] using next28
    exact Or.inr (Or.inr ⟨(cap 25 4 (by decide)).symm.trans b6,l1,
      (cap 26 4 (by decide)).symm.trans d13,
      (cap 27 5 (by decide)).symm.trans a27,lo27,
      (cap 28 5 (by decide)).symm.trans a28⟩)

/-- A compact actual predecessor supplier, with no suffix premise. -/
theorem returning_phase_twenty_five_penult_low_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=2 ∧ tailLow k R 25 4=0) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=4 ∧ tailLow k R 25 4=1) ∨
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=6 ∧ tailLow k R 25 4=1) := by
  have profile := returning_phase_twenty_five_correlated_profile k R hk h hw
  rcases profile.2.2.2 with two | four | six
  · exact Or.inl ⟨two.1,two.2.1⟩
  · exact Or.inr (Or.inl ⟨four.1,four.2.1⟩)
  · exact Or.inr (Or.inr ⟨six.1,six.2.1⟩)

#print axioms returning_phase_twenty_five_correlated_profile
#print axioms returning_phase_twenty_five_penult_low_profile
end NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile
