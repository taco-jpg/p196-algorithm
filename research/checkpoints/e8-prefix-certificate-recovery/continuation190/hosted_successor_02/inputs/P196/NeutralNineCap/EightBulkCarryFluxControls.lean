import P196.NeutralNineCap.EightBulkFourStepCarryFlux

/-! Exact controls for interpreting the signed original carry flux.
The prescribed E8 collar already has positive one-step flux and a
negative four-step flux with an unchanged coefficient.
These are necessary identities inside the SAME hypothetical return,
not a returning-cap witness or a P196 conclusion.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkCarryFluxControls
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkFourStepCarryFlux
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem collar_length_lower (k : Nat) (R : Nat → List Nat) (t : Nat) :
    8≤(fullRow k R t).length := by
  have wordLength : (word t).length=8 := (existingPhaseElevenPorts t).1
  simp only [fullRow,List.length_append,wordLength]
  omega

/-- At actual odd phase1, collar position1 goes from7 to16 with crop0.
Its signed flux is exactly+2, so no pointwise nonpositive-flux premise
is supplied by the original local equations. -/
theorem returning_odd_one_positive_flux
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    column k R 1 (fun _ => 8) 0 7=7 ∧
    column k R 1 (fun _ => 8) 1 7=16 ∧
    carryFlux k R 1 (fun _ => 8) 0 7=2 := by
  have source : column k R 1 (fun _ => 8) 0 7=7 := rfl
  have target : column k R 1 (fun _ => 8) 1 7=16 := rfl
  have law := returning_column_flux_step k R hk h 1 (fun _ => 8) 0 7
    (by decide) (by decide) (by decide)
    (collar_length_lower k R 1) (collar_length_lower k R 2) (by rfl)
  simp only [linearCell,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.one_ne_zero,
    ite_false,source,target] at law
  exact ⟨source,target,by omega⟩

/-- Actual phase0 through4 preserves collar position3 at8, while the
four-step linear expansion is136 and the exact carry cost is−128.
A negative carry cost alone therefore is not a coefficient decrease. -/
theorem returning_neutral_collar_block_flux
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    column k R 0 (fun _ => 8) 0 5=8 ∧
    column k R 0 (fun _ => 8) 4 5=8 ∧
    blockFlux k R 0 (fun _ => 8) 5= -128 := by
  have margin : ∀ i, i≤4 →
      5+3≤8 ∧ 8≤(fullRow k R (0+i)).length := by
    intro i _hi
    exact ⟨by decide,collar_length_lower k R (0+i)⟩
  have crop : ∀ i, i≤3 →
      8+(rightFrameAt (0+i)).targetLeft.length=8 := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  have law := returning_four_step_flux k R hk h 0 (by decide)
    (fun _ => 8) 5 (by decide) margin crop
  have source : column k R 0 (fun _ => 8) 0 5=8 := rfl
  have previous : column k R 0 (fun _ => 8) 0 6=5 := rfl
  have twicePrevious : column k R 0 (fun _ => 8) 0 7=16 := rfl
  have target : column k R 0 (fun _ => 8) 4 5=8 := rfl
  simp only [Nat.reduceAdd,source,previous,twicePrevious,target] at law
  exact ⟨source,target,by omega⟩

#print axioms returning_odd_one_positive_flux
#print axioms returning_neutral_collar_block_flux
end NeutralNineCap.EightBulkCarryFluxControls
