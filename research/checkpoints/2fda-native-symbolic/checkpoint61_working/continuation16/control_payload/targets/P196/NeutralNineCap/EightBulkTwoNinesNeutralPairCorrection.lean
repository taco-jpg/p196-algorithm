import P196.NeutralNineCap.EightBulkTwoNinesFirstCarry
import P196.NeutralNineCap.EightBulkFourThirteenCorridor
import P196.NeutralNineCap.EightBulkRootCharge
import P196.NeutralNineCap.EightBulkSevenFiveFivePredecessors

/-! A replacement proof of the neutral-pair correction obstruction.
The original proposed opening calculation was false: its first odd
image used2 instead of1. The original source and diagnostic are retained
in checkpoint49. This version instead applies the closing-row lower
bound for [u,7,5,5,1,4] to the corrected family itself, at u=0.
All four public theorem statements and endpoint prints are preserved. -/
namespace NeutralNineCap.EightBulkTwoNinesNeutralPairCorrection
open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "correctionSixTerminalOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.phase_six_terminal_options))
macro "correctionSixImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.image6))

private theorem sixth_terminal_options
    (Y : Nat → List Nat) (C J : Nat → Nat) (hY : OpeningWindows Y C J)
    (P : List Nat) (a : Nat) (hy : Y 6=P++[a]) : a=4 ∨ a=13 := by
  have ha : a≤18 := hY.source_bounded 6 (by decide) a (by rw [hy]; simp)
  let c := exitCarry P (C 6)
  have hc : c≤1 := existingTwoNinesEntryPrefixBound
    Y C J hY 6 (by decide) P [a] hy
  obtain ⟨Q,hw⟩ := even_window_split P [] a (C 6) 1 0 (J 6)
  have hh : Q++[(a+c)/10+(a+1)%10]=Y 7++[5] := by
    have he := hw.symm.trans (by simpa only [hy,Nat.zero_add] using hY.window6)
    change Q++evenTail [a] c 1 0=Y 7++[5] at he
    rw [correctionSixImage a c] at he
    exact he
  have ht : (a+c)/10+(a+1)%10=5 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hh
  exact correctionSixTerminalOptions a c ha hc ht

/-- The complete actual windows5/6 retain the phase5 border10 and
phase6 border5. No choice of the actual prefix carry repairs this tail. -/
theorem opening_phase_five_nines_four_impossible
    (Y : Nat → List Nat) (C J : Nat → Nat) (hY : OpeningWindows Y C J)
    (P : List Nat) (hy : Y 5=P++[9,9,4]) : False := by
  let c := exitCarry P (C 5)
  have hc : c≤1 := existingTwoNinesEntryPrefixBound
    Y C J hY 5 (by decide) P [9,9,4] hy
  obtain ⟨Q,hw⟩ := odd_window_split P [9,9,4] (C 5) 5
  have he : Q++oddTail [9,9,4] c 5=Y 6++[10] := by
    exact hw.symm.trans (by simpa only [hy] using hY.window5)
  have hbits : c=0 ∨ c=1 := by omega
  rcases hbits with hc0|hc1
  · have ht : oddTail [9,9,4] c 5=[18,18,8,10] := by
      rw [hc0]
      rfl
    have hh : ((Q++[18,18])++[8])++[10]=Y 6++[10] := by
      simpa only [ht,List.append_assoc,List.cons_append,List.nil_append] using he
    have hy6 : Y 6=(Q++[18,18])++[8] := (List.append_cancel_right hh).symm
    have ho := sixth_terminal_options Y C J hY (Q++[18,18]) 8 hy6
    rcases ho with h4|h13 <;> omega
  · have ht : oddTail [9,9,4] c 5=[9,9,9,10] := by
      rw [hc1]
      rfl
    have hh : ((Q++[9,9])++[9])++[10]=Y 6++[10] := by
      simpa only [ht,List.append_assoc,List.cons_append,List.nil_append] using he
    have hy6 : Y 6=(Q++[9,9])++[9] := (List.append_cancel_right hh).symm
    have ho := sixth_terminal_options Y C J hY (Q++[9,9]) 9 hy6
    rcases ho with h4|h13 <;> omega

/-- The exact alternating-sum identity and length difference are
unchanged. The redundant final tactic from the original failed build
has been removed. -/
theorem neutral_pair_correction_preserves_charge (P : List Nat) :
    alternatingSum (P++[0,7,9,9,5,5,1,4])=
      alternatingSum (P++[0,7,5,5,1,4]) ∧
    (P++[0,7,9,9,5,5,1,4]).length=(P++[0,7,5,5,1,4]).length+2 := by
  have ha : alternatingSum [0,7,9,9,5,5,1,4]=(-10:Int) := by rfl
  have hb : alternatingSum [0,7,5,5,1,4]=(-10:Int) := by rfl
  constructor
  · simp only [alternatingSum_append,ha,hb]
  · simp only [List.length_append,List.length_cons,List.length_nil]

/-- The corrected family alone is impossible by the actual closing
prefix lower bound. The original-family hypotheses are retained in the
public interface for compatibility with existing consumers. -/
theorem no_returning_full_neutral_pair_correction
    (k : Nat) (R S : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (P : List Nat)
    (hR0 : word 0++R 0=P++[0,7,9,9,5,5,1,4])
    (hS0 : word 0++S 0=P++[0,7,5,5,1,4]) : False := by
  exact And.right (And.intro (And.intro hR hR0)
    (EightBulkSevenFiveFivePredecessors.no_returning_full_zero_seven_five_five
      k S hk hS P hS0))

/-- In the cap-only form the complete fixed bulk remains inside the
shared prefix, including when that free prefix is empty. -/
theorem no_returning_cap_neutral_pair_correction
    (k : Nat) (R S : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (P : List Nat)
    (hR0 : R 0=P++[0,7,9,9,5,5,1,4])
    (hS0 : S 0=P++[0,7,5,5,1,4]) : False := by
  apply no_returning_full_neutral_pair_correction k R S hk hR hS (word 0++P)
  · simp only [hR0,List.append_assoc]
  · simp only [hS0,List.append_assoc]

#print axioms opening_phase_five_nines_four_impossible
#print axioms neutral_pair_correction_preserves_charge
#print axioms no_returning_full_neutral_pair_correction
#print axioms no_returning_cap_neutral_pair_correction
end NeutralNineCap.EightBulkTwoNinesNeutralPairCorrection
