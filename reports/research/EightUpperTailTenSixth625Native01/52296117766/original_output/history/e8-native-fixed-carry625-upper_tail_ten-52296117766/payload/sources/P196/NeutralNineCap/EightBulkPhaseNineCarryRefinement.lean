import P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction

/-! Further restrictions from the SAME complete positive 304*k return.
The phase-eleven obstruction treats the new tails [5 or8,6,2,5].
The phase-nine conclusion constrains the actual fifth-last forward carry
when the last four cap coefficients are [6,10,10,6].
Neither statement supplies a clock observation, an adjacent equality,
or realization of any remaining candidate tail.

SOURCE ONLY: this repaired consumer has not been compiled. Its unchanged
predecessor has a completed native result; compatible input custody is separate.
-/
namespace NeutralNineCap.EightBulkPhaseNineCarryRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseElevenTailRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingPhaseNineRefinementLateFibers" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.late_tail_fibers))

macro "existingPhaseNineRefinementReverseHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.reverse_head_at_last))

macro "existingPhaseNineRefinementOddRaw" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.odd_raw_terminal_cell))

macro "existingPhaseNineRefinementOddExit" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.odd_terminal_exit_zero))

/- Carry06 source-only context repair. Every original declaration type is retained.
The predecessor module is unchanged. The failed Carry05 execution has no localized
diagnostic; these isolated scalar obligations make no native performance claim. -/

macro "existingCarry06TailLt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_tail_lt))

macro "existingCarry06AnchorPositive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_anchor_positive))

macro "existingCarry06PredecessorPositive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_predecessor_positive))

macro "existingCarry06PredecessorLt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_predecessor_lt))

macro "existingCarry06PredecessorSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_predecessor_succ))

macro "existingCarry06PredecessorIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_predecessor_index))

macro "existingCarry06CropIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_crop_index))

macro "existingCarry06AnchorLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_anchor_length))

macro "existingCarry06CropLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_crop_length))

macro "existingCarry06CapIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_cap_index))

macro "existingCarry06CapPredecessor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_cap_predecessor))

macro "existingCarry06RawFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_raw_five))

macro "existingCarry06TerminalEighteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_terminal_eighteen))

macro "existingCarry06WidthPositive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_width_positive))

macro "existingCarry06BitCases" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_bit_cases))

macro "existingCarry06LastLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_last_length))

macro "existingCarry06ZeroCropPhases" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.scoped_zero_crop_phases))

private theorem carry06_one_of_not_zero (e : Nat)
    (_he : e≤1) (_hn : ¬ e=0) : e=1 := by
  omega

private theorem carry06_zero_of_not_one (e : Nat)
    (_he : e≤1) (_hn : ¬ e=1) : e=0 := by
  omega

private theorem carry06_head_contradiction (a b : Nat)
    (_eq : a=b) (_lower : 8≤a) (_upper : b≤7) : False := by
  omega

private theorem carry06_lower_of_not_upper (a : Nat)
    (_hn : ¬ a≤7) : 8≤a := by
  omega

private theorem carry06_value_projection (y : Nat)
    (_bound : y≤18)
    (_excluded : ¬(y=12 ∨ y=13 ∨ y=16 ∨ y=17 ∨ y=18)) :
    y≤15 ∧ y≠12 ∧ y≠13 := by
  omega

private theorem carry06_final_profile (y c : Nat)
    (_bit : c≤1)
    (_carry : (y=6 → c=0) ∧ (y=7 → c=1) ∧
      (y=10 → c=1) ∧ (y=11 → c=0))
    (_values : y≤15 ∧ y≠12 ∧ y≠13 ∧ (y=14 → c=1))
    (_not_two : y≠2) (_not_eleven : y≠11)
    (_four : y=4 → c=1) (_eight : y=8 → c=0)
    (_fifteen : y=15 → c=0) :
    (c=0 ∧ ((y≤9 ∧ y≠2 ∧ y≠4 ∧ y≠7) ∨ y=15)) ∨
    (c=1 ∧ ((y≤10 ∧ y≠2 ∧ y≠6 ∧ y≠8) ∨ y=14)) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with h0 | h1 <;> omega

private theorem carry06_seven_eight_not_late_head (a l : Nat)
    (_pairs : (a=0 ∧ l=0) ∨ (a=2 ∧ l=0) ∨
      (a=4 ∧ l=1) ∨ (a=6 ∧ l=1))
    (_bad : a=7 ∨ a=8) : False := by
  rcases _pairs with h0 | h2 | h4 | h6 <;> omega

private theorem carry06_predecessor_anchor (w : Nat) :
    (4+w)-1=3+w := by
  omega

private theorem carry06_zero_crop_through_twenty (u : Nat)
    (_hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20)) :
    u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 := by
  omega

private theorem carry06_five_row12
    (_v_a11_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_h11_4 _v_l11_0 _v_l11_1 _v_l11_2 _v_l11_3 _v_h11_1 _v_h11_2 _v_h11_3 _v_a12_0 _v_a12_1 _v_a12_2 _v_a12_3 : Nat)
    (_h0 : _v_a11_0=5)
    (_h1 : _v_a11_1=6)
    (_h2 : _v_a11_2=2)
    (_h3 : _v_a11_3=5)
    (_h4 : _v_h11_4=0)
    (_h5 : _v_l11_0≤1)
    (_h6 : _v_l11_1=(_v_a11_0+_v_l11_0)/10)
    (_h7 : _v_l11_2=(_v_a11_1+_v_l11_1)/10)
    (_h8 : _v_l11_3=(_v_a11_2+_v_l11_2)/10)
    (_h9 : _v_h11_1=(_v_a11_1+_v_h11_2)/10)
    (_h10 : _v_h11_2=(_v_a11_2+_v_h11_3)/10)
    (_h11 : _v_h11_3=(_v_a11_3+_v_h11_4)/10)
    (_h12 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+(_v_a11_0+_v_h11_1)%10)
    (_h13 : _v_a12_1=(_v_a11_1+_v_l11_1)%10+(_v_a11_1+_v_h11_2)%10)
    (_h14 : _v_a12_2=(_v_a11_2+_v_l11_2)%10+(_v_a11_2+_v_h11_3)%10)
    (_h15 : _v_a12_3=(_v_a11_3+_v_l11_3)%10+(_v_a11_3+_v_h11_4)%10) :
    _v_a12_0=10+_v_l11_0 ∧ _v_a12_1=12 ∧
        _v_a12_2=4 ∧ _v_a12_3=10 := by
  subst _v_a11_0
  subst _v_a11_1
  subst _v_a11_2
  subst _v_a11_3
  subst _v_h11_4
  omega

private theorem carry06_five_row13
    (_v_a12_0 _v_l11_0 _v_a12_1 _v_a12_2 _v_a12_3 _v_h12_4 _v_l12_0 _v_l12_1 _v_l12_2 _v_l12_3 _v_h12_1 _v_h12_2 _v_h12_3 _v_a13_1 _v_a13_2 _v_a13_3 : Nat)
    (_h0 : _v_a12_0=10+_v_l11_0 ∧ _v_a12_1=12 ∧
        _v_a12_2=4 ∧ _v_a12_3=10)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_h12_4=1)
    (_h3 : _v_l12_0≤1)
    (_h4 : _v_l12_1≤1)
    (_h5 : _v_l12_2≤1)
    (_h6 : _v_l12_1=(_v_a12_0+_v_l12_0)/10)
    (_h7 : _v_l12_2=(_v_a12_1+_v_l12_1)/10)
    (_h8 : _v_l12_3=(_v_a12_2+_v_l12_2)/10)
    (_h9 : _v_h12_1=(_v_a12_1+_v_h12_2)/10)
    (_h10 : _v_h12_2=(_v_a12_2+_v_h12_3)/10)
    (_h11 : _v_h12_3=(_v_a12_3+_v_h12_4)/10)
    (_h12 : _v_a13_1=(_v_a12_1+_v_l12_1)%10+(_v_a12_0+_v_h12_1)%10)
    (_h13 : _v_a13_2=(_v_a12_2+_v_l12_2)%10+(_v_a12_1+_v_h12_2)%10)
    (_h14 : _v_a13_3=(_v_a12_3+_v_l12_3)%10+(_v_a12_2+_v_h12_3)%10) :
    _v_a13_1=4+_v_l11_0 ∧ _v_a13_2=7 ∧ _v_a13_3=5 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a12_1
  subst _v_a12_2
  subst _v_a12_3
  subst _v_h12_4
  have low1 : _v_l12_1=1 := by omega
  simp only [low1] at *
  change _v_l12_2=1 at _h7
  subst _v_l12_2
  change _v_l12_3=0 at _h8
  subst _v_l12_3
  change _v_h12_3=1 at _h11
  subst _v_h12_3
  change _v_h12_2=0 at _h10
  subst _v_h12_2
  change _v_h12_1=1 at _h9
  subst _v_h12_1
  omega

private theorem carry06_five_row14
    (_v_a13_1 _v_l11_0 _v_a13_2 _v_a13_3 _v_h13_4 _v_l13_1 _v_l13_2 _v_l13_3 _v_h13_2 _v_h13_3 _v_a14_1 _v_a14_2 _v_a14_3 : Nat)
    (_h0 : _v_a13_1=4+_v_l11_0 ∧ _v_a13_2=7 ∧ _v_a13_3=5)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_h13_4=0)
    (_h3 : _v_l13_1≤1)
    (_h4 : _v_l13_2≤1)
    (_h5 : _v_l13_2=(_v_a13_1+_v_l13_1)/10)
    (_h6 : _v_l13_3=(_v_a13_2+_v_l13_2)/10)
    (_h7 : _v_h13_2=(_v_a13_2+_v_h13_3)/10)
    (_h8 : _v_h13_3=(_v_a13_3+_v_h13_4)/10)
    (_h9 : _v_a14_1=(_v_a13_1+_v_l13_1)%10+(_v_a13_1+_v_h13_2)%10)
    (_h10 : _v_a14_2=(_v_a13_2+_v_l13_2)%10+(_v_a13_2+_v_h13_3)%10)
    (_h11 : _v_a14_3=(_v_a13_3+_v_l13_3)%10+(_v_a13_3+_v_h13_4)%10) :
    8≤_v_a14_1 ∧ _v_a14_1≤11 ∧ _v_a14_2=14 ∧ _v_a14_3=10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a13_2
  subst _v_a13_3
  subst _v_h13_4
  omega

private theorem carry06_five_row15
    (_v_a14_1 _v_a14_2 _v_a14_3 _v_h14_4 _v_l14_1 _v_l14_2 _v_l14_3 _v_h14_2 _v_h14_3 _v_a15_2 _v_a15_3 : Nat)
    (_h0 : 8≤_v_a14_1 ∧ _v_a14_1≤11 ∧ _v_a14_2=14 ∧ _v_a14_3=10)
    (_h1 : _v_h14_4=0)
    (_h2 : _v_l14_1≤1)
    (_h3 : _v_l14_2≤1)
    (_h4 : _v_l14_2=(_v_a14_1+_v_l14_1)/10)
    (_h5 : _v_l14_3=(_v_a14_2+_v_l14_2)/10)
    (_h6 : _v_h14_2=(_v_a14_2+_v_h14_3)/10)
    (_h7 : _v_h14_3=(_v_a14_3+_v_h14_4)/10)
    (_h8 : _v_a15_2=(_v_a14_2+_v_l14_2)%10+(_v_a14_1+_v_h14_2)%10)
    (_h9 : _v_a15_3=(_v_a14_3+_v_l14_3)%10+(_v_a14_2+_v_h14_3)%10) :
    _v_a15_3=6 ∧
        _v_a15_2=4+(_v_a14_1+_v_l14_1)/10+(_v_a14_1+1)%10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a14_2
  subst _v_a14_3
  subst _v_h14_4
  have low3 : _v_l14_3=1 := by omega
  simp only [low3] at *
  change _v_h14_3=1 at _h7
  subst _v_h14_3
  change _v_h14_2=1 at _h6
  subst _v_h14_2
  omega

private theorem carry06_five_penult16
    (_v_a15_3 _v_a15_2 _v_a14_1 _v_l14_1 _v_l15_3 _v_a16_2 : Nat)
    (_h0 : _v_a15_3=6 ∧
        _v_a15_2=4+(_v_a14_1+_v_l14_1)/10+(_v_a14_1+1)%10)
    (_h1 : _v_l15_3≤1)
    (_h2 : _v_a16_2=(_v_a15_3+_v_l15_3)%10+_v_a15_3%10) :
    _v_a16_2=12+_v_l15_3 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  subst _v_a15_3
  omega

private theorem carry06_five_late16
    (_v_a16_2 _v_l15_3 : Nat)
    (_h0 : _v_a16_2=12+_v_l15_3)
    (_h1 : _v_a16_2=4 ∨ _v_a16_2=9 ∨ _v_a16_2=13) :
    _v_a16_2=13 ∧ _v_l15_3=1 := by
  rcases _h1 with h4 | h9 | h13 <;> omega

private theorem carry06_five_middle15
    (_v_a14_1 _v_a14_2 _v_a14_3 _v_a15_3 _v_a15_2 _v_l14_1 _v_a16_2 _v_l15_3 _v_l15_2 _v_l14_2 : Nat)
    (_h0 : 8≤_v_a14_1 ∧ _v_a14_1≤11 ∧ _v_a14_2=14 ∧ _v_a14_3=10)
    (_h1 : _v_a15_3=6 ∧
        _v_a15_2=4+(_v_a14_1+_v_l14_1)/10+(_v_a14_1+1)%10)
    (_h2 : _v_a16_2=13 ∧ _v_l15_3=1)
    (_h3 : _v_l15_3=(_v_a15_2+_v_l15_2)/10)
    (_h4 : _v_l15_2≤1)
    (_h5 : _v_l14_2=(_v_a14_1+_v_l14_1)/10)
    (_h6 : _v_l14_1≤1) :
    _v_a14_1=8 ∧ _v_a15_2=13 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  rcases _h1 with ⟨_h1_0,_h1_1⟩
  rcases _h2 with ⟨_h2_0,_h2_1⟩
  subst _v_a14_2
  subst _v_a14_3
  subst _v_a15_3
  subst _v_a16_2
  subst _v_l15_3
  have cases14 : _v_a14_1=8 ∨ _v_a14_1=9 ∨
      _v_a14_1=10 ∨ _v_a14_1=11 := by omega
  rcases cases14 with rfl | rfl | rfl | rfl <;> omega

private theorem carry06_five_middle16
    (_v_a14_1 _v_a15_2 _v_a15_3 _v_l14_1 _v_l15_2 _v_h15_3 _v_h15_4 _v_a16_1 : Nat)
    (_h0 : _v_a14_1=8 ∧ _v_a15_2=13)
    (_h1 : _v_a15_3=6 ∧
        _v_a15_2=4+(_v_a14_1+_v_l14_1)/10+(_v_a14_1+1)%10)
    (_h2 : _v_l15_2≤1)
    (_h3 : _v_h15_3=(_v_a15_3+_v_h15_4)/10)
    (_h4 : _v_h15_4=0)
    (_h5 : _v_a16_1=(_v_a15_2+_v_l15_2)%10+(_v_a15_2+_v_h15_3)%10) :
    _v_a16_1=6+_v_l15_2 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  rcases _h1 with ⟨_h1_0,_h1_1⟩
  subst _v_a14_1
  subst _v_a15_2
  subst _v_a15_3
  subst _v_h15_4
  omega

private theorem carry06_five_row17
    (_v_a16_1 _v_l15_2 _v_a16_2 _v_l15_3 _v_a16_3 _v_h16_4 _v_l16_1 _v_l16_2 _v_l16_3 _v_h16_2 _v_h16_3 _v_a17_2 _v_a17_3 : Nat)
    (_h0 : _v_a16_1=6+_v_l15_2)
    (_h1 : _v_l15_2≤1)
    (_h2 : _v_a16_2=13 ∧ _v_l15_3=1)
    (_h3 : _v_a16_3=10)
    (_h4 : _v_h16_4=1)
    (_h5 : _v_l16_1≤1)
    (_h6 : _v_l16_2≤1)
    (_h7 : _v_l16_2=(_v_a16_1+_v_l16_1)/10)
    (_h8 : _v_l16_3=(_v_a16_2+_v_l16_2)/10)
    (_h9 : _v_h16_2=(_v_a16_2+_v_h16_3)/10)
    (_h10 : _v_h16_3=(_v_a16_3+_v_h16_4)/10)
    (_h11 : _v_a17_2=(_v_a16_2+_v_l16_2)%10+(_v_a16_1+_v_h16_2)%10)
    (_h12 : _v_a17_3=(_v_a16_3+_v_l16_3)%10+(_v_a16_2+_v_h16_3)%10) :
    10≤_v_a17_2 ∧ _v_a17_2≤11 ∧ _v_a17_3=5 := by
  rcases _h2 with ⟨_h2_0,_h2_1⟩
  subst _v_a16_2
  subst _v_l15_3
  subst _v_a16_3
  subst _v_h16_4
  omega

private theorem carry06_five_carry17
    (_v_a17_2 _v_a17_3 _v_l17_2 _v_l17_3 : Nat)
    (_h0 : 10≤_v_a17_2 ∧ _v_a17_2≤11 ∧ _v_a17_3=5)
    (_h1 : _v_l17_2≤1)
    (_h2 : _v_l17_3=(_v_a17_2+_v_l17_2)/10) :
    _v_l17_3=1 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a17_3
  omega

private theorem carry06_five_finish
    (_v_a17_2 _v_a17_3 _v_l17_3 : Nat)
    (_h0 : 10≤_v_a17_2 ∧ _v_a17_2≤11 ∧ _v_a17_3=5)
    (_h1 : _v_l17_3=1)
    (_h2 : (_v_a17_3=0 ∧ _v_l17_3=1) ∨ (_v_a17_3=5 ∧ _v_l17_3=0)) :
    False := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a17_3
  subst _v_l17_3
  rcases _h2 with h0 | h5 <;> omega

private theorem carry06_eight_row12
    (_v_a11_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_h11_4 _v_l11_0 _v_l11_1 _v_l11_2 _v_l11_3 _v_h11_1 _v_h11_2 _v_h11_3 _v_a12_0 _v_a12_1 _v_a12_2 _v_a12_3 : Nat)
    (_h0 : _v_a11_0=8)
    (_h1 : _v_a11_1=6)
    (_h2 : _v_a11_2=2)
    (_h3 : _v_a11_3=5)
    (_h4 : _v_h11_4=0)
    (_h5 : _v_l11_0≤1)
    (_h6 : _v_l11_1=(_v_a11_0+_v_l11_0)/10)
    (_h7 : _v_l11_2=(_v_a11_1+_v_l11_1)/10)
    (_h8 : _v_l11_3=(_v_a11_2+_v_l11_2)/10)
    (_h9 : _v_h11_1=(_v_a11_1+_v_h11_2)/10)
    (_h10 : _v_h11_2=(_v_a11_2+_v_h11_3)/10)
    (_h11 : _v_h11_3=(_v_a11_3+_v_h11_4)/10)
    (_h12 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+(_v_a11_0+_v_h11_1)%10)
    (_h13 : _v_a12_1=(_v_a11_1+_v_l11_1)%10+(_v_a11_1+_v_h11_2)%10)
    (_h14 : _v_a12_2=(_v_a11_2+_v_l11_2)%10+(_v_a11_2+_v_h11_3)%10)
    (_h15 : _v_a12_3=(_v_a11_3+_v_l11_3)%10+(_v_a11_3+_v_h11_4)%10) :
    _v_a12_0=16+_v_l11_0 ∧ _v_a12_1=12 ∧
        _v_a12_2=4 ∧ _v_a12_3=10 := by
  subst _v_a11_0
  subst _v_a11_1
  subst _v_a11_2
  subst _v_a11_3
  subst _v_h11_4
  omega

private theorem carry06_eight_row13
    (_v_a12_0 _v_l11_0 _v_a12_1 _v_a12_2 _v_a12_3 _v_h12_4 _v_l12_0 _v_l12_1 _v_l12_2 _v_l12_3 _v_h12_1 _v_h12_2 _v_h12_3 _v_a13_1 _v_a13_2 _v_a13_3 : Nat)
    (_h0 : _v_a12_0=16+_v_l11_0 ∧ _v_a12_1=12 ∧
        _v_a12_2=4 ∧ _v_a12_3=10)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_h12_4=1)
    (_h3 : _v_l12_0≤1)
    (_h4 : _v_l12_1≤1)
    (_h5 : _v_l12_2≤1)
    (_h6 : _v_l12_1=(_v_a12_0+_v_l12_0)/10)
    (_h7 : _v_l12_2=(_v_a12_1+_v_l12_1)/10)
    (_h8 : _v_l12_3=(_v_a12_2+_v_l12_2)/10)
    (_h9 : _v_h12_1=(_v_a12_1+_v_h12_2)/10)
    (_h10 : _v_h12_2=(_v_a12_2+_v_h12_3)/10)
    (_h11 : _v_h12_3=(_v_a12_3+_v_h12_4)/10)
    (_h12 : _v_a13_1=(_v_a12_1+_v_l12_1)%10+(_v_a12_0+_v_h12_1)%10)
    (_h13 : _v_a13_2=(_v_a12_2+_v_l12_2)%10+(_v_a12_1+_v_h12_2)%10)
    (_h14 : _v_a13_3=(_v_a12_3+_v_l12_3)%10+(_v_a12_2+_v_h12_3)%10) :
    _v_a13_1=10+_v_l11_0 ∧ _v_a13_2=7 ∧ _v_a13_3=5 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a12_1
  subst _v_a12_2
  subst _v_a12_3
  subst _v_h12_4
  have low1 : _v_l12_1=1 := by omega
  simp only [low1] at *
  change _v_l12_2=1 at _h7
  subst _v_l12_2
  change _v_l12_3=0 at _h8
  subst _v_l12_3
  change _v_h12_3=1 at _h11
  subst _v_h12_3
  change _v_h12_2=0 at _h10
  subst _v_h12_2
  change _v_h12_1=1 at _h9
  subst _v_h12_1
  omega

private theorem carry06_eight_row14
    (_v_a13_1 _v_l11_0 _v_a13_2 _v_a13_3 _v_h13_4 _v_l13_1 _v_l13_2 _v_l13_3 _v_h13_2 _v_h13_3 _v_a14_2 _v_a14_3 : Nat)
    (_h0 : _v_a13_1=10+_v_l11_0 ∧ _v_a13_2=7 ∧ _v_a13_3=5)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_h13_4=0)
    (_h3 : _v_l13_1≤1)
    (_h4 : _v_l13_2≤1)
    (_h5 : _v_l13_2=(_v_a13_1+_v_l13_1)/10)
    (_h6 : _v_l13_3=(_v_a13_2+_v_l13_2)/10)
    (_h7 : _v_h13_2=(_v_a13_2+_v_h13_3)/10)
    (_h8 : _v_h13_3=(_v_a13_3+_v_h13_4)/10)
    (_h9 : _v_a14_2=(_v_a13_2+_v_l13_2)%10+(_v_a13_2+_v_h13_3)%10)
    (_h10 : _v_a14_3=(_v_a13_3+_v_l13_3)%10+(_v_a13_3+_v_h13_4)%10) :
    _v_a14_2=15 ∧ _v_a14_3=10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a13_2
  subst _v_a13_3
  subst _v_h13_4
  omega

private theorem carry06_eight_last15
    (_v_a14_2 _v_a14_3 _v_h14_4 _v_l14_2 _v_l14_3 _v_h14_3 _v_a15_3 : Nat)
    (_h0 : _v_a14_2=15 ∧ _v_a14_3=10)
    (_h1 : _v_h14_4=0)
    (_h2 : _v_l14_2≤1)
    (_h3 : _v_l14_3=(_v_a14_2+_v_l14_2)/10)
    (_h4 : _v_h14_3=(_v_a14_3+_v_h14_4)/10)
    (_h5 : _v_a15_3=(_v_a14_3+_v_l14_3)%10+(_v_a14_2+_v_h14_3)%10) :
    _v_a15_3=7 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  subst _v_a14_2
  subst _v_a14_3
  subst _v_h14_4
  omega

private theorem carry06_eight_penult16
    (_v_a15_3 _v_l15_3 _v_a16_2 : Nat)
    (_h0 : _v_a15_3=7)
    (_h1 : _v_l15_3≤1)
    (_h2 : _v_a16_2=(_v_a15_3+_v_l15_3)%10+_v_a15_3%10) :
    _v_a16_2=14+_v_l15_3 := by
  subst _v_a15_3
  omega

private theorem carry06_eight_finish
    (_v_a16_2 _v_l15_3 : Nat)
    (_h0 : _v_a16_2=14+_v_l15_3)
    (_h1 : _v_a16_2=4 ∨ _v_a16_2=9 ∨ _v_a16_2=13) :
    False := by
  rcases _h1 with h4 | h9 | h13 <;> omega

private theorem carry06_bound_row12
    (_v_a11_1 _v_a11_2 _v_a11_3 _v_h11_4 _v_l11_1 _v_l11_2 _v_l11_3 _v_h11_1 _v_h11_2 _v_h11_3 _v_a12_0 _v_a11_0 _v_l11_0 _v_a12_1 _v_a12_2 _v_a12_3 : Nat)
    (_h0 : _v_a11_1=6)
    (_h1 : _v_a11_2=2)
    (_h2 : _v_a11_3=5)
    (_h3 : _v_h11_4=0)
    (_h4 : _v_l11_1≤1)
    (_h5 : _v_l11_2=(_v_a11_1+_v_l11_1)/10)
    (_h6 : _v_l11_3=(_v_a11_2+_v_l11_2)/10)
    (_h7 : _v_h11_1=(_v_a11_1+_v_h11_2)/10)
    (_h8 : _v_h11_2=(_v_a11_2+_v_h11_3)/10)
    (_h9 : _v_h11_3=(_v_a11_3+_v_h11_4)/10)
    (_h10 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+(_v_a11_0+_v_h11_1)%10)
    (_h11 : _v_a12_1=(_v_a11_1+_v_l11_1)%10+(_v_a11_1+_v_h11_2)%10)
    (_h12 : _v_a12_2=(_v_a11_2+_v_l11_2)%10+(_v_a11_2+_v_h11_3)%10)
    (_h13 : _v_a12_3=(_v_a11_3+_v_l11_3)%10+(_v_a11_3+_v_h11_4)%10) :
    _v_a12_0=(_v_a11_0+_v_l11_0)%10+_v_a11_0%10 ∧
      _v_a12_1=12+_v_l11_1 ∧ _v_a12_2=4 ∧ _v_a12_3=10 := by
  subst _v_a11_1
  subst _v_a11_2
  subst _v_a11_3
  subst _v_h11_4
  omega

private theorem carry06_bound_row13
    (_v_a12_0 _v_a11_0 _v_l11_0 _v_a12_1 _v_l11_1 _v_a12_2 _v_a12_3 _v_h12_4 _v_l12_1 _v_l12_2 _v_l12_3 _v_h12_1 _v_h12_2 _v_h12_3 _v_a13_1 _v_a13_2 _v_a13_3 : Nat)
    (_h0 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+_v_a11_0%10 ∧
      _v_a12_1=12+_v_l11_1 ∧ _v_a12_2=4 ∧ _v_a12_3=10)
    (_h1 : _v_l11_1≤1)
    (_h2 : _v_h12_4=1)
    (_h3 : _v_l12_1≤1)
    (_h4 : _v_l12_2≤1)
    (_h5 : _v_l12_2=(_v_a12_1+_v_l12_1)/10)
    (_h6 : _v_l12_3=(_v_a12_2+_v_l12_2)/10)
    (_h7 : _v_h12_1=(_v_a12_1+_v_h12_2)/10)
    (_h8 : _v_h12_2=(_v_a12_2+_v_h12_3)/10)
    (_h9 : _v_h12_3=(_v_a12_3+_v_h12_4)/10)
    (_h10 : _v_a13_1=(_v_a12_1+_v_l12_1)%10+(_v_a12_0+_v_h12_1)%10)
    (_h11 : _v_a13_2=(_v_a12_2+_v_l12_2)%10+(_v_a12_1+_v_h12_2)%10)
    (_h12 : _v_a13_3=(_v_a12_3+_v_l12_3)%10+(_v_a12_2+_v_h12_3)%10) :
    _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
      _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a12_2
  subst _v_a12_3
  subst _v_h12_4
  change _v_h12_3=1 at _h9
  subst _v_h12_3
  change _v_h12_2=0 at _h8
  subst _v_h12_2
  have high1 : _v_h12_1=1 := by omega
  simp only [high1] at *
  have low2 : _v_l12_2=1 := by omega
  simp only [low2] at *
  change _v_l12_3=0 at _h6
  subst _v_l12_3
  clear _h0_0
  omega

private theorem carry06_bound_row14
    (_v_a13_1 _v_l11_1 _v_l12_1 _v_a12_0 _v_a13_2 _v_a13_3 _v_l13_2 _v_h13_4 _v_l13_3 _v_h13_2 _v_h13_3 _v_a14_2 _v_a14_3 : Nat)
    (_h0 : _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
      _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5)
    (_h1 : _v_l11_1≤1)
    (_h2 : _v_l13_2≤1)
    (_h3 : _v_h13_4=0)
    (_h4 : _v_l13_3=(_v_a13_2+_v_l13_2)/10)
    (_h5 : _v_h13_2=(_v_a13_2+_v_h13_3)/10)
    (_h6 : _v_h13_3=(_v_a13_3+_v_h13_4)/10)
    (_h7 : _v_a14_2=(_v_a13_2+_v_l13_2)%10+(_v_a13_2+_v_h13_3)%10)
    (_h8 : _v_a14_3=(_v_a13_3+_v_l13_3)%10+(_v_a13_3+_v_h13_4)%10) :
    _v_a14_2=14+2*_v_l11_1+_v_l13_2 ∧ _v_a14_3=10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a13_3
  subst _v_h13_4
  omega

private theorem carry06_bound_last15
    (_v_a14_2 _v_l11_1 _v_l13_2 _v_a14_3 _v_h14_4 _v_l14_2 _v_l14_3 _v_h14_3 _v_a15_3 : Nat)
    (_h0 : _v_a14_2=14+2*_v_l11_1+_v_l13_2 ∧ _v_a14_3=10)
    (_h1 : _v_l11_1≤1)
    (_h2 : _v_l13_2≤1)
    (_h3 : _v_h14_4=0)
    (_h4 : _v_l14_2≤1)
    (_h5 : _v_l14_3=(_v_a14_2+_v_l14_2)/10)
    (_h6 : _v_h14_3=(_v_a14_3+_v_h14_4)/10)
    (_h7 : _v_a15_3=(_v_a14_3+_v_l14_3)%10+(_v_a14_2+_v_h14_3)%10) :
    _v_a15_3=6+2*_v_l11_1+_v_l13_2 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  subst _v_a14_3
  subst _v_h14_4
  change _v_h14_3=1 at _h6
  subst _v_h14_3
  have low3 : _v_l14_3=1 := by omega
  simp only [low3] at *
  omega

private theorem carry06_bound_last15_bounds
    (_v_a15_3 _v_l11_1 _v_l13_2 : Nat)
    (_h0 : _v_a15_3=6+2*_v_l11_1+_v_l13_2)
    (_h1 : _v_l11_1≤1)
    (_h2 : _v_l13_2≤1) :
    6≤_v_a15_3 ∧ _v_a15_3≤9 := by
  omega

private theorem carry06_bound_no_wrap15
    (_v_l15_4 _v_a15_3 _v_l15_3 : Nat)
    (_h0 : _v_l15_4=(_v_a15_3+_v_l15_3)/10)
    (_h1 : _v_l15_4=0) :
    _v_a15_3+_v_l15_3<10 := by
  subst _v_l15_4
  omega

private theorem carry06_bound_middle16
    (_v_a15_3 _v_l15_3 _v_a16_2 : Nat)
    (_h0 : _v_a15_3+_v_l15_3<10)
    (_h1 : _v_a16_2=(_v_a15_3+_v_l15_3)%10+_v_a15_3%10) :
    _v_a16_2=2*_v_a15_3+_v_l15_3 := by
  omega

private theorem carry06_bound_forced15
    (_v_a15_3 _v_l11_1 _v_l13_2 _v_a16_2 _v_l15_3 : Nat)
    (_h0 : _v_a15_3=6+2*_v_l11_1+_v_l13_2)
    (_h1 : _v_a16_2=2*_v_a15_3+_v_l15_3)
    (_h2 : _v_a16_2=4 ∨ _v_a16_2=9 ∨ _v_a16_2=13) :
    _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧ _v_l15_3=1 := by
  rcases _h2 with h4 | h9 | h13 <;> omega

private theorem carry06_bound_lower11
    (_v_a11_0 : Nat)
    (_h0 : ¬ _v_a11_0≤7) :
    8≤_v_a11_0 := by
  omega

private theorem carry06_bound_upper11
    (_v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_a11_0 _v_l11_0 : Nat)
    (_h0 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧ _v_l15_3=1)
    (_h1 : _v_l11_1=(_v_a11_0+_v_l11_0)/10) :
    _v_a11_0≤9 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  omega

private theorem carry06_bound_first12
    (_v_a11_0 _v_a12_0 _v_l11_0 _v_a12_1 _v_l11_1 _v_a12_2 _v_a12_3 _v_l13_2 _v_a15_3 _v_l15_3 : Nat)
    (_h0 : 8≤_v_a11_0)
    (_h1 : _v_a11_0≤9)
    (_h2 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+_v_a11_0%10 ∧
      _v_a12_1=12+_v_l11_1 ∧ _v_a12_2=4 ∧ _v_a12_3=10)
    (_h3 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧ _v_l15_3=1)
    (_h4 : _v_l11_1=(_v_a11_0+_v_l11_0)/10)
    (_h5 : _v_l11_0≤1) :
    16≤_v_a12_0 ∧ _v_a12_0≤18 := by
  rcases _h2 with ⟨_h2_0,_h2_1,_h2_2,_h2_3⟩
  rcases _h3 with ⟨_h3_0,_h3_1,_h3_2,_h3_3⟩
  subst _v_a12_2
  subst _v_a12_3
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  omega

private theorem carry06_bound_carry12
    (_v_a12_0 _v_l12_0 _v_l12_1 : Nat)
    (_h0 : 16≤_v_a12_0 ∧ _v_a12_0≤18)
    (_h1 : _v_l12_0≤1)
    (_h2 : _v_l12_1=(_v_a12_0+_v_l12_0)/10) :
    _v_l12_1=1 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  omega

private theorem carry06_bound_middle13
    (_v_a13_1 _v_l11_1 _v_l12_1 _v_a12_0 _v_a13_2 _v_a13_3 _v_l13_2 _v_a15_3 _v_l15_3 : Nat)
    (_h0 : _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
      _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5)
    (_h1 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧ _v_l15_3=1)
    (_h2 : _v_l12_1=1)
    (_h3 : 16≤_v_a12_0 ∧ _v_a12_0≤18) :
    10≤_v_a13_1 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3⟩
  rcases _h3 with ⟨_h3_0,_h3_1⟩
  subst _v_a13_3
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_l12_1
  omega

private theorem carry06_bound_finish
    (_v_a13_1 _v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_l13_1 : Nat)
    (_h0 : 10≤_v_a13_1)
    (_h1 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧ _v_l15_3=1)
    (_h2 : _v_l13_2=(_v_a13_1+_v_l13_1)/10) :
    False := by
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  omega

private theorem carry06_small19
    (_v_l19_4 _v_a19_3 _v_l19_3 : Nat)
    (_h0 : _v_l19_4=(_v_a19_3+_v_l19_3)/10)
    (_h1 : _v_l19_4=0) :
    _v_a19_3+_v_l19_3<10 := by
  subst _v_l19_4
  omega

private theorem carry06_last19
    (_v_a19_3 _v_l19_3 _v_a20_3 _v_h19_4 : Nat)
    (_h0 : _v_a19_3+_v_l19_3<10)
    (_h1 : _v_l19_3≤1)
    (_h2 : _v_a20_3=(_v_a19_3+_v_l19_3)%10+(_v_a19_3+_v_h19_4)%10)
    (_h3 : _v_h19_4=0)
    (_h4 : _v_a20_3=4 ∨ _v_a20_3=13) :
    _v_a19_3=2 ∨ _v_a19_3=6 := by
  subst _v_h19_4
  rcases _h4 with h4 | h13 <;> omega

private theorem carry06_zero_inlet17
    (_v_a17_3 _v_l17_3 : Nat)
    (_h0 : (_v_a17_3=0 ∧ _v_l17_3=1) ∨ (_v_a17_3=5 ∧ _v_l17_3=0))
    (_h1 : _v_a17_3=0) :
    _v_l17_3=1 := by
  subst _v_a17_3
  omega

private theorem carry06_zero_last18
    (_v_a17_3 _v_l17_3 _v_a18_3 _v_h17_4 : Nat)
    (_h0 : _v_a17_3=0)
    (_h1 : _v_l17_3=1)
    (_h2 : _v_a18_3=(_v_a17_3+_v_l17_3)%10+(_v_a17_3+_v_h17_4)%10)
    (_h3 : _v_h17_4=0) :
    _v_a18_3=1 := by
  subst _v_a17_3
  subst _v_l17_3
  subst _v_h17_4
  omega

private theorem carry06_zero_reduced19
    (_v_a18_3 _v_h18_3 _v_h18_4 _v_l18_3 _v_a18_2 _v_l18_2 _v_a19_3 : Nat)
    (_h0 : _v_a18_3=1)
    (_h1 : _v_h18_3=(_v_a18_3+_v_h18_4)/10)
    (_h2 : _v_h18_4=0)
    (_h3 : _v_l18_3≤1)
    (_h4 : _v_l18_3=(_v_a18_2+_v_l18_2)/10)
    (_h5 : _v_a19_3=(_v_a18_3+_v_l18_3)%10+(_v_a18_2+_v_h18_3)%10) :
    _v_a19_3=1+(_v_a18_2+_v_l18_2)/10+_v_a18_2%10 := by
  subst _v_a18_3
  subst _v_h18_4
  omega

private theorem carry06_zero_fiber17
    (_v_a18_2 _v_a17_2 _v_l17_2 _v_l17_3 _v_h17_3 _v_a17_3 _v_h17_4 : Nat)
    (_h0 : _v_a18_2=1 ∨ _v_a18_2=5 ∨ _v_a18_2=10 ∨ _v_a18_2=14)
    (_h1 : _v_a17_2≤18)
    (_h2 : _v_l17_2≤1)
    (_h3 : _v_l17_3=(_v_a17_2+_v_l17_2)/10)
    (_h4 : _v_h17_3=(_v_a17_3+_v_h17_4)/10)
    (_h5 : _v_h17_4=0)
    (_h6 : _v_a17_3=0)
    (_h7 : _v_l17_3=1)
    (_h8 : _v_a18_2=(_v_a17_2+_v_l17_2)%10+(_v_a17_2+_v_h17_3)%10) :
    _v_a17_2=10 ∨ _v_a17_2=12 ∨ _v_a17_2=15 ∨ _v_a17_2=17 := by
  subst _v_h17_4
  subst _v_a17_3
  subst _v_l17_3
  rcases _h0 with h1 | h5 | h10 | h14 <;> omega

private theorem carry06_five_inlet17
    (_v_a17_3 _v_l17_3 : Nat)
    (_h0 : (_v_a17_3=0 ∧ _v_l17_3=1) ∨ (_v_a17_3=5 ∧ _v_l17_3=0))
    (_h1 : _v_a17_3=5) :
    _v_l17_3=0 := by
  subst _v_a17_3
  omega

private theorem carry06_five_last18
    (_v_a17_3 _v_l17_3 _v_a18_3 _v_h17_4 : Nat)
    (_h0 : _v_a17_3=5)
    (_h1 : _v_l17_3=0)
    (_h2 : _v_a18_3=(_v_a17_3+_v_l17_3)%10+(_v_a17_3+_v_h17_4)%10)
    (_h3 : _v_h17_4=0) :
    _v_a18_3=10 := by
  subst _v_a17_3
  subst _v_l17_3
  subst _v_h17_4
  omega

private theorem carry06_five_reduced19
    (_v_a18_3 _v_h18_3 _v_h18_4 _v_l18_3 _v_a18_2 _v_l18_2 _v_a19_3 : Nat)
    (_h0 : _v_a18_3=10)
    (_h1 : _v_h18_3=(_v_a18_3+_v_h18_4)/10)
    (_h2 : _v_h18_4=0)
    (_h3 : _v_l18_3≤1)
    (_h4 : _v_l18_3=(_v_a18_2+_v_l18_2)/10)
    (_h5 : _v_a19_3=(_v_a18_3+_v_l18_3)%10+(_v_a18_2+_v_h18_3)%10) :
    _v_a19_3=(_v_a18_2+_v_l18_2)/10+(_v_a18_2+1)%10 := by
  subst _v_a18_3
  subst _v_h18_4
  omega

private theorem carry06_five_fiber17
    (_v_a18_2 _v_a17_2 _v_l17_2 _v_l17_3 _v_h17_3 _v_a17_3 _v_h17_4 : Nat)
    (_h0 : _v_a18_2=1 ∨ _v_a18_2=5 ∨ _v_a18_2=10 ∨ _v_a18_2=14)
    (_h1 : _v_a17_2≤18)
    (_h2 : _v_l17_2≤1)
    (_h3 : _v_l17_3=(_v_a17_2+_v_l17_2)/10)
    (_h4 : _v_h17_3=(_v_a17_3+_v_h17_4)/10)
    (_h5 : _v_h17_4=0)
    (_h6 : _v_a17_3=5)
    (_h7 : _v_l17_3=0)
    (_h8 : _v_a18_2=(_v_a17_2+_v_l17_2)%10+(_v_a17_2+_v_h17_3)%10) :
    _v_a17_2=0 ∨ _v_a17_2=2 ∨ _v_a17_2=5 ∨ _v_a17_2=7 := by
  subst _v_h17_4
  subst _v_a17_3
  subst _v_l17_3
  rcases _h0 with h1 | h5 | h10 | h14 <;> omega

private theorem carry06_twelve_carry11
    (_v_a11_0 _v_l11_0 _v_l11_1 : Nat)
    (_h0 : _v_a11_0=12)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_l11_1=(_v_a11_0+_v_l11_0)/10) :
    _v_l11_1=1 := by
  subst _v_a11_0
  omega

private theorem carry06_twelve_row12
    (_v_a11_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_h11_4 _v_l11_0 _v_l11_1 _v_l11_2 _v_l11_3 _v_h11_1 _v_h11_2 _v_h11_3 _v_a12_0 _v_a12_1 _v_a12_2 _v_a12_3 : Nat)
    (_h0 : _v_a11_0=12)
    (_h1 : _v_a11_1=5)
    (_h2 : _v_a11_2=2)
    (_h3 : _v_a11_3=5)
    (_h4 : _v_h11_4=0)
    (_h5 : _v_l11_0≤1)
    (_h6 : _v_l11_1=1)
    (_h7 : _v_l11_2=(_v_a11_1+_v_l11_1)/10)
    (_h8 : _v_l11_3=(_v_a11_2+_v_l11_2)/10)
    (_h9 : _v_h11_1=(_v_a11_1+_v_h11_2)/10)
    (_h10 : _v_h11_2=(_v_a11_2+_v_h11_3)/10)
    (_h11 : _v_h11_3=(_v_a11_3+_v_h11_4)/10)
    (_h12 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+(_v_a11_0+_v_h11_1)%10)
    (_h13 : _v_a12_1=(_v_a11_1+_v_l11_1)%10+(_v_a11_1+_v_h11_2)%10)
    (_h14 : _v_a12_2=(_v_a11_2+_v_l11_2)%10+(_v_a11_2+_v_h11_3)%10)
    (_h15 : _v_a12_3=(_v_a11_3+_v_l11_3)%10+(_v_a11_3+_v_h11_4)%10) :
    _v_a12_0=4+_v_l11_0 ∧ _v_a12_1=11 ∧ _v_a12_2=4 ∧ _v_a12_3=10 := by
  subst _v_a11_0
  subst _v_a11_1
  subst _v_a11_2
  subst _v_a11_3
  subst _v_h11_4
  subst _v_l11_1
  omega

private theorem carry06_twelve_carry12
    (_v_a12_0 _v_l11_0 _v_a12_1 _v_a12_2 _v_a12_3 _v_l12_0 _v_l12_1 : Nat)
    (_h0 : _v_a12_0=4+_v_l11_0 ∧ _v_a12_1=11 ∧ _v_a12_2=4 ∧ _v_a12_3=10)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_l12_0≤1)
    (_h3 : _v_l12_1=(_v_a12_0+_v_l12_0)/10) :
    _v_l12_1=0 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a12_1
  subst _v_a12_2
  subst _v_a12_3
  omega

private theorem carry06_twelve_row13
    (_v_a12_0 _v_l11_0 _v_a12_1 _v_a12_2 _v_a12_3 _v_l12_1 _v_h12_4 _v_l12_2 _v_l12_3 _v_h12_1 _v_h12_2 _v_h12_3 _v_a13_1 _v_a13_2 _v_a13_3 : Nat)
    (_h0 : _v_a12_0=4+_v_l11_0 ∧ _v_a12_1=11 ∧ _v_a12_2=4 ∧ _v_a12_3=10)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_l12_1=0)
    (_h3 : _v_h12_4=1)
    (_h4 : _v_l12_1≤1)
    (_h5 : _v_l12_2≤1)
    (_h6 : _v_l12_2=(_v_a12_1+_v_l12_1)/10)
    (_h7 : _v_l12_3=(_v_a12_2+_v_l12_2)/10)
    (_h8 : _v_h12_1=(_v_a12_1+_v_h12_2)/10)
    (_h9 : _v_h12_2=(_v_a12_2+_v_h12_3)/10)
    (_h10 : _v_h12_3=(_v_a12_3+_v_h12_4)/10)
    (_h11 : _v_a13_1=(_v_a12_1+_v_l12_1)%10+(_v_a12_0+_v_h12_1)%10)
    (_h12 : _v_a13_2=(_v_a12_2+_v_l12_2)%10+(_v_a12_1+_v_h12_2)%10)
    (_h13 : _v_a13_3=(_v_a12_3+_v_l12_3)%10+(_v_a12_2+_v_h12_3)%10) :
    _v_a13_1=6+_v_l11_0 ∧ _v_a13_2=6 ∧ _v_a13_3=5 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a12_1
  subst _v_a12_2
  subst _v_a12_3
  subst _v_l12_1
  subst _v_h12_4
  omega

private theorem carry06_twelve_row14
    (_v_a13_1 _v_l11_0 _v_a13_2 _v_a13_3 _v_l13_2 _v_h13_4 _v_l13_3 _v_h13_2 _v_h13_3 _v_a14_2 _v_a14_3 : Nat)
    (_h0 : _v_a13_1=6+_v_l11_0 ∧ _v_a13_2=6 ∧ _v_a13_3=5)
    (_h1 : _v_l13_2≤1)
    (_h2 : _v_h13_4=0)
    (_h3 : _v_l13_3=(_v_a13_2+_v_l13_2)/10)
    (_h4 : _v_h13_2=(_v_a13_2+_v_h13_3)/10)
    (_h5 : _v_h13_3=(_v_a13_3+_v_h13_4)/10)
    (_h6 : _v_a14_2=(_v_a13_2+_v_l13_2)%10+(_v_a13_2+_v_h13_3)%10)
    (_h7 : _v_a14_3=(_v_a13_3+_v_l13_3)%10+(_v_a13_3+_v_h13_4)%10) :
    _v_a14_2=12+_v_l13_2 ∧ _v_a14_3=10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a13_2
  subst _v_a13_3
  subst _v_h13_4
  omega

private theorem carry06_twelve_last15
    (_v_a14_2 _v_l13_2 _v_a14_3 _v_h14_4 _v_l14_2 _v_l14_3 _v_h14_3 _v_a15_3 : Nat)
    (_h0 : _v_a14_2=12+_v_l13_2 ∧ _v_a14_3=10)
    (_h1 : _v_l13_2≤1)
    (_h2 : _v_h14_4=0)
    (_h3 : _v_l14_2≤1)
    (_h4 : _v_l14_3=(_v_a14_2+_v_l14_2)/10)
    (_h5 : _v_h14_3=(_v_a14_3+_v_h14_4)/10)
    (_h6 : _v_a15_3=(_v_a14_3+_v_l14_3)%10+(_v_a14_2+_v_h14_3)%10) :
    _v_a15_3=4+_v_l13_2 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  subst _v_a14_3
  subst _v_h14_4
  change _v_h14_3=1 at _h5
  subst _v_h14_3
  have low3 : _v_l14_3=1 := by omega
  simp only [low3] at *
  omega

private theorem carry06_twelve_no_wrap15
    (_v_a15_3 _v_l13_2 _v_l15_3 : Nat)
    (_h0 : _v_a15_3=4+_v_l13_2)
    (_h1 : _v_l13_2≤1)
    (_h2 : _v_l15_3≤1) :
    _v_a15_3+_v_l15_3<10 := by
  omega

private theorem carry06_twelve_forced15
    (_v_a15_3 _v_l13_2 _v_a16_2 _v_l15_3 : Nat)
    (_h0 : _v_a15_3=4+_v_l13_2)
    (_h1 : _v_a16_2=2*_v_a15_3+_v_l15_3)
    (_h2 : _v_a16_2=4 ∨ _v_a16_2=9 ∨ _v_a16_2=13)
    (_h3 : _v_l13_2≤1)
    (_h4 : _v_l15_3≤1) :
    _v_l13_2=0 ∧ _v_a15_3=4 ∧ _v_l15_3=1 ∧ _v_a16_2=9 := by
  rcases _h2 with h4 | h9 | h13 <;> omega

private theorem carry06_twelve_second14
    (_v_a13_1 _v_l11_0 _v_a13_2 _v_a13_3 _v_l13_1 _v_h13_4 _v_h13_2 _v_h13_3 _v_a14_1 : Nat)
    (_h0 : _v_a13_1=6+_v_l11_0 ∧ _v_a13_2=6 ∧ _v_a13_3=5)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_l13_1≤1)
    (_h3 : _v_h13_4=0)
    (_h4 : _v_h13_2=(_v_a13_2+_v_h13_3)/10)
    (_h5 : _v_h13_3=(_v_a13_3+_v_h13_4)/10)
    (_h6 : _v_a14_1=(_v_a13_1+_v_l13_1)%10+(_v_a13_1+_v_h13_2)%10) :
    _v_a14_1=2*_v_a13_1+_v_l13_1 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a13_2
  subst _v_a13_3
  subst _v_h13_4
  omega

private theorem carry06_twelve_bounds14
    (_v_a13_1 _v_l11_0 _v_a13_2 _v_a13_3 _v_l13_1 _v_a14_1 : Nat)
    (_h0 : _v_a13_1=6+_v_l11_0 ∧ _v_a13_2=6 ∧ _v_a13_3=5)
    (_h1 : _v_l11_0≤1)
    (_h2 : _v_l13_1≤1)
    (_h3 : _v_a14_1=2*_v_a13_1+_v_l13_1) :
    12≤_v_a14_1 ∧ _v_a14_1≤15 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a13_2
  subst _v_a13_3
  omega

private theorem carry06_twelve_carry14
    (_v_a14_1 _v_l14_1 _v_l14_2 : Nat)
    (_h0 : 12≤_v_a14_1 ∧ _v_a14_1≤15)
    (_h1 : _v_l14_1≤1)
    (_h2 : _v_l14_2=(_v_a14_1+_v_l14_1)/10) :
    _v_l14_2=1 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  omega

private theorem carry06_twelve_second15
    (_v_a14_2 _v_l13_2 _v_a14_3 _v_a15_3 _v_l15_3 _v_a16_2 _v_l14_2 _v_h14_4 _v_h14_2 _v_h14_3 _v_a15_2 _v_a14_1 : Nat)
    (_h0 : _v_a14_2=12+_v_l13_2 ∧ _v_a14_3=10)
    (_h1 : _v_l13_2=0 ∧ _v_a15_3=4 ∧ _v_l15_3=1 ∧ _v_a16_2=9)
    (_h2 : _v_l14_2=1)
    (_h3 : _v_h14_4=0)
    (_h4 : _v_h14_2=(_v_a14_2+_v_h14_3)/10)
    (_h5 : _v_h14_3=(_v_a14_3+_v_h14_4)/10)
    (_h6 : _v_a15_2=(_v_a14_2+_v_l14_2)%10+(_v_a14_1+_v_h14_2)%10) :
    _v_a15_2=3+(_v_a14_1+1)%10 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3⟩
  subst _v_a14_3
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_l14_2
  subst _v_h14_4
  omega

private theorem carry06_twelve_upper15
    (_v_a15_2 _v_a14_1 : Nat)
    (_h0 : _v_a15_2=3+(_v_a14_1+1)%10)
    (_h1 : 12≤_v_a14_1 ∧ _v_a14_1≤15) :
    _v_a15_2≤9 := by
  rcases _h1 with ⟨_h1_0,_h1_1⟩
  omega

private theorem carry06_twelve_forced_middle15
    (_v_a15_2 _v_l15_2 _v_l15_3 _v_l13_2 _v_a15_3 _v_a16_2 : Nat)
    (_h0 : _v_a15_2≤9)
    (_h1 : _v_l15_2≤1)
    (_h2 : _v_l15_3=(_v_a15_2+_v_l15_2)/10)
    (_h3 : _v_l13_2=0 ∧ _v_a15_3=4 ∧ _v_l15_3=1 ∧ _v_a16_2=9) :
    _v_a15_2=9 ∧ _v_l15_2=1 := by
  rcases _h3 with ⟨_h3_0,_h3_1,_h3_2,_h3_3⟩
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  omega

private theorem carry06_twelve_first16
    (_v_a15_2 _v_l15_2 _v_a16_1 _v_h15_3 _v_a15_3 _v_h15_4 _v_l13_2 _v_l15_3 _v_a16_2 : Nat)
    (_h0 : _v_a15_2=9 ∧ _v_l15_2=1)
    (_h1 : _v_a16_1=(_v_a15_2+_v_l15_2)%10+(_v_a15_2+_v_h15_3)%10)
    (_h2 : _v_h15_3=(_v_a15_3+_v_h15_4)/10)
    (_h3 : _v_h15_4=0)
    (_h4 : _v_l13_2=0 ∧ _v_a15_3=4 ∧ _v_l15_3=1 ∧ _v_a16_2=9) :
    _v_a16_1=9 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  rcases _h4 with ⟨_h4_0,_h4_1,_h4_2,_h4_3⟩
  subst _v_a15_2
  subst _v_l15_2
  subst _v_h15_4
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  omega

private theorem carry06_twelve_last17
    (_v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_a16_3 _v_a17_3 _v_l17_3 _v_h16_4 _v_l16_2 _v_l16_3 _v_h16_3 : Nat)
    (_h0 : _v_l13_2=0 ∧ _v_a15_3=4 ∧ _v_l15_3=1 ∧ _v_a16_2=9)
    (_h1 : _v_a16_3=10)
    (_h2 : (_v_a17_3=0 ∧ _v_l17_3=1) ∨ (_v_a17_3=5 ∧ _v_l17_3=0))
    (_h3 : _v_h16_4=1)
    (_h4 : _v_l16_2≤1)
    (_h5 : _v_l16_3=(_v_a16_2+_v_l16_2)/10)
    (_h6 : _v_h16_3=(_v_a16_3+_v_h16_4)/10)
    (_h7 : _v_a17_3=(_v_a16_3+_v_l16_3)%10+(_v_a16_2+_v_h16_3)%10) :
    _v_a17_3=0 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a16_3
  subst _v_h16_4
  rcases _h2 with h0 | h5 <;> omega

private theorem carry06_twelve_carry16
    (_v_l16_2 : Nat)
    (_h0 : _v_l16_2≤1) :
    _v_l16_2=0 ∨ _v_l16_2=1 := by
  omega

private theorem carry06_twelve_finish
    (_v_l16_2 _v_a17_2 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_a16_1 _v_a16_3 _v_h16_4 _v_h16_2 _v_h16_3 : Nat)
    (_h0 : _v_l16_2=0 ∨ _v_l16_2=1)
    (_h1 : _v_a17_2=10 ∨ _v_a17_2=12 ∨ _v_a17_2=15 ∨ _v_a17_2=17)
    (_h2 : _v_l13_2=0 ∧ _v_a15_3=4 ∧ _v_l15_3=1 ∧ _v_a16_2=9)
    (_h3 : _v_a16_1=9)
    (_h4 : _v_a16_3=10)
    (_h5 : _v_h16_4=1)
    (_h6 : _v_h16_2=(_v_a16_2+_v_h16_3)/10)
    (_h7 : _v_h16_3=(_v_a16_3+_v_h16_4)/10)
    (_h8 : _v_a17_2=(_v_a16_2+_v_l16_2)%10+(_v_a16_1+_v_h16_2)%10) :
    False := by
  rcases _h2 with ⟨_h2_0,_h2_1,_h2_2,_h2_3⟩
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a16_1
  subst _v_a16_3
  subst _v_h16_4
  rcases _h0 with h0 | h1 <;> rcases _h1 with h10 | h12 | h15 | h17 <;> omega

private theorem carry06_twenty_row12
    (_v_a11_1 _v_a11_2 _v_a11_3 _v_h11_4 _v_l11_1 _v_l11_2 _v_l11_3 _v_h11_1 _v_h11_2 _v_h11_3 _v_a12_0 _v_a11_0 _v_l11_0 _v_a12_1 _v_a12_2 _v_a12_3 : Nat)
    (_h0 : _v_a11_1=6)
    (_h1 : _v_a11_2=2)
    (_h2 : _v_a11_3=5)
    (_h3 : _v_h11_4=0)
    (_h4 : _v_l11_1≤1)
    (_h5 : _v_l11_2=(_v_a11_1+_v_l11_1)/10)
    (_h6 : _v_l11_3=(_v_a11_2+_v_l11_2)/10)
    (_h7 : _v_h11_1=(_v_a11_1+_v_h11_2)/10)
    (_h8 : _v_h11_2=(_v_a11_2+_v_h11_3)/10)
    (_h9 : _v_h11_3=(_v_a11_3+_v_h11_4)/10)
    (_h10 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+(_v_a11_0+_v_h11_1)%10)
    (_h11 : _v_a12_1=(_v_a11_1+_v_l11_1)%10+(_v_a11_1+_v_h11_2)%10)
    (_h12 : _v_a12_2=(_v_a11_2+_v_l11_2)%10+(_v_a11_2+_v_h11_3)%10)
    (_h13 : _v_a12_3=(_v_a11_3+_v_l11_3)%10+(_v_a11_3+_v_h11_4)%10) :
    _v_a12_0=(_v_a11_0+_v_l11_0)%10+_v_a11_0%10 ∧
        _v_a12_1=12+_v_l11_1 ∧ _v_a12_2=4 ∧ _v_a12_3=10 := by
  subst _v_a11_1
  subst _v_a11_2
  subst _v_a11_3
  subst _v_h11_4
  omega

private theorem carry06_twenty_row13
    (_v_a12_0 _v_a11_0 _v_l11_0 _v_a12_1 _v_l11_1 _v_a12_2 _v_a12_3 _v_h12_4 _v_l12_1 _v_l12_2 _v_l12_3 _v_h12_1 _v_h12_2 _v_h12_3 _v_a13_1 _v_a13_2 _v_a13_3 : Nat)
    (_h0 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+_v_a11_0%10 ∧
        _v_a12_1=12+_v_l11_1 ∧ _v_a12_2=4 ∧ _v_a12_3=10)
    (_h1 : _v_l11_1≤1)
    (_h2 : _v_h12_4=1)
    (_h3 : _v_l12_1≤1)
    (_h4 : _v_l12_2≤1)
    (_h5 : _v_l12_2=(_v_a12_1+_v_l12_1)/10)
    (_h6 : _v_l12_3=(_v_a12_2+_v_l12_2)/10)
    (_h7 : _v_h12_1=(_v_a12_1+_v_h12_2)/10)
    (_h8 : _v_h12_2=(_v_a12_2+_v_h12_3)/10)
    (_h9 : _v_h12_3=(_v_a12_3+_v_h12_4)/10)
    (_h10 : _v_a13_1=(_v_a12_1+_v_l12_1)%10+(_v_a12_0+_v_h12_1)%10)
    (_h11 : _v_a13_2=(_v_a12_2+_v_l12_2)%10+(_v_a12_1+_v_h12_2)%10)
    (_h12 : _v_a13_3=(_v_a12_3+_v_l12_3)%10+(_v_a12_2+_v_h12_3)%10) :
    _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
        _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a12_2
  subst _v_a12_3
  subst _v_h12_4
  change _v_h12_3=1 at _h9
  subst _v_h12_3
  change _v_h12_2=0 at _h8
  subst _v_h12_2
  have high1 : _v_h12_1=1 := by omega
  simp only [high1] at *
  have low2 : _v_l12_2=1 := by omega
  simp only [low2] at *
  change _v_l12_3=0 at _h6
  subst _v_l12_3
  clear _h0_0
  omega

private theorem carry06_twenty_row14
    (_v_a13_1 _v_l11_1 _v_l12_1 _v_a12_0 _v_a13_2 _v_a13_3 _v_l13_2 _v_h13_4 _v_l13_3 _v_h13_2 _v_h13_3 _v_a14_2 _v_a14_3 : Nat)
    (_h0 : _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
        _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5)
    (_h1 : _v_l11_1≤1)
    (_h2 : _v_l13_2≤1)
    (_h3 : _v_h13_4=0)
    (_h4 : _v_l13_3=(_v_a13_2+_v_l13_2)/10)
    (_h5 : _v_h13_2=(_v_a13_2+_v_h13_3)/10)
    (_h6 : _v_h13_3=(_v_a13_3+_v_h13_4)/10)
    (_h7 : _v_a14_2=(_v_a13_2+_v_l13_2)%10+(_v_a13_2+_v_h13_3)%10)
    (_h8 : _v_a14_3=(_v_a13_3+_v_l13_3)%10+(_v_a13_3+_v_h13_4)%10) :
    _v_a14_2=14+2*_v_l11_1+_v_l13_2 ∧ _v_a14_3=10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  subst _v_a13_3
  subst _v_h13_4
  omega

private theorem carry06_twenty_forced15
    (_v_a15_3 _v_l11_1 _v_l13_2 _v_a16_2 _v_l15_3 : Nat)
    (_h0 : _v_a15_3=6+2*_v_l11_1+_v_l13_2)
    (_h1 : _v_a16_2=2*_v_a15_3+_v_l15_3)
    (_h2 : _v_a16_2=4 ∨ _v_a16_2=9 ∨ _v_a16_2=13) :
    _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13 := by
  rcases _h2 with h4 | h9 | h13 <;> omega

private theorem carry06_twenty_second14
    (_v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_a13_1 _v_l13_1 _v_l12_1 _v_a12_0 _v_a13_2 _v_a13_3 _v_h13_4 _v_h13_2 _v_h13_3 _v_a14_1 : Nat)
    (_h0 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h1 : _v_l13_2=(_v_a13_1+_v_l13_1)/10)
    (_h2 : _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
        _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5)
    (_h3 : _v_h13_4=0)
    (_h4 : _v_h13_2=(_v_a13_2+_v_h13_3)/10)
    (_h5 : _v_h13_3=(_v_a13_3+_v_h13_4)/10)
    (_h6 : _v_a14_1=(_v_a13_1+_v_l13_1)%10+(_v_a13_1+_v_h13_2)%10) :
    _v_a14_1=2*_v_a13_1+_v_l13_1 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3,_h0_4⟩
  rcases _h2 with ⟨_h2_0,_h2_1,_h2_2⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a13_3
  subst _v_h13_4
  omega

private theorem carry06_twenty_second15
    (_v_a14_2 _v_l11_1 _v_l13_2 _v_a14_3 _v_a15_3 _v_l15_3 _v_a16_2 _v_l14_2 _v_h14_4 _v_h14_2 _v_h14_3 _v_a15_2 _v_a14_1 : Nat)
    (_h0 : _v_a14_2=14+2*_v_l11_1+_v_l13_2 ∧ _v_a14_3=10)
    (_h1 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h2 : _v_l14_2≤1)
    (_h3 : _v_h14_4=0)
    (_h4 : _v_h14_2=(_v_a14_2+_v_h14_3)/10)
    (_h5 : _v_h14_3=(_v_a14_3+_v_h14_4)/10)
    (_h6 : _v_a15_2=(_v_a14_2+_v_l14_2)%10+(_v_a14_1+_v_h14_2)%10) :
    _v_a15_2=4+_v_l14_2+(_v_a14_1+1)%10 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3,_h1_4⟩
  subst _v_a14_3
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_h14_4
  omega

private theorem carry06_twenty_bounds_middle15
    (_v_a15_2 _v_l14_2 _v_a14_1 _v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_l15_2 : Nat)
    (_h0 : _v_a15_2=4+_v_l14_2+(_v_a14_1+1)%10)
    (_h1 : _v_l14_2≤1)
    (_h2 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h3 : _v_l15_3=(_v_a15_2+_v_l15_2)/10)
    (_h4 : _v_l15_2≤1) :
    9≤_v_a15_2 ∧ _v_a15_2≤14 := by
  rcases _h2 with ⟨_h2_0,_h2_1,_h2_2,_h2_3,_h2_4⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  omega

private theorem carry06_twenty_upper16
    (_v_a15_2 _v_l15_2 _v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_h15_3 _v_h15_4 _v_a16_1 : Nat)
    (_h0 : 9≤_v_a15_2 ∧ _v_a15_2≤14)
    (_h1 : _v_l15_2≤1)
    (_h2 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h3 : _v_l15_3=(_v_a15_2+_v_l15_2)/10)
    (_h4 : _v_h15_3=(_v_a15_3+_v_h15_4)/10)
    (_h5 : _v_h15_4=0)
    (_h6 : _v_a16_1=(_v_a15_2+_v_l15_2)%10+(_v_a15_2+_v_h15_3)%10) :
    _v_a16_1≤9 := by
  rcases _h0 with ⟨_h0_0,_h0_1⟩
  rcases _h2 with ⟨_h2_0,_h2_1,_h2_2,_h2_3,_h2_4⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_h15_4
  by_cases hsmall : _v_a15_2<10 <;> omega

private theorem carry06_twenty_last17
    (_v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_a16_3 _v_h16_4 _v_l16_2 _v_l16_3 _v_h16_3 _v_a17_3 : Nat)
    (_h0 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h1 : _v_a16_3=10)
    (_h2 : _v_h16_4=1)
    (_h3 : _v_l16_2≤1)
    (_h4 : _v_l16_3=(_v_a16_2+_v_l16_2)/10)
    (_h5 : _v_h16_3=(_v_a16_3+_v_h16_4)/10)
    (_h6 : _v_a17_3=(_v_a16_3+_v_l16_3)%10+(_v_a16_2+_v_h16_3)%10) :
    _v_a17_3=5 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3,_h0_4⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a16_3
  subst _v_h16_4
  omega

private theorem carry06_twenty_penult17
    (_v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_a16_3 _v_h16_4 _v_l16_2 _v_h16_2 _v_h16_3 _v_a17_2 _v_a16_1 : Nat)
    (_h0 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h1 : _v_a16_3=10)
    (_h2 : _v_h16_4=1)
    (_h3 : _v_l16_2≤1)
    (_h4 : _v_h16_2=(_v_a16_2+_v_h16_3)/10)
    (_h5 : _v_h16_3=(_v_a16_3+_v_h16_4)/10)
    (_h6 : _v_a17_2=(_v_a16_2+_v_l16_2)%10+(_v_a16_1+_v_h16_2)%10) :
    _v_a17_2=3+_v_l16_2+(_v_a16_1+1)%10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3,_h0_4⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a16_3
  subst _v_h16_4
  omega

private theorem carry06_twenty_first16
    (_v_a16_1 _v_a17_2 _v_l16_2 _v_l16_1 : Nat)
    (_h0 : _v_a16_1≤9)
    (_h1 : _v_a17_2=0 ∨ _v_a17_2=2 ∨ _v_a17_2=5 ∨ _v_a17_2=7)
    (_h2 : _v_a17_2=3+_v_l16_2+(_v_a16_1+1)%10)
    (_h3 : _v_l16_1≤1)
    (_h4 : _v_l16_2=(_v_a16_1+_v_l16_1)/10) :
    _v_a16_1=1 ∨ _v_a16_1=3 := by
  by_cases hn : _v_a16_1=9
  · rcases _h1 with h0 | h2 | h5 | h7 <;> omega
  · have hc : _v_l16_2=0 := by omega
    rcases _h1 with h0 | h2 | h5 | h7 <;> omega

private theorem carry06_twenty_forced_middle15
    (_v_a16_1 _v_a15_2 _v_l15_2 _v_l11_1 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_h15_3 _v_h15_4 : Nat)
    (_h0 : _v_a16_1=1 ∨ _v_a16_1=3)
    (_h1 : 9≤_v_a15_2 ∧ _v_a15_2≤14)
    (_h2 : _v_l15_2≤1)
    (_h3 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h4 : _v_l15_3=(_v_a15_2+_v_l15_2)/10)
    (_h5 : _v_h15_3=(_v_a15_3+_v_h15_4)/10)
    (_h6 : _v_h15_4=0)
    (_h7 : _v_a16_1=(_v_a15_2+_v_l15_2)%10+(_v_a15_2+_v_h15_3)%10) :
    (_v_a15_2=10 ∨ _v_a15_2=11) ∧ _v_l15_2=1 := by
  rcases _h1 with ⟨_h1_0,_h1_1⟩
  rcases _h3 with ⟨_h3_0,_h3_1,_h3_2,_h3_3,_h3_4⟩
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_h15_4
  rcases _h0 with h1 | h3 <;> omega

private theorem carry06_twenty_second13
    (_v_a14_1 _v_a13_1 _v_l13_1 : Nat)
    (_h0 : _v_a14_1=5 ∨ _v_a14_1=6 ∨ _v_a14_1=14 ∨ _v_a14_1=15)
    (_h1 : _v_a14_1=2*_v_a13_1+_v_l13_1)
    (_h2 : _v_l13_1≤1) :
    _v_a13_1=2 ∨ _v_a13_1=3 ∨ _v_a13_1=7 := by
  rcases _h0 with h5 | h6 | h14 | h15 <;> omega

private theorem carry06_twenty_first12
    (_v_a11_0 _v_a12_0 _v_l11_0 _v_a12_1 _v_l11_1 _v_a12_2 _v_a12_3 : Nat)
    (_h0 : _v_a11_0≤7)
    (_h1 : _v_a12_0=(_v_a11_0+_v_l11_0)%10+_v_a11_0%10 ∧
        _v_a12_1=12+_v_l11_1 ∧ _v_a12_2=4 ∧ _v_a12_3=10)
    (_h2 : _v_l11_0≤1) :
    _v_a12_0=2*_v_a11_0+_v_l11_0 := by
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3⟩
  subst _v_a12_2
  subst _v_a12_3
  omega

private theorem carry06_twenty_finish
    (_v_a12_0 _v_a11_0 _v_l11_0 : Nat)
    (_h0 : _v_a12_0=2*_v_a11_0+_v_l11_0)
    (_h1 : _v_a12_0=0 ∨ _v_a12_0=4 ∨ _v_a12_0=9 ∨ _v_a12_0=13)
    (_h2 : _v_l11_0≤1) :
    (_v_a11_0=0 ∧ _v_l11_0=0) ∨ (_v_a11_0=2 ∧ _v_l11_0=0) ∨ (_v_a11_0=4 ∧ _v_l11_0=1) ∨ (_v_a11_0=6 ∧ _v_l11_0=1) := by
  rcases _h1 with h0 | h4 | h9 | h13 <;> omega

private theorem carry06_zero_penult18_eq1
    (_v_a19_3 _v_a18_2 _v_l18_2 : Nat)
    (_h0 : _v_a19_3=1+(_v_a18_2+_v_l18_2)/10+_v_a18_2%10)
    (_h1 : _v_a19_3=2) :
    1=(_v_a18_2+_v_l18_2)/10+(_v_a18_2+0)%10 := by
  subst _v_a19_3
  omega

private theorem carry06_zero_penult18_eq5
    (_v_a19_3 _v_a18_2 _v_l18_2 : Nat)
    (_h0 : _v_a19_3=1+(_v_a18_2+_v_l18_2)/10+_v_a18_2%10)
    (_h1 : _v_a19_3=6) :
    5=(_v_a18_2+_v_l18_2)/10+(_v_a18_2+0)%10 := by
  subst _v_a19_3
  omega

private theorem carry06_five_penult18_eq2
    (_v_a19_3 _v_a18_2 _v_l18_2 : Nat)
    (_h0 : _v_a19_3=(_v_a18_2+_v_l18_2)/10+(_v_a18_2+1)%10)
    (_h1 : _v_a19_3=2) :
    2=(_v_a18_2+_v_l18_2)/10+(_v_a18_2+1)%10 := by
  subst _v_a19_3
  omega

private theorem carry06_five_penult18_eq6
    (_v_a19_3 _v_a18_2 _v_l18_2 : Nat)
    (_h0 : _v_a19_3=(_v_a18_2+_v_l18_2)/10+(_v_a18_2+1)%10)
    (_h1 : _v_a19_3=6) :
    6=(_v_a18_2+_v_l18_2)/10+(_v_a18_2+1)%10 := by
  subst _v_a19_3
  omega

private theorem carry06_twenty_middle14_eq6
    (_v_a15_2 _v_l14_2 _v_a14_1 _v_l14_1 : Nat)
    (_h0 : _v_a15_2=4+_v_l14_2+(_v_a14_1+1)%10)
    (_h1 : _v_l14_2=(_v_a14_1+_v_l14_1)/10)
    (_h2 : _v_a15_2=10) :
    6=(_v_a14_1+_v_l14_1)/10+(_v_a14_1+1)%10 := by
  subst _v_a15_2
  omega

private theorem carry06_twenty_middle14_eq7
    (_v_a15_2 _v_l14_2 _v_a14_1 _v_l14_1 : Nat)
    (_h0 : _v_a15_2=4+_v_l14_2+(_v_a14_1+1)%10)
    (_h1 : _v_l14_2=(_v_a14_1+_v_l14_1)/10)
    (_h2 : _v_a15_2=11) :
    7=(_v_a14_1+_v_l14_1)/10+(_v_a14_1+1)%10 := by
  subst _v_a15_2
  omega

private theorem carry06_twenty_first12_eq0
    (_v_a13_1 _v_l11_1 _v_l12_1 _v_a12_0 _v_a13_2 _v_a13_3 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_l12_0 : Nat)
    (_h0 : _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
        _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5)
    (_h1 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h2 : _v_l12_1=(_v_a12_0+_v_l12_0)/10)
    (_h3 : _v_a13_1=2) :
    0=(_v_a12_0+_v_l12_0)/10+(_v_a12_0+1)%10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3,_h1_4⟩
  subst _v_a13_3
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a13_1
  omega

private theorem carry06_twenty_first12_eq1
    (_v_a13_1 _v_l11_1 _v_l12_1 _v_a12_0 _v_a13_2 _v_a13_3 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_l12_0 : Nat)
    (_h0 : _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
        _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5)
    (_h1 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h2 : _v_l12_1=(_v_a12_0+_v_l12_0)/10)
    (_h3 : _v_a13_1=3) :
    1=(_v_a12_0+_v_l12_0)/10+(_v_a12_0+1)%10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3,_h1_4⟩
  subst _v_a13_3
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a13_1
  omega

private theorem carry06_twenty_first12_eq5
    (_v_a13_1 _v_l11_1 _v_l12_1 _v_a12_0 _v_a13_2 _v_a13_3 _v_l13_2 _v_a15_3 _v_l15_3 _v_a16_2 _v_l12_0 : Nat)
    (_h0 : _v_a13_1=2+_v_l11_1+_v_l12_1+(_v_a12_0+1)%10 ∧
        _v_a13_2=7+_v_l11_1 ∧ _v_a13_3=5)
    (_h1 : _v_l11_1=0 ∧ _v_l13_2=0 ∧ _v_a15_3=6 ∧
        _v_l15_3=1 ∧ _v_a16_2=13)
    (_h2 : _v_l12_1=(_v_a12_0+_v_l12_0)/10)
    (_h3 : _v_a13_1=7) :
    5=(_v_a12_0+_v_l12_0)/10+(_v_a12_0+1)%10 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2⟩
  rcases _h1 with ⟨_h1_0,_h1_1,_h1_2,_h1_3,_h1_4⟩
  subst _v_a13_3
  subst _v_l11_1
  subst _v_l13_2
  subst _v_a15_3
  subst _v_l15_3
  subst _v_a16_2
  subst _v_a13_1
  omega

private theorem carry06_carry_bad_small_row10
    (_v_a9_0 _v_a9_1 _v_a9_2 _v_a9_3 _v_h9_4 _v_l9_0 _v_l9_1 _v_l9_2 _v_l9_3 _v_h9_0 _v_h9_1 _v_h9_2 _v_h9_3 _v_a10_0 _v_a10_1 _v_a10_2 _v_a10_3 _v_y _v_p _v_s9 : Nat)
    (_h0 : _v_a9_0=6 ∧ _v_a9_1=10 ∧ _v_a9_2=10 ∧ _v_a9_3=6)
    (_h1 : _v_h9_4=0)
    (_h2 : _v_l9_0≤1)
    (_h3 : _v_l9_1≤1)
    (_h4 : _v_l9_2≤1)
    (_h5 : _v_l9_1=(_v_a9_0+_v_l9_0)/10)
    (_h6 : _v_l9_2=(_v_a9_1+_v_l9_1)/10)
    (_h7 : _v_l9_3=(_v_a9_2+_v_l9_2)/10)
    (_h8 : _v_h9_0=(_v_a9_0+_v_h9_1)/10)
    (_h9 : _v_h9_1=(_v_a9_1+_v_h9_2)/10)
    (_h10 : _v_h9_2=(_v_a9_2+_v_h9_3)/10)
    (_h11 : _v_h9_3=(_v_a9_3+_v_h9_4)/10)
    (_h12 : _v_a10_0=(_v_a9_0+_v_l9_0)%10+(_v_a9_0+_v_h9_1)%10)
    (_h13 : _v_a10_1=(_v_a9_1+_v_l9_1)%10+(_v_a9_1+_v_h9_2)%10)
    (_h14 : _v_a10_2=(_v_a9_2+_v_l9_2)%10+(_v_a9_2+_v_h9_3)%10)
    (_h15 : _v_a10_3=(_v_a9_3+_v_l9_3)%10+(_v_a9_3+_v_h9_4)%10)
    (_h16 : _v_s9≤1)
    (_h17 : _v_l9_0=(_v_y+_v_s9)/10)
    (_h18 : _v_p=(_v_y+_v_s9)%10+(_v_y+_v_h9_0)%10)
    (_h19 : (_v_y=6 ∧ _v_s9=1) ∨ (_v_y=7 ∧ _v_s9=0)) :
    _v_a10_0=13 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧
          _v_a10_3=13 ∧ (_v_p=13 ∨ _v_p=14) := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a9_0
  subst _v_a9_1
  subst _v_a9_2
  subst _v_a9_3
  subst _v_h9_4
  rcases _h19 with h6 | h7 <;> omega

private theorem carry06_carry_bad_small_row11
    (_v_a10_0 _v_a10_1 _v_a10_2 _v_a10_3 _v_h10_4 _v_l10_0 _v_l10_1 _v_l10_2 _v_l10_3 _v_h10_0 _v_h10_1 _v_h10_2 _v_h10_3 _v_a11_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_p _v_s10 : Nat)
    (_h0 : _v_a10_0=13 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧
          _v_a10_3=13 ∧ (_v_p=13 ∨ _v_p=14))
    (_h1 : _v_h10_4=1)
    (_h2 : _v_l10_0≤1)
    (_h3 : _v_l10_1≤1)
    (_h4 : _v_l10_2≤1)
    (_h5 : _v_l10_3≤1)
    (_h6 : _v_l10_1=(_v_a10_0+_v_l10_0)/10)
    (_h7 : _v_l10_2=(_v_a10_1+_v_l10_1)/10)
    (_h8 : _v_l10_3=(_v_a10_2+_v_l10_2)/10)
    (_h9 : _v_h10_0=(_v_a10_0+_v_h10_1)/10)
    (_h10 : _v_h10_1=(_v_a10_1+_v_h10_2)/10)
    (_h11 : _v_h10_2=(_v_a10_2+_v_h10_3)/10)
    (_h12 : _v_h10_3=(_v_a10_3+_v_h10_4)/10)
    (_h13 : _v_a11_0=(_v_a10_0+_v_l10_0)%10+(_v_p+_v_h10_0)%10)
    (_h14 : _v_a11_1=(_v_a10_1+_v_l10_1)%10+(_v_a10_0+_v_h10_1)%10)
    (_h15 : _v_a11_2=(_v_a10_2+_v_l10_2)%10+(_v_a10_1+_v_h10_2)%10)
    (_h16 : _v_a11_3=(_v_a10_3+_v_l10_3)%10+(_v_a10_2+_v_h10_3)%10)
    (_h17 : _v_l10_0=(_v_p+_v_s10)/10)
    (_h18 : _v_s10≤1) :
    (_v_a11_0=8 ∨ _v_a11_0=9) ∧
          _v_a11_1=5 ∧ _v_a11_2=2 ∧ _v_a11_3=5 := by
  subst _v_h10_4
  rcases _h0 with ⟨rfl,rfl,rfl,rfl,hp⟩
  rcases hp with h13 | h14 <;> omega

private theorem carry06_carry_bad_large_row10
    (_v_a9_0 _v_a9_1 _v_a9_2 _v_a9_3 _v_h9_4 _v_l9_0 _v_l9_1 _v_l9_2 _v_l9_3 _v_h9_0 _v_h9_1 _v_h9_2 _v_h9_3 _v_a10_0 _v_a10_1 _v_a10_2 _v_a10_3 _v_y _v_p _v_s9 : Nat)
    (_h0 : _v_a9_0=6 ∧ _v_a9_1=10 ∧ _v_a9_2=10 ∧ _v_a9_3=6)
    (_h1 : _v_h9_4=0)
    (_h2 : _v_l9_0≤1)
    (_h3 : _v_l9_1≤1)
    (_h4 : _v_l9_2≤1)
    (_h5 : _v_l9_1=(_v_a9_0+_v_l9_0)/10)
    (_h6 : _v_l9_2=(_v_a9_1+_v_l9_1)/10)
    (_h7 : _v_l9_3=(_v_a9_2+_v_l9_2)/10)
    (_h8 : _v_h9_0=(_v_a9_0+_v_h9_1)/10)
    (_h9 : _v_h9_1=(_v_a9_1+_v_h9_2)/10)
    (_h10 : _v_h9_2=(_v_a9_2+_v_h9_3)/10)
    (_h11 : _v_h9_3=(_v_a9_3+_v_h9_4)/10)
    (_h12 : _v_a10_0=(_v_a9_0+_v_l9_0)%10+(_v_a9_0+_v_h9_1)%10)
    (_h13 : _v_a10_1=(_v_a9_1+_v_l9_1)%10+(_v_a9_1+_v_h9_2)%10)
    (_h14 : _v_a10_2=(_v_a9_2+_v_l9_2)%10+(_v_a9_2+_v_h9_3)%10)
    (_h15 : _v_a10_3=(_v_a9_3+_v_l9_3)%10+(_v_a9_3+_v_h9_4)%10)
    (_h16 : _v_s9≤1)
    (_h17 : _v_l9_0=(_v_y+_v_s9)/10)
    (_h18 : _v_p=(_v_y+_v_s9)%10+(_v_y+_v_h9_0)%10)
    (_h19 : (_v_y=10 ∧ _v_s9=0) ∨ (_v_y=11 ∧ _v_s9=1)) :
    _v_a10_0=14 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧
          _v_a10_3=13 ∧ (_v_p=0 ∨ _v_p=3) := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a9_0
  subst _v_a9_1
  subst _v_a9_2
  subst _v_a9_3
  subst _v_h9_4
  rcases _h19 with h10 | h11 <;> omega

private theorem carry06_carry_bad_large_row11
    (_v_a10_0 _v_a10_1 _v_a10_2 _v_a10_3 _v_h10_4 _v_l10_0 _v_l10_1 _v_l10_2 _v_l10_3 _v_h10_0 _v_h10_1 _v_h10_2 _v_h10_3 _v_a11_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_p _v_s10 : Nat)
    (_h0 : _v_a10_0=14 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧
          _v_a10_3=13 ∧ (_v_p=0 ∨ _v_p=3))
    (_h1 : _v_h10_4=1)
    (_h2 : _v_l10_0≤1)
    (_h3 : _v_l10_1≤1)
    (_h4 : _v_l10_2≤1)
    (_h5 : _v_l10_3≤1)
    (_h6 : _v_l10_1=(_v_a10_0+_v_l10_0)/10)
    (_h7 : _v_l10_2=(_v_a10_1+_v_l10_1)/10)
    (_h8 : _v_l10_3=(_v_a10_2+_v_l10_2)/10)
    (_h9 : _v_h10_0=(_v_a10_0+_v_h10_1)/10)
    (_h10 : _v_h10_1=(_v_a10_1+_v_h10_2)/10)
    (_h11 : _v_h10_2=(_v_a10_2+_v_h10_3)/10)
    (_h12 : _v_h10_3=(_v_a10_3+_v_h10_4)/10)
    (_h13 : _v_a11_0=(_v_a10_0+_v_l10_0)%10+(_v_p+_v_h10_0)%10)
    (_h14 : _v_a11_1=(_v_a10_1+_v_l10_1)%10+(_v_a10_0+_v_h10_1)%10)
    (_h15 : _v_a11_2=(_v_a10_2+_v_l10_2)%10+(_v_a10_1+_v_h10_2)%10)
    (_h16 : _v_a11_3=(_v_a10_3+_v_l10_3)%10+(_v_a10_2+_v_h10_3)%10)
    (_h17 : _v_l10_0=(_v_p+_v_s10)/10)
    (_h18 : _v_s10≤1) :
    (_v_a11_0=5 ∨ _v_a11_0=8) ∧
          _v_a11_1=6 ∧ _v_a11_2=2 ∧ _v_a11_3=5 := by
  subst _v_h10_4
  rcases _h0 with ⟨rfl,rfl,rfl,rfl,hp⟩
  rcases hp with hp0 | hp3 <;> omega

private theorem carry06_value_bad_row10
    (_v_a9_0 _v_a9_1 _v_a9_2 _v_a9_3 _v_h9_4 _v_l9_0 _v_l9_1 _v_l9_2 _v_l9_3 _v_h9_0 _v_h9_1 _v_h9_2 _v_h9_3 _v_a10_0 _v_a10_1 _v_a10_2 _v_a10_3 _v_y _v_p _v_s9 : Nat)
    (_h0 : _v_a9_0=6 ∧ _v_a9_1=10 ∧ _v_a9_2=10 ∧ _v_a9_3=6)
    (_h1 : _v_h9_4=0)
    (_h2 : _v_l9_0≤1)
    (_h3 : _v_l9_1≤1)
    (_h4 : _v_l9_2≤1)
    (_h5 : _v_l9_1=(_v_a9_0+_v_l9_0)/10)
    (_h6 : _v_l9_2=(_v_a9_1+_v_l9_1)/10)
    (_h7 : _v_l9_3=(_v_a9_2+_v_l9_2)/10)
    (_h8 : _v_h9_0=(_v_a9_0+_v_h9_1)/10)
    (_h9 : _v_h9_1=(_v_a9_1+_v_h9_2)/10)
    (_h10 : _v_h9_2=(_v_a9_2+_v_h9_3)/10)
    (_h11 : _v_h9_3=(_v_a9_3+_v_h9_4)/10)
    (_h12 : _v_a10_0=(_v_a9_0+_v_l9_0)%10+(_v_a9_0+_v_h9_1)%10)
    (_h13 : _v_a10_1=(_v_a9_1+_v_l9_1)%10+(_v_a9_1+_v_h9_2)%10)
    (_h14 : _v_a10_2=(_v_a9_2+_v_l9_2)%10+(_v_a9_2+_v_h9_3)%10)
    (_h15 : _v_a10_3=(_v_a9_3+_v_l9_3)%10+(_v_a9_3+_v_h9_4)%10)
    (_h16 : _v_s9≤1)
    (_h17 : _v_l9_0=(_v_y+_v_s9)/10)
    (_h18 : _v_p=(_v_y+_v_s9)%10+(_v_y+_v_h9_0)%10)
    (_h19 : (_v_y=12 ∨ _v_y=13 ∨ _v_y=16 ∨ _v_y=17 ∨ _v_y=18) ∨ (_v_y=14 ∧ _v_s9=0)) :
    _v_a10_0=14 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧
        _v_a10_3=13 ∧ ((4≤_v_p ∧ _v_p≤8) ∨ (12≤_v_p ∧ _v_p≤17)) := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a9_0
  subst _v_a9_1
  subst _v_a9_2
  subst _v_a9_3
  subst _v_h9_4
  rcases _h19 with hv | h14
  · rcases hv with h12 | h13 | h16 | h17 | h18 <;> omega
  · omega

private theorem carry06_value_bad_row11
    (_v_a10_0 _v_a10_1 _v_a10_2 _v_a10_3 _v_h10_4 _v_l10_0 _v_l10_1 _v_l10_2 _v_l10_3 _v_h10_0 _v_h10_1 _v_h10_2 _v_h10_3 _v_a11_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_p _v_s10 : Nat)
    (_h0 : _v_a10_0=14 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧
        _v_a10_3=13 ∧ ((4≤_v_p ∧ _v_p≤8) ∨ (12≤_v_p ∧ _v_p≤17)))
    (_h1 : _v_h10_4=1)
    (_h2 : _v_l10_0≤1)
    (_h3 : _v_l10_1≤1)
    (_h4 : _v_l10_2≤1)
    (_h5 : _v_l10_3≤1)
    (_h6 : _v_l10_1=(_v_a10_0+_v_l10_0)/10)
    (_h7 : _v_l10_2=(_v_a10_1+_v_l10_1)/10)
    (_h8 : _v_l10_3=(_v_a10_2+_v_l10_2)/10)
    (_h9 : _v_h10_0=(_v_a10_0+_v_h10_1)/10)
    (_h10 : _v_h10_1=(_v_a10_1+_v_h10_2)/10)
    (_h11 : _v_h10_2=(_v_a10_2+_v_h10_3)/10)
    (_h12 : _v_h10_3=(_v_a10_3+_v_h10_4)/10)
    (_h13 : _v_a11_0=(_v_a10_0+_v_l10_0)%10+(_v_p+_v_h10_0)%10)
    (_h14 : _v_a11_1=(_v_a10_1+_v_l10_1)%10+(_v_a10_0+_v_h10_1)%10)
    (_h15 : _v_a11_2=(_v_a10_2+_v_l10_2)%10+(_v_a10_1+_v_h10_2)%10)
    (_h16 : _v_a11_3=(_v_a10_3+_v_l10_3)%10+(_v_a10_2+_v_h10_3)%10)
    (_h17 : _v_l10_0=(_v_p+_v_s10)/10)
    (_h18 : _v_s10≤1) :
    8≤_v_a11_0 ∧ _v_a11_1=6 ∧ _v_a11_2=2 ∧ _v_a11_3=5 := by
  subst _v_h10_4
  rcases _h0 with ⟨rfl,rfl,rfl,rfl,hp⟩
  change _v_h10_3=1 at _h12
  subst _v_h10_3
  change _v_h10_2=0 at _h11
  subst _v_h10_2
  change _v_h10_1=0 at _h10
  subst _v_h10_1
  change _v_h10_0=1 at _h9
  subst _v_h10_0
  have low1 : _v_l10_1=1 := by omega
  simp only [low1] at *
  change _v_l10_2=0 at _h7
  subst _v_l10_2
  change _v_l10_3=0 at _h8
  subst _v_l10_3
  rcases hp with hlo | hhi
  · have carryQuotient : (_v_p+_v_s10)/10=0 := by omega
    have low0 : _v_l10_0=0 := _h17.trans carryQuotient
    have quotient : (_v_p+1)/10=0 := by omega
    have remainder : (_v_p+1)%10=_v_p+1 := by omega
    rw [low0,remainder] at _h13
    change _v_a11_0=4+(_v_p+1) at _h13
    have first : _v_a11_0=_v_p+5 := by omega
    omega
  · have carryQuotient : (_v_p+_v_s10)/10=1 := by omega
    have low0 : _v_l10_0=1 := _h17.trans carryQuotient
    have quotient : (_v_p+1)/10=1 := by omega
    have remainder : (_v_p+1)%10=_v_p-9 := by omega
    rw [low0,remainder] at _h13
    change _v_a11_0=5+(_v_p-9) at _h13
    have first : _v_a11_0=_v_p-4 := by omega
    omega

private theorem carry06_late_reverse9
    (_v_a9_0 _v_a9_1 _v_a9_2 _v_a9_3 _v_h9_4 _v_h9_0 _v_h9_1 _v_h9_2 _v_h9_3 : Nat)
    (_h0 : _v_a9_0=6 ∧ _v_a9_1=10 ∧ _v_a9_2=10 ∧ _v_a9_3=6)
    (_h1 : _v_h9_4=0)
    (_h2 : _v_h9_0=(_v_a9_0+_v_h9_1)/10)
    (_h3 : _v_h9_1=(_v_a9_1+_v_h9_2)/10)
    (_h4 : _v_h9_2=(_v_a9_2+_v_h9_3)/10)
    (_h5 : _v_h9_3=(_v_a9_3+_v_h9_4)/10) :
    _v_h9_0=0 ∧ _v_h9_1=1 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a9_0
  subst _v_a9_1
  subst _v_a9_2
  subst _v_a9_3
  subst _v_h9_4
  omega

private theorem carry06_late_row10
    (_v_a9_0 _v_a9_1 _v_a9_2 _v_a9_3 _v_h9_4 _v_l9_0 _v_l9_1 _v_l9_2 _v_l9_3 _v_h9_0 _v_h9_1 _v_h9_2 _v_h9_3 _v_a10_0 _v_a10_1 _v_a10_2 _v_a10_3 : Nat)
    (_h0 : _v_a9_0=6 ∧ _v_a9_1=10 ∧ _v_a9_2=10 ∧ _v_a9_3=6)
    (_h1 : _v_h9_4=0)
    (_h2 : _v_l9_0≤1)
    (_h3 : _v_l9_1≤1)
    (_h4 : _v_l9_2≤1)
    (_h5 : _v_l9_1=(_v_a9_0+_v_l9_0)/10)
    (_h6 : _v_l9_2=(_v_a9_1+_v_l9_1)/10)
    (_h7 : _v_l9_3=(_v_a9_2+_v_l9_2)/10)
    (_h8 : _v_h9_0=(_v_a9_0+_v_h9_1)/10)
    (_h9 : _v_h9_1=(_v_a9_1+_v_h9_2)/10)
    (_h10 : _v_h9_2=(_v_a9_2+_v_h9_3)/10)
    (_h11 : _v_h9_3=(_v_a9_3+_v_h9_4)/10)
    (_h12 : _v_a10_0=(_v_a9_0+_v_l9_0)%10+(_v_a9_0+_v_h9_1)%10)
    (_h13 : _v_a10_1=(_v_a9_1+_v_l9_1)%10+(_v_a9_1+_v_h9_2)%10)
    (_h14 : _v_a10_2=(_v_a9_2+_v_l9_2)%10+(_v_a9_2+_v_h9_3)%10)
    (_h15 : _v_a10_3=(_v_a9_3+_v_l9_3)%10+(_v_a9_3+_v_h9_4)%10) :
    _v_a10_0=13+_v_l9_0 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧ _v_a10_3=13 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a9_0
  subst _v_a9_1
  subst _v_a9_2
  subst _v_a9_3
  subst _v_h9_4
  omega

private theorem carry06_late_row11
    (_v_a10_0 _v_l9_0 _v_a10_1 _v_a10_2 _v_a10_3 _v_h10_4 _v_l10_0 _v_l10_1 _v_l10_2 _v_l10_3 _v_h10_0 _v_h10_1 _v_h10_2 _v_h10_3 _v_a11_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_p : Nat)
    (_h0 : _v_a10_0=13+_v_l9_0 ∧ _v_a10_1=1 ∧ _v_a10_2=1 ∧ _v_a10_3=13)
    (_h1 : _v_h10_4=1)
    (_h2 : _v_l10_0≤1)
    (_h3 : _v_l10_1≤1)
    (_h4 : _v_l10_2≤1)
    (_h5 : _v_l10_3≤1)
    (_h6 : _v_l10_1=(_v_a10_0+_v_l10_0)/10)
    (_h7 : _v_l10_2=(_v_a10_1+_v_l10_1)/10)
    (_h8 : _v_l10_3=(_v_a10_2+_v_l10_2)/10)
    (_h9 : _v_h10_0=(_v_a10_0+_v_h10_1)/10)
    (_h10 : _v_h10_1=(_v_a10_1+_v_h10_2)/10)
    (_h11 : _v_h10_2=(_v_a10_2+_v_h10_3)/10)
    (_h12 : _v_h10_3=(_v_a10_3+_v_h10_4)/10)
    (_h13 : _v_a11_0=(_v_a10_0+_v_l10_0)%10+(_v_p+_v_h10_0)%10)
    (_h14 : _v_a11_1=(_v_a10_1+_v_l10_1)%10+(_v_a10_0+_v_h10_1)%10)
    (_h15 : _v_a11_2=(_v_a10_2+_v_l10_2)%10+(_v_a10_1+_v_h10_2)%10)
    (_h16 : _v_a11_3=(_v_a10_3+_v_l10_3)%10+(_v_a10_2+_v_h10_3)%10)
    (_h17 : _v_l9_0≤1) :
    _v_a11_0=3+_v_l9_0+_v_l10_0+(_v_p+1)%10 ∧
      _v_a11_1=5+_v_l9_0 ∧ _v_a11_2=2 ∧ _v_a11_3=5 := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  subst _v_a10_1
  subst _v_a10_2
  subst _v_a10_3
  subst _v_h10_4
  change _v_h10_3=1 at _h12
  subst _v_h10_3
  change _v_h10_2=0 at _h11
  subst _v_h10_2
  change _v_h10_1=0 at _h10
  subst _v_h10_1
  have high0 : _v_h10_0=1 := by omega
  simp only [high0] at *
  have low1 : _v_l10_1=1 := by omega
  simp only [low1] at *
  change _v_l10_2=0 at _h7
  subst _v_l10_2
  change _v_l10_3=0 at _h8
  subst _v_l10_3
  omega

private theorem carry06_late_selected
    (_v_a11_0 _v_l9_0 _v_l10_0 _v_a11_1 _v_a11_2 _v_a11_3 _v_h9_0 _v_h9_1 _v_y _v_p _v_s9 _v_s10 : Nat)
    (_h0 : _v_a11_0=3+_v_l9_0+_v_l10_0+(_v_p+1)%10 ∧
      _v_a11_1=5+_v_l9_0 ∧ _v_a11_2=2 ∧ _v_a11_3=5)
    (_h1 : _v_h9_0=0 ∧ _v_h9_1=1)
    (_h2 : _v_l9_0=(_v_y+_v_s9)/10)
    (_h3 : _v_l10_0=(_v_p+_v_s10)/10)
    (_h4 : _v_p=(_v_y+_v_s9)%10+(_v_y+_v_h9_0)%10)
    (_h5 : _v_s9≤1)
    (_h6 : _v_s10≤1)
    (_h7 : _v_y=11 ∨ (_v_y=4 ∧ _v_s9=0) ∨ (_v_y=8 ∧ _v_s9=1) ∨ (_v_y=15 ∧ _v_s9=1)) :
    (_v_a11_1=5 ∧ _v_a11_0=12) ∨
        (_v_a11_1=6 ∧ (_v_a11_0=7 ∨ _v_a11_0=8)) := by
  rcases _h0 with ⟨_h0_0,_h0_1,_h0_2,_h0_3⟩
  rcases _h1 with ⟨_h1_0,_h1_1⟩
  subst _v_a11_2
  subst _v_a11_3
  subst _v_h9_0
  subst _v_h9_1
  rcases _h7 with h11 | h4 | h8 | h15
  · subst _v_y
    have s9cases : _v_s9=0 ∨ _v_s9=1 := by omega
    rcases s9cases with rfl | rfl <;> subst _v_p <;> omega
  · rcases h4 with ⟨rfl,rfl⟩
    subst _v_p
    omega
  · rcases h8 with ⟨rfl,rfl⟩
    subst _v_p
    omega
  · rcases h15 with ⟨rfl,rfl⟩
    subst _v_p
    omega

/-- The genuine forward carry entering the phase-nine fifth-last cap
cell. For width at least5, complete-row index3+w equals8+(w-5). -/
def fifthLastLowAtNine (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (3+(R 0).length)

/-- Additional scalar refinement for a phase-eleven tail [5 or8,6,2,5].
This is a new source-only draft, separate from the frozen three endpoints.
The physical wrapper below supplies all premises from the same return. -/
private theorem phase_eleven_six_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (ha : A 11 0=5 ∨ A 11 0=8)
    (hb : A 11 1=6) (hc : A 11 2=2) (hd : A 11 3=5)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0) : False := by
  have late := existingPhaseNineRefinementLateFibers A L H hA hL hlow hhigh h16 h17
    (heven 16 (Or.inr (Or.inr rfl)) 3 (by decide) (by decide))
    (hodd 17 (Or.inr (Or.inr rfl)) 3 (by decide))
    raw16 term16 term18 exit17
  have l110 := hL 11 0
  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by decide)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by decide)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by decide)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by decide)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by decide)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by decide)
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (Or.inl rfl) 0 (by decide)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (Or.inl rfl) 1 (by decide)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (Or.inl rfl) 2 (by decide)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (Or.inl rfl) 3 (by decide)
  have l120 := hL 12 0
  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by decide)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by decide)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by decide)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by decide)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by decide)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by decide)
  have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (Or.inl rfl) 1 (by decide) (by decide)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (Or.inl rfl) 2 (by decide) (by decide)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (Or.inl rfl) 3 (by decide) (by decide)

  have l131 := hL 13 1
  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by decide)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by decide)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by decide)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by decide)
  have od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 := hodd 13 (Or.inr (Or.inl rfl)) 1 (by decide)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (Or.inr (Or.inl rfl)) 3 (by decide)

  have l141 := hL 14 1
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by decide)
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by decide)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := hhigh 14 2 (by decide)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by decide)
  have ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 := heven 14 (Or.inr (Or.inl rfl)) 2 (by decide) (by decide)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)

  have l152 := hL 15 2
  have l153 := hL 15 3
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by decide)
  have hi153 : H 15 3=(A 15 3+H 15 4)/10 := hhigh 15 3 (by decide)
  have l161 := hL 16 1
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by decide)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by decide)
  have hi162 : H 16 2=(A 16 2+H 16 3)/10 := hhigh 16 2 (by decide)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by decide)
  have ev162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10 := heven 16 (Or.inr (Or.inr rfl)) 2 (by decide) (by decide)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 := heven 16 (Or.inr (Or.inr rfl)) 3 (by decide) (by decide)
  have l172 := hL 17 2
  have lo172 : L 17 3=(A 17 2+L 17 2)/10 := hlow 17 2 (by decide)


  rcases ha with hfive | height
  · have row12 : A 12 0=10+L 11 0 ∧ A 12 1=12 ∧
        A 12 2=4 ∧ A 12 3=10 :=
      carry06_five_row12 (A 11 0) (A 11 1) (A 11 2) (A 11 3) (H 11 4) (L 11 0) (L 11 1) (L 11 2) (L 11 3) (H 11 1) (H 11 2) (H 11 3) (A 12 0) (A 12 1) (A 12 2) (A 12 3) hfive hb hc hd h11 l110 lo110 lo111 lo112 hi111 hi112 hi113 od110 od111 od112 od113
    have row13 : A 13 1=4+L 11 0 ∧ A 13 2=7 ∧ A 13 3=5 :=
      carry06_five_row13 (A 12 0) (L 11 0) (A 12 1) (A 12 2) (A 12 3) (H 12 4) (L 12 0) (L 12 1) (L 12 2) (L 12 3) (H 12 1) (H 12 2) (H 12 3) (A 13 1) (A 13 2) (A 13 3) row12 l110 h12 l120 l121 l122 lo120 lo121 lo122 hi121 hi122 hi123 ev121 ev122 ev123
    have row14 : 8≤A 14 1 ∧ A 14 1≤11 ∧ A 14 2=14 ∧ A 14 3=10 :=
      carry06_five_row14 (A 13 1) (L 11 0) (A 13 2) (A 13 3) (H 13 4) (L 13 1) (L 13 2) (L 13 3) (H 13 2) (H 13 3) (A 14 1) (A 14 2) (A 14 3) row13 l110 h13 l131 l132 lo131 lo132 hi132 hi133 od131 od132 od133
    have row15 : A 15 3=6 ∧
        A 15 2=4+(A 14 1+L 14 1)/10+(A 14 1+1)%10 :=
      carry06_five_row15 (A 14 1) (A 14 2) (A 14 3) (H 14 4) (L 14 1) (L 14 2) (L 14 3) (H 14 2) (H 14 3) (A 15 2) (A 15 3) row14 h14 l141 l142 lo141 lo142 hi142 hi143 ev142 ev143
    have p16 : A 16 2=12+L 15 3 :=
      carry06_five_penult16 (A 15 3) (A 15 2) (A 14 1) (L 14 1) (L 15 3) (A 16 2) row15 l153 crop15last
    have forced : A 16 2=13 ∧ L 15 3=1 :=
      carry06_five_late16 (A 16 2) (L 15 3) p16 (late.2.2.2)
    have middle15 : A 14 1=8 ∧ A 15 2=13 :=
      carry06_five_middle15 (A 14 1) (A 14 2) (A 14 3) (A 15 3) (A 15 2) (L 14 1) (A 16 2) (L 15 3) (L 15 2) (L 14 2) row14 row15 forced lo152 l152 lo141 l141
    have middle16 : A 16 1=6+L 15 2 :=
      carry06_five_middle16 (A 14 1) (A 15 2) (A 15 3) (L 14 1) (L 15 2) (H 15 3) (H 15 4) (A 16 1) middle15 row15 l152 hi153 h15 crop15middle
    have row17 : 10≤A 17 2 ∧ A 17 2≤11 ∧ A 17 3=5 :=
      carry06_five_row17 (A 16 1) (L 15 2) (A 16 2) (L 15 3) (A 16 3) (H 16 4) (L 16 1) (L 16 2) (L 16 3) (H 16 2) (H 16 3) (A 17 2) (A 17 3) middle16 l152 forced (late.1) h16 l161 l162 lo161 lo162 hi162 hi163 ev162 ev163
    have lastCarry17 : L 17 3=1 :=
      carry06_five_carry17 (A 17 2) (A 17 3) (L 17 2) (L 17 3) row17 l172 lo172
    exact carry06_five_finish (A 17 2) (A 17 3) (L 17 3) row17 lastCarry17 (late.2.2.1)
  · have row12 : A 12 0=16+L 11 0 ∧ A 12 1=12 ∧
        A 12 2=4 ∧ A 12 3=10 :=
      carry06_eight_row12 (A 11 0) (A 11 1) (A 11 2) (A 11 3) (H 11 4) (L 11 0) (L 11 1) (L 11 2) (L 11 3) (H 11 1) (H 11 2) (H 11 3) (A 12 0) (A 12 1) (A 12 2) (A 12 3) height hb hc hd h11 l110 lo110 lo111 lo112 hi111 hi112 hi113 od110 od111 od112 od113
    have row13 : A 13 1=10+L 11 0 ∧ A 13 2=7 ∧ A 13 3=5 :=
      carry06_eight_row13 (A 12 0) (L 11 0) (A 12 1) (A 12 2) (A 12 3) (H 12 4) (L 12 0) (L 12 1) (L 12 2) (L 12 3) (H 12 1) (H 12 2) (H 12 3) (A 13 1) (A 13 2) (A 13 3) row12 l110 h12 l120 l121 l122 lo120 lo121 lo122 hi121 hi122 hi123 ev121 ev122 ev123
    have row14 : A 14 2=15 ∧ A 14 3=10 :=
      carry06_eight_row14 (A 13 1) (L 11 0) (A 13 2) (A 13 3) (H 13 4) (L 13 1) (L 13 2) (L 13 3) (H 13 2) (H 13 3) (A 14 2) (A 14 3) row13 l110 h13 l131 l132 lo131 lo132 hi132 hi133 od132 od133
    have last15 : A 15 3=7 :=
      carry06_eight_last15 (A 14 2) (A 14 3) (H 14 4) (L 14 2) (L 14 3) (H 14 3) (A 15 3) row14 h14 l142 lo142 hi143 ev143
    have middle16 : A 16 2=14+L 15 3 :=
      carry06_eight_penult16 (A 15 3) (L 15 3) (A 16 2) last15 l153 crop15last
    exact carry06_eight_finish (A 16 2) (L 15 3) middle16 (late.2.2.2)

/-- A phase-eleven actual tail [a,6,2,5] cannot have a=5 or a=8. -/
theorem returning_phase_eleven_six_tail_obstruction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2)
    (hd : capCell k R 11 1=5) :
    capCell k R 11 4≠5 ∧ capCell k R 11 4≠8 := by
  have impossible (ha : capCell k R 11 4=5 ∨ capCell k R 11 4=8) : False := by
    let Q := fun u => fullRow k R u
    let j := 4+(R 0).length
    let A := fun u i => cell (Q u) (j+i)
    let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
    let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
    have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
      existingPhaseElevenEdge k R hk h u
    have hlen (u : Nat) : (Q u).length=j+4 := by
      have hb := (existingPhaseElevenPorts u).1
      have hr := existingPhaseElevenWidth k R hk h u
      simpa only [Q,fullRow,List.length_append,hb,hr,j] using
        (existingCarry06AnchorLength 4 (R 0).length 4 (by decide))
    have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
        (rightFrameAt u).targetLeft.length=0 := by
      have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 := existingCarry06ZeroCropPhases u hu
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hA (u i : Nat) : A u i≤18 :=
      existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
    have hL (u i : Nat) : L u i≤1 :=
      existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
        (j+i) (low_in_le u)
    have hlow (u i : Nat) (hi : i≤3) :
        L u (i+1)=(A u i+L u i)/10 := by
      have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      simpa only [A,L,Nat.add_assoc] using hh
    have hhigh (u i : Nat) (hi : i≤3) :
        H u i=(A u i+H u (i+1))/10 := by
      have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      simpa only [A,H,Nat.add_assoc] using hh
    have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
      change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
      rw [←hlen u,List.drop_length] <;> rfl
    have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
      change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
      rw [←hlen u,List.take_length]
    have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
      existingPhaseNineRefinementReverseHead (Q u) (j+3) (by rw [hlen] <;> exact existingCarry06LastLength j 3)
    have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17)
        (i : Nat) (hi : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hp : ¬u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
        (by rw [hcrop u hb] <;> exact Nat.zero_le _)
        (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
    have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16)
        (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hp : u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi3)
        (by rw [hcrop u hb] <;> exact Nat.zero_le _)
        (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi3)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
    have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by decide
      have hj : j+3-1=j+2 := existingCarry06CropIndex j 2
      have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
        change H 15 4=0
        rw [hhighEnd] <;> rfl
      have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
        (hedge 15) (existingCarry06AnchorPositive 4 (R 0).length 3 (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 3 (by decide))
        (by rw [hc] <;> exact existingCarry06AnchorPositive 4 (R 0).length 3 (by decide))
        (by rw [hc,hj,hlen] <;> exact existingCarry06TailLt j 3 2 (by decide))
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
    have crop15middle : A 16 1=
        (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by decide
      have hj : j+2-1=j+1 := existingCarry06CropIndex j 1
      have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
        (hedge 15) (existingCarry06AnchorPositive 4 (R 0).length 2 (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 2 (by decide))
        (by rw [hc] <;> exact existingCarry06AnchorPositive 4 (R 0).length 2 (by decide))
        (by rw [hc,hj,hlen] <;> exact existingCarry06TailLt j 3 1 (by decide))
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
    have raw16 : A 16 3=10+L 15 4 := by
      have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
        exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
      have fhi : (rightFrameAt 15).highIn=0 := rfl
      have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
      have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
      have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
      have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
      have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
      have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
      have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
          then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
        have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
            exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := existingCarry06BitCases _ he
        rcases hb with hb | hb
        · simpa only [hb,ite_true,Nat.add_zero] using fl0
        · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
      have hwin : frameWindow (rightFrameAt 15) (Q 15)=
          window (Q 15) (rightFrameAt 15).lowIn 0
            [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
        simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
      have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
          10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
        rw [hwin]
        have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
          (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
        exact hh.trans (existingCarry06RawFive (exitCarry (Q 15) (rightFrameAt 15).lowIn))
      have hout := (hedge 15).2.2.1
      change frameWindow (rightFrameAt 15) (Q 15)=
        (rightFrameAt 15).targetLeft++Q 16++[] at hout
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
        rw [hc,hlen]
        exact existingCarry06CropLength j 3
      have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
        (j+3) (by rw [hlen] <;> exact existingCarry06TailLt j 3 3 (by decide))
      rw [hj] at hm
      have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
      have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
        hh.trans hm
      rw [hlowEnd]
      exact ht.symm.trans hraw
    have term16 : 2=L 16 4+(A 16 3+1)%10 := by
      have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
        (by rw [existingPhaseElevenWidth k R hk h 16] <;> exact existingCarry06WidthPositive (R 0).length hw) (hedge 16)
        (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
      change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
        ((Q 16).reverse.headD 0+1)%10 at ht
      simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
    have term18 : 1=L 18 4+A 18 3%10 := by
      have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
        (by rw [existingPhaseElevenWidth k R hk h 18] <;> exact existingCarry06WidthPositive (R 0).length hw) (hedge 18)
        (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
      change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
        ((Q 18).reverse.headD 0+0)%10 at ht
      simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
      exact existingCarry06TerminalEighteen (L 18 4) (A 18 3%10) ht
    have exit17 : L 17 4=0 := by
      rw [hlowEnd]
      exact existingPhaseNineRefinementOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
        (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
      have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
      have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
        rw [hb]
        exact existingCarry06CapIndex 4 (R 0).length 4 i (by decide)
          hw (Nat.le_trans hi (by decide : 3≤4))
      change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
        (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
      rw [hj]
      exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
        ((R 0).length-(4-i))
    have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by decide)
    have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by decide)
    have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by decide)
    have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by decide)
    exact phase_eleven_six_scalar A L H hA hL hlow hhigh
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) hodd heven
      (by simpa only [hc0] using ha) (by simpa only [hc1] using hb)
      (by simpa only [hc2] using hc) (by simpa only [hc3] using hd)
      raw16 crop15last crop15middle term16 term18 exit17
  exact ⟨fun ha => impossible (Or.inl ha),fun ha => impossible (Or.inr ha)⟩

/-- Under the actual phase-nine tail [6,10,10,6], the values6,7,10,11
each force the displayed actual forward carry. Other values and remaining
tails are not classified or asserted to occur by this theorem. -/
theorem returning_phase_nine_fifth_last_carry_restriction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    (capCell k R 9 5=6 → fifthLastLowAtNine k R=0) ∧
    (capCell k R 9 5=7 → fifthLastLowAtNine k R=1) ∧
    (capCell k R 9 5=10 → fifthLastLowAtNine k R=1) ∧
    (capCell k R 9 5=11 → fifthLastLowAtNine k R=0) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let y := cell (Q 9) (j-1)
  let p := cell (Q 10) (j-1)
  let s9 := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let s10 := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb,hr,j] using
      (existingCarry06AnchorLength 4 (R 0).length 4 (by decide))
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      rw [hb]
      exact existingCarry06CapIndex 4 (R 0).length 4 i (by decide)
        (Nat.le_trans (by decide : 4≤5) hw) (Nat.le_trans hi (by decide : 3≤4))
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      rw [hb]
      exact existingCarry06CapPredecessor 4 (R 0).length 4 (by decide) hw
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have hs9cap : s9=fifthLastLowAtNine k R := by
    have hj : j-1=3+(R 0).length := carry06_predecessor_anchor (R 0).length
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by decide)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by decide)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by decide)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by decide)
    exact ⟨h0.trans ha,h1.trans hb,h2.trans hc,h3.trans hd⟩
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (existingCarry06PredecessorPositive 4 (R 0).length (by decide))
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 4 (R 0).length 0 (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 0 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 0 (by decide))
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi3)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi3)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by decide)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by decide)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by decide)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by decide)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by decide)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by decide)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by decide)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by decide)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by decide)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by decide)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by decide)
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by decide)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by decide)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by decide)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by decide)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by decide)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by decide)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by decide)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by decide) (by decide)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by decide) (by decide)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by decide) (by decide)
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by decide)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by decide)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by decide)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by decide)
  have impossible
      (hbad : ((y=6 ∧ s9=1) ∨ (y=7 ∧ s9=0)) ∨
        ((y=10 ∧ s9=0) ∨ (y=11 ∧ s9=1))) : False := by
    rcases hbad with hsmall | hlarge
    · have row10 : A 10 0=13 ∧ A 10 1=1 ∧ A 10 2=1 ∧
          A 10 3=13 ∧ (p=13 ∨ p=14) :=
      carry06_carry_bad_small_row10 (A 9 0) (A 9 1) (A 9 2) (A 9 3) (H 9 4) (L 9 0) (L 9 1) (L 9 2) (L 9 3) (H 9 0) (H 9 1) (H 9 2) (H 9 3) (A 10 0) (A 10 1) (A 10 2) (A 10 3) (y) (p) (s9) start h9 l90 l91 l92 lo90 lo91 lo92 hi90 hi91 hi92 hi93 od90 od91 od92 od93 hs9 inlet9 predecessor9 hsmall
      have row11 : (A 11 0=8 ∨ A 11 0=9) ∧
          A 11 1=5 ∧ A 11 2=2 ∧ A 11 3=5 :=
      carry06_carry_bad_small_row11 (A 10 0) (A 10 1) (A 10 2) (A 10 3) (H 10 4) (L 10 0) (L 10 1) (L 10 2) (L 10 3) (H 10 0) (H 10 1) (H 10 2) (H 10 3) (A 11 0) (A 11 1) (A 11 2) (A 11 3) (p) (s10) row10 h10 l100 l101 l102 l103 lo100 lo101 lo102 hi100 hi101 hi102 hi103 edge100 ev101 ev102 ev103 inlet10 hs10
      have noTail := returning_phase_eleven_tail_obstruction k R hk h
        (Nat.le_trans (by decide : 4≤5) hw)
        (c1.symm.trans row11.2.1) (c2.symm.trans row11.2.2.1)
        (c3.symm.trans row11.2.2.2)
      rcases row11.1 with hh | hh
      · exact noTail.1 (c0.symm.trans hh)
      · exact noTail.2 (c0.symm.trans hh)
    · have row10 : A 10 0=14 ∧ A 10 1=1 ∧ A 10 2=1 ∧
          A 10 3=13 ∧ (p=0 ∨ p=3) :=
      carry06_carry_bad_large_row10 (A 9 0) (A 9 1) (A 9 2) (A 9 3) (H 9 4) (L 9 0) (L 9 1) (L 9 2) (L 9 3) (H 9 0) (H 9 1) (H 9 2) (H 9 3) (A 10 0) (A 10 1) (A 10 2) (A 10 3) (y) (p) (s9) start h9 l90 l91 l92 lo90 lo91 lo92 hi90 hi91 hi92 hi93 od90 od91 od92 od93 hs9 inlet9 predecessor9 hlarge
      have row11 : (A 11 0=5 ∨ A 11 0=8) ∧
          A 11 1=6 ∧ A 11 2=2 ∧ A 11 3=5 :=
      carry06_carry_bad_large_row11 (A 10 0) (A 10 1) (A 10 2) (A 10 3) (H 10 4) (L 10 0) (L 10 1) (L 10 2) (L 10 3) (H 10 0) (H 10 1) (H 10 2) (H 10 3) (A 11 0) (A 11 1) (A 11 2) (A 11 3) (p) (s10) row10 h10 l100 l101 l102 l103 lo100 lo101 lo102 hi100 hi101 hi102 hi103 edge100 ev101 ev102 ev103 inlet10 hs10
      have noTail := returning_phase_eleven_six_tail_obstruction k R hk h
        (Nat.le_trans (by decide : 4≤5) hw)
        (c1.symm.trans row11.2.1) (c2.symm.trans row11.2.2.1)
        (c3.symm.trans row11.2.2.2)
      rcases row11.1 with hh | hh
      · exact noTail.1 (c0.symm.trans hh)
      · exact noTail.2 (c0.symm.trans hh)
  refine ⟨?_,?_,?_,?_⟩
  · intro hy
    have hy' : y=6 := hycap.trans hy
    have hs : s9=0 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=1 := carry06_one_of_not_zero s9 hs9 hn
      exact impossible (Or.inl (Or.inl ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs
  · intro hy
    have hy' : y=7 := hycap.trans hy
    have hs : s9=1 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=0 := carry06_zero_of_not_one s9 hs9 hn
      exact impossible (Or.inl (Or.inr ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs
  · intro hy
    have hy' : y=10 := hycap.trans hy
    have hs : s9=1 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=0 := carry06_zero_of_not_one s9 hs9 hn
      exact impossible (Or.inr (Or.inl ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs
  · intro hy
    have hy' : y=11 := hycap.trans hy
    have hs : s9=0 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=1 := carry06_one_of_not_zero s9 hs9 hn
      exact impossible (Or.inr (Or.inr ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs


/-! Source-only successor: every declaration above remains byte-identical. -/

/-- The late terminal fiber also bounds every phase-eleven tail [a,6,2,5].
The actual phase-fifteen zero exit excludes the wrapped last-digit alternative. -/
private theorem phase_eleven_six_head_bound_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (_h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hb : A 11 1=6) (hc : A 11 2=2) (hd : A 11 3=5)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (_crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0) : A 11 0≤7 := by
  have late := existingPhaseNineRefinementLateFibers A L H hA hL hlow hhigh h16 h17
    (heven 16 (Or.inr (Or.inr rfl)) 3 (by decide) (by decide))
    (hodd 17 (Or.inr (Or.inr rfl)) 3 (by decide))
    raw16 term16 term18 exit17
  have l110 := hL 11 0
  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by decide)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by decide)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by decide)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by decide)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by decide)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by decide)
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (Or.inl rfl) 0 (by decide)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (Or.inl rfl) 1 (by decide)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (Or.inl rfl) 2 (by decide)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (Or.inl rfl) 3 (by decide)
  have l120 := hL 12 0
  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by decide)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by decide)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by decide)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by decide)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by decide)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by decide)
  have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (Or.inl rfl) 1 (by decide) (by decide)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (Or.inl rfl) 2 (by decide) (by decide)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (Or.inl rfl) 3 (by decide) (by decide)
  have l131 := hL 13 1
  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by decide)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by decide)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by decide)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by decide)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (Or.inr (Or.inl rfl)) 3 (by decide)
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by decide)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by decide)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)
  have l153 := hL 15 3
  have lo153 : L 15 4=(A 15 3+L 15 3)/10 := hlow 15 3 (by decide)
  have lowExit15 : L 15 4=0 := late.2.1

  have row12 :
      A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 ∧
      A 12 1=12+L 11 1 ∧ A 12 2=4 ∧ A 12 3=10 :=
      carry06_bound_row12 (A 11 1) (A 11 2) (A 11 3) (H 11 4) (L 11 1) (L 11 2) (L 11 3) (H 11 1) (H 11 2) (H 11 3) (A 12 0) (A 11 0) (L 11 0) (A 12 1) (A 12 2) (A 12 3) hb hc hd h11 l111 lo111 lo112 hi111 hi112 hi113 od110 od111 od112 od113
  have row13 :
      A 13 1=2+L 11 1+L 12 1+(A 12 0+1)%10 ∧
      A 13 2=7+L 11 1 ∧ A 13 3=5 :=
      carry06_bound_row13 (A 12 0) (A 11 0) (L 11 0) (A 12 1) (L 11 1) (A 12 2) (A 12 3) (H 12 4) (L 12 1) (L 12 2) (L 12 3) (H 12 1) (H 12 2) (H 12 3) (A 13 1) (A 13 2) (A 13 3) row12 l111 h12 l121 l122 lo121 lo122 hi121 hi122 hi123 ev121 ev122 ev123
  have row14 : A 14 2=14+2*L 11 1+L 13 2 ∧ A 14 3=10 :=
      carry06_bound_row14 (A 13 1) (L 11 1) (L 12 1) (A 12 0) (A 13 2) (A 13 3) (L 13 2) (H 13 4) (L 13 3) (H 13 2) (H 13 3) (A 14 2) (A 14 3) row13 l111 l132 h13 lo132 hi132 hi133 od132 od133
  have last15 : A 15 3=6+2*L 11 1+L 13 2 :=
      carry06_bound_last15 (A 14 2) (L 11 1) (L 13 2) (A 14 3) (H 14 4) (L 14 2) (L 14 3) (H 14 3) (A 15 3) row14 l111 l132 h14 l142 lo142 hi143 ev143
  have last15Bounds : 6≤A 15 3 ∧ A 15 3≤9 :=
      carry06_bound_last15_bounds (A 15 3) (L 11 1) (L 13 2) last15 l111 l132
  have noWrap15 : A 15 3+L 15 3<10 :=
      carry06_bound_no_wrap15 (L 15 4) (A 15 3) (L 15 3) lo153 lowExit15
  have middle16 : A 16 2=2*A 15 3+L 15 3 :=
      carry06_bound_middle16 (A 15 3) (L 15 3) (A 16 2) noWrap15 crop15last
  have forced : L 11 1=0 ∧ L 13 2=0 ∧ A 15 3=6 ∧ L 15 3=1 :=
      carry06_bound_forced15 (A 15 3) (L 11 1) (L 13 2) (A 16 2) (L 15 3) last15 middle16 (late.2.2.2)
  apply Classical.byContradiction
  intro hn
  have lower11 : 8≤A 11 0 :=
      carry06_bound_lower11 (A 11 0) hn
  have upper11 : A 11 0≤9 :=
      carry06_bound_upper11 (L 11 1) (L 13 2) (A 15 3) (L 15 3) (A 11 0) (L 11 0) forced lo110
  have first12 : 16≤A 12 0 ∧ A 12 0≤18 :=
      carry06_bound_first12 (A 11 0) (A 12 0) (L 11 0) (A 12 1) (L 11 1) (A 12 2) (A 12 3) (L 13 2) (A 15 3) (L 15 3) lower11 upper11 row12 forced lo110 l110
  have carry12 : L 12 1=1 :=
      carry06_bound_carry12 (A 12 0) (L 12 0) (L 12 1) first12 l120 lo120
  have middle13 : 10≤A 13 1 :=
      carry06_bound_middle13 (A 13 1) (L 11 1) (L 12 1) (A 12 0) (A 13 2) (A 13 3) (L 13 2) (A 15 3) (L 15 3) row13 forced carry12 first12
  exact carry06_bound_finish (A 13 1) (L 11 1) (L 13 2) (A 15 3) (L 15 3) (L 13 1) middle13 forced lo131

/-- A phase-eleven actual tail [a,6,2,5] has a≤7. The coefficients are
four genuine cap cells; no claim concerns a hypothetical shorter cap. -/
theorem returning_phase_eleven_six_head_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2)
    (hd : capCell k R 11 1=5) :
    capCell k R 11 4≤7 := by
  have impossible (ha : 8≤capCell k R 11 4) : False := by
    let Q := fun u => fullRow k R u
    let j := 4+(R 0).length
    let A := fun u i => cell (Q u) (j+i)
    let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
    let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
    have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
      existingPhaseElevenEdge k R hk h u
    have hlen (u : Nat) : (Q u).length=j+4 := by
      have hb := (existingPhaseElevenPorts u).1
      have hr := existingPhaseElevenWidth k R hk h u
      simpa only [Q,fullRow,List.length_append,hb,hr,j] using
        (existingCarry06AnchorLength 4 (R 0).length 4 (by decide))
    have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
        (rightFrameAt u).targetLeft.length=0 := by
      have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 := existingCarry06ZeroCropPhases u hu
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hA (u i : Nat) : A u i≤18 :=
      existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
    have hL (u i : Nat) : L u i≤1 :=
      existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
        (j+i) (low_in_le u)
    have hlow (u i : Nat) (hi : i≤3) :
        L u (i+1)=(A u i+L u i)/10 := by
      have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      simpa only [A,L,Nat.add_assoc] using hh
    have hhigh (u i : Nat) (hi : i≤3) :
        H u i=(A u i+H u (i+1))/10 := by
      have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      simpa only [A,H,Nat.add_assoc] using hh
    have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
      change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
      rw [←hlen u,List.drop_length] <;> rfl
    have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
      change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
      rw [←hlen u,List.take_length]
    have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
      existingPhaseNineRefinementReverseHead (Q u) (j+3) (by rw [hlen] <;> exact existingCarry06LastLength j 3)
    have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17)
        (i : Nat) (hi : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hp : ¬u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
        (by rw [hcrop u hb] <;> exact Nat.zero_le _)
        (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
    have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16)
        (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hp : u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi3)
        (by rw [hcrop u hb] <;> exact Nat.zero_le _)
        (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi3)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
    have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by decide
      have hj : j+3-1=j+2 := existingCarry06CropIndex j 2
      have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
        change H 15 4=0
        rw [hhighEnd] <;> rfl
      have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
        (hedge 15) (existingCarry06AnchorPositive 4 (R 0).length 3 (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 3 (by decide))
        (by rw [hc] <;> exact existingCarry06AnchorPositive 4 (R 0).length 3 (by decide))
        (by rw [hc,hj,hlen] <;> exact existingCarry06TailLt j 3 2 (by decide))
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
    have crop15middle : A 16 1=
        (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by decide
      have hj : j+2-1=j+1 := existingCarry06CropIndex j 1
      have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
        (hedge 15) (existingCarry06AnchorPositive 4 (R 0).length 2 (by decide))
        (by rw [hlen] <;> exact existingCarry06TailLt j 3 2 (by decide))
        (by rw [hc] <;> exact existingCarry06AnchorPositive 4 (R 0).length 2 (by decide))
        (by rw [hc,hj,hlen] <;> exact existingCarry06TailLt j 3 1 (by decide))
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
    have raw16 : A 16 3=10+L 15 4 := by
      have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
        exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
      have fhi : (rightFrameAt 15).highIn=0 := rfl
      have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
      have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
      have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
      have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
      have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
      have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
      have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
          then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
        have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
            exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := existingCarry06BitCases _ he
        rcases hb with hb | hb
        · simpa only [hb,ite_true,Nat.add_zero] using fl0
        · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
      have hwin : frameWindow (rightFrameAt 15) (Q 15)=
          window (Q 15) (rightFrameAt 15).lowIn 0
            [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
        simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
      have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
          10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
        rw [hwin]
        have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
          (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
        exact hh.trans (existingCarry06RawFive (exitCarry (Q 15) (rightFrameAt 15).lowIn))
      have hout := (hedge 15).2.2.1
      change frameWindow (rightFrameAt 15) (Q 15)=
        (rightFrameAt 15).targetLeft++Q 16++[] at hout
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
        rw [hc,hlen]
        exact existingCarry06CropLength j 3
      have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
        (j+3) (by rw [hlen] <;> exact existingCarry06TailLt j 3 3 (by decide))
      rw [hj] at hm
      have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
      have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
        hh.trans hm
      rw [hlowEnd]
      exact ht.symm.trans hraw
    have term16 : 2=L 16 4+(A 16 3+1)%10 := by
      have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
        (by rw [existingPhaseElevenWidth k R hk h 16] <;> exact existingCarry06WidthPositive (R 0).length hw) (hedge 16)
        (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
      change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
        ((Q 16).reverse.headD 0+1)%10 at ht
      simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
    have term18 : 1=L 18 4+A 18 3%10 := by
      have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
        (by rw [existingPhaseElevenWidth k R hk h 18] <;> exact existingCarry06WidthPositive (R 0).length hw) (hedge 18)
        (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
      change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
        ((Q 18).reverse.headD 0+0)%10 at ht
      simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
      exact existingCarry06TerminalEighteen (L 18 4) (A 18 3%10) ht
    have exit17 : L 17 4=0 := by
      rw [hlowEnd]
      exact existingPhaseNineRefinementOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
        (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
      have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
      have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
        rw [hb]
        exact existingCarry06CapIndex 4 (R 0).length 4 i (by decide)
          hw (Nat.le_trans hi (by decide : 3≤4))
      change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
        (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
      rw [hj]
      exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
        ((R 0).length-(4-i))
    have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by decide)
    have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by decide)
    have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by decide)
    have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by decide)
    have bound := phase_eleven_six_head_bound_scalar A L H hA hL hlow hhigh
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) hodd heven
      (by simpa only [hc1] using hb)
      (by simpa only [hc2] using hc) (by simpa only [hc3] using hd)
      raw16 crop15last crop15middle term16 term18 exit17
    exact carry06_head_contradiction (capCell k R 11 4) (A 11 0) hc0.symm ha bound
  apply Classical.byContradiction
  intro hn
  exact impossible (carry06_lower_of_not_upper (capCell k R 11 4) hn)


/-- Necessary phase-nine fifth-last values and one additional entering carry.
The same actual tail [6,10,10,6] excludes12,13,16,17,18; value14 forces carry1.
The remaining values are not claimed to occur or to supply clock observations. -/
theorem returning_phase_nine_fifth_last_value_restriction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≤15 ∧ capCell k R 9 5≠12 ∧ capCell k R 9 5≠13 ∧
    (capCell k R 9 5=14 → fifthLastLowAtNine k R=1) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let y := cell (Q 9) (j-1)
  let p := cell (Q 10) (j-1)
  let s9 := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let s10 := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb,hr,j] using
      (existingCarry06AnchorLength 4 (R 0).length 4 (by decide))
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      rw [hb]
      exact existingCarry06CapIndex 4 (R 0).length 4 i (by decide)
        (Nat.le_trans (by decide : 4≤5) hw) (Nat.le_trans hi (by decide : 3≤4))
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      rw [hb]
      exact existingCarry06CapPredecessor 4 (R 0).length 4 (by decide) hw
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have hs9cap : s9=fifthLastLowAtNine k R := by
    have hj : j-1=3+(R 0).length := carry06_predecessor_anchor (R 0).length
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by decide)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by decide)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by decide)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by decide)
    exact ⟨h0.trans ha,h1.trans hb,h2.trans hc,h3.trans hd⟩
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hybound : y≤18 :=
    existingPhaseElevenCellBound (Q 9) (hedge 9).1 (j-1)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (existingCarry06PredecessorPositive 4 (R 0).length (by decide))
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 4 (R 0).length 0 (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 0 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 0 (by decide))
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi3)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi3)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by decide)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by decide)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by decide)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by decide)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by decide)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by decide)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by decide)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by decide)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by decide)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by decide)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by decide)
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by decide)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by decide)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by decide)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by decide)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by decide)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by decide)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by decide)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by decide) (by decide)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by decide) (by decide)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by decide) (by decide)
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by decide)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by decide)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by decide)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by decide)
  have impossible
      (hbad : (y=12 ∨ y=13 ∨ y=16 ∨ y=17 ∨ y=18) ∨ (y=14 ∧ s9=0)) :
      False := by
    have row10 : A 10 0=14 ∧ A 10 1=1 ∧ A 10 2=1 ∧
        A 10 3=13 ∧ ((4≤p ∧ p≤8) ∨ (12≤p ∧ p≤17)) :=
      carry06_value_bad_row10 (A 9 0) (A 9 1) (A 9 2) (A 9 3) (H 9 4) (L 9 0) (L 9 1) (L 9 2) (L 9 3) (H 9 0) (H 9 1) (H 9 2) (H 9 3) (A 10 0) (A 10 1) (A 10 2) (A 10 3) (y) (p) (s9) start h9 l90 l91 l92 lo90 lo91 lo92 hi90 hi91 hi92 hi93 od90 od91 od92 od93 hs9 inlet9 predecessor9 hbad
    have row11 : 8≤A 11 0 ∧ A 11 1=6 ∧ A 11 2=2 ∧ A 11 3=5 :=
      carry06_value_bad_row11 (A 10 0) (A 10 1) (A 10 2) (A 10 3) (H 10 4) (L 10 0) (L 10 1) (L 10 2) (L 10 3) (H 10 0) (H 10 1) (H 10 2) (H 10 3) (A 11 0) (A 11 1) (A 11 2) (A 11 3) (p) (s10) row10 h10 l100 l101 l102 l103 lo100 lo101 lo102 hi100 hi101 hi102 hi103 edge100 ev101 ev102 ev103 inlet10 hs10
    have headBound := returning_phase_eleven_six_head_bound k R hk h
      (Nat.le_trans (by decide : 4≤5) hw)
      (c1.symm.trans row11.2.1) (c2.symm.trans row11.2.2.1)
      (c3.symm.trans row11.2.2.2)
    exact carry06_head_contradiction (A 11 0) (capCell k R 11 4)
      c0 row11.1 headBound
  have noValues : ¬(y=12 ∨ y=13 ∨ y=16 ∨ y=17 ∨ y=18) :=
    fun hh => impossible (Or.inl hh)
  have projected := carry06_value_projection y hybound noValues
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [←hycap] using projected.1
  · simpa only [←hycap] using projected.2.1
  · simpa only [←hycap] using projected.2.2
  · intro hy
    have hy' : y=14 := hycap.trans hy
    have hs : s9=1 := by
      apply Classical.byContradiction
      intro hn
      have hz : s9=0 := carry06_zero_of_not_one s9 hs9 hn
      exact impossible (Or.inr ⟨hy',hz⟩)
    exact hs9cap.symm.trans hs

/-- A later actual terminal pair restricts the phase-seventeen penult.
The two branches preserve the actual phase-seventeen last cell and carry. -/
private theorem phase_seventeen_penult_twenty_fiber
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h17 : H 17 4=0) (h18 : H 18 4=0) (h19 : H 19 4=0)
    (odd172 : A 18 2=(A 17 2+L 17 2)%10+(A 17 2+H 17 3)%10)
    (odd173 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10)
    (even183 : A 19 3=(A 18 3+L 18 3)%10+(A 18 2+H 18 3)%10)
    (odd193 : A 20 3=(A 19 3+L 19 3)%10+(A 19 3+H 19 4)%10)
    (term20 : 5=L 20 4+(A 20 3+1)%10)
    (exit19 : L 19 4=0)
    (tail17 : (A 17 3=0 ∧ L 17 3=1) ∨ (A 17 3=5 ∧ L 17 3=0)) :
    (A 17 3=0 → A 17 2=10 ∨ A 17 2=12 ∨ A 17 2=15 ∨ A 17 2=17) ∧
    (A 17 3=5 → A 17 2=0 ∨ A 17 2=2 ∨ A 17 2=5 ∨ A 17 2=7) := by
  have lo203 : L 20 4=(A 20 3+L 20 3)/10 := hlow 20 3 (by decide)
  have fiber20 := terminal_fiber 5 1 (A 20 3) (L 20 3)
    (by decide) (hA 20 3) (hL 20 3) (by simpa only [lo203] using term20)
  have last20 : A 20 3=4 ∨ A 20 3=13 := by
    simpa [terminalBase] using fiber20.2
  have lo193 : L 19 4=(A 19 3+L 19 3)/10 := hlow 19 3 (by decide)
  have l193 := hL 19 3
  have small19 : A 19 3+L 19 3<10 :=
      carry06_small19 (L 19 4) (A 19 3) (L 19 3) lo193 exit19
  have last19 : A 19 3=2 ∨ A 19 3=6 :=
      carry06_last19 (A 19 3) (L 19 3) (A 20 3) (H 19 4) small19 l193 odd193 h19 last20
  have lo172 : L 17 3=(A 17 2+L 17 2)/10 := hlow 17 2 (by decide)
  have hi173 : H 17 3=(A 17 3+H 17 4)/10 := hhigh 17 3 (by decide)
  have lo182 : L 18 3=(A 18 2+L 18 2)/10 := hlow 18 2 (by decide)
  have hi183 : H 18 3=(A 18 3+H 18 4)/10 := hhigh 18 3 (by decide)
  have l172 := hL 17 2
  have l182 := hL 18 2
  have l183 := hL 18 3
  have a172 := hA 17 2
  constructor
  · intro hz
    have inlet17 : L 17 3=1 :=
      carry06_zero_inlet17 (A 17 3) (L 17 3) tail17 hz
    have last18 : A 18 3=1 :=
      carry06_zero_last18 (A 17 3) (L 17 3) (A 18 3) (H 17 4) hz inlet17 odd173 h17
    have reduced19 : A 19 3=1+(A 18 2+L 18 2)/10+A 18 2%10 :=
      carry06_zero_reduced19 (A 18 3) (H 18 3) (H 18 4) (L 18 3) (A 18 2) (L 18 2) (A 19 3) last18 hi183 h18 l183 lo182 even183
    have penult18 : A 18 2=1 ∨ A 18 2=5 ∨ A 18 2=10 ∨ A 18 2=14 := by
      rcases last19 with ht | hs
      · have ff := terminal_fiber 1 0 (A 18 2) (L 18 2)
          (by decide) (hA 18 2) l182
          (carry06_zero_penult18_eq1 (A 19 3) (A 18 2) (L 18 2) reduced19 ht)
        have hf : A 18 2=1 ∨ A 18 2=10 := by
          simpa [terminalBase] using ff.2
        exact hf.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
      · have ff := terminal_fiber 5 0 (A 18 2) (L 18 2)
          (by decide) (hA 18 2) l182
          (carry06_zero_penult18_eq5 (A 19 3) (A 18 2) (L 18 2) reduced19 hs)
        have hf : A 18 2=5 ∨ A 18 2=14 := by
          simpa [terminalBase] using ff.2
        exact hf.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
    exact carry06_zero_fiber17 (A 18 2) (A 17 2) (L 17 2) (L 17 3) (H 17 3) (A 17 3) (H 17 4) penult18 a172 l172 lo172 hi173 h17 hz inlet17 odd172
  · intro hf
    have inlet17 : L 17 3=0 :=
      carry06_five_inlet17 (A 17 3) (L 17 3) tail17 hf
    have last18 : A 18 3=10 :=
      carry06_five_last18 (A 17 3) (L 17 3) (A 18 3) (H 17 4) hf inlet17 odd173 h17
    have reduced19 : A 19 3=(A 18 2+L 18 2)/10+(A 18 2+1)%10 :=
      carry06_five_reduced19 (A 18 3) (H 18 3) (H 18 4) (L 18 3) (A 18 2) (L 18 2) (A 19 3) last18 hi183 h18 l183 lo182 even183
    have penult18 : A 18 2=1 ∨ A 18 2=5 ∨ A 18 2=10 ∨ A 18 2=14 := by
      rcases last19 with ht | hs
      · have ff := terminal_fiber 2 1 (A 18 2) (L 18 2)
          (by decide) (hA 18 2) l182
          (carry06_five_penult18_eq2 (A 19 3) (A 18 2) (L 18 2) reduced19 ht)
        have hx : A 18 2=1 ∨ A 18 2=10 := by
          simpa [terminalBase] using ff.2
        exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
      · have ff := terminal_fiber 6 1 (A 18 2) (L 18 2)
          (by decide) (hA 18 2) l182
          (carry06_five_penult18_eq6 (A 19 3) (A 18 2) (L 18 2) reduced19 hs)
        have hx : A 18 2=5 ∨ A 18 2=14 := by
          simpa [terminalBase] using ff.2
        exact hx.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
    exact carry06_five_fiber17 (A 18 2) (A 17 2) (L 17 2) (L 17 3) (H 17 3) (A 17 3) (H 17 4) penult18 a172 l172 lo172 hi173 h17 hf inlet17 odd172

private theorem phase_eleven_twenty_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (h18 : H 18 4=0) (h19 : H 19 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 ∨ u=19 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 ∨ u=18 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hc : A 11 2=2) (hd : A 11 3=5)
    (small : A 11 1=6 → A 11 0≤7)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0)
    (term20 : 5=L 20 4+(A 20 3+1)%10) (exit19 : L 19 4=0) :
    (A 11 1=5 → A 11 0≠12) ∧
    (A 11 1=6 →
      (A 11 0=0 ∧ L 11 0=0) ∨ (A 11 0=2 ∧ L 11 0=0) ∨
      (A 11 0=4 ∧ L 11 0=1) ∨ (A 11 0=6 ∧ L 11 0=1)) := by
  have late := existingPhaseNineRefinementLateFibers A L H hA hL hlow hhigh h16 h17
    (heven 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide) (by decide))
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide))
    raw16 term16 term18 exit17
  have later := phase_seventeen_penult_twenty_fiber A L H hA hL hlow hhigh
    h17 h18 h19
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide))
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide))
    (heven 18 (Or.inr (Or.inr (Or.inr rfl))) 3 (by decide) (by decide))
    (hodd 19 (Or.inr (Or.inr (Or.inr rfl))) 3 (by decide))
    term20 exit19 late.2.2.1
  have l110 := hL 11 0
  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by decide)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by decide)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by decide)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by decide)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by decide)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by decide)
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (Or.inl rfl) 0 (by decide)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (Or.inl rfl) 1 (by decide)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (Or.inl rfl) 2 (by decide)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (Or.inl rfl) 3 (by decide)
  have l120 := hL 12 0
  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by decide)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by decide)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by decide)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by decide)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by decide)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by decide)
  have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (Or.inl rfl) 1 (by decide) (by decide)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (Or.inl rfl) 2 (by decide) (by decide)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (Or.inl rfl) 3 (by decide) (by decide)
  have l131 := hL 13 1
  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by decide)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by decide)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by decide)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by decide)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (Or.inr (Or.inl rfl)) 3 (by decide)
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by decide)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by decide)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)
  have l153 := hL 15 3
  have lo153 : L 15 4=(A 15 3+L 15 3)/10 := hlow 15 3 (by decide)
  have lowExit15 : L 15 4=0 := late.2.1

  have od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 := hodd 13 (Or.inr (Or.inl rfl)) 1 (by decide)
  have l141 := hL 14 1
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by decide)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := hhigh 14 2 (by decide)
  have ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 := heven 14 (Or.inr (Or.inl rfl)) 2 (by decide) (by decide)
  have l152 := hL 15 2
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by decide)
  have hi153 : H 15 3=(A 15 3+H 15 4)/10 := hhigh 15 3 (by decide)
  have l161 := hL 16 1
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by decide)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by decide)
  have hi162 : H 16 2=(A 16 2+H 16 3)/10 := hhigh 16 2 (by decide)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by decide)
  have ev162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10 := heven 16 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide) (by decide)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 := heven 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide) (by decide)
  have a120 := hA 12 0
  have a141 := hA 14 1
  constructor
  · intro hb ha
    have q11 : L 11 1=1 :=
      carry06_twelve_carry11 (A 11 0) (L 11 0) (L 11 1) ha l110 lo110
    have row12 :
        A 12 0=4+L 11 0 ∧ A 12 1=11 ∧ A 12 2=4 ∧ A 12 3=10 :=
      carry06_twelve_row12 (A 11 0) (A 11 1) (A 11 2) (A 11 3) (H 11 4) (L 11 0) (L 11 1) (L 11 2) (L 11 3) (H 11 1) (H 11 2) (H 11 3) (A 12 0) (A 12 1) (A 12 2) (A 12 3) ha hb hc hd h11 l110 q11 lo111 lo112 hi111 hi112 hi113 od110 od111 od112 od113
    have firstCarry12 : L 12 1=0 :=
      carry06_twelve_carry12 (A 12 0) (L 11 0) (A 12 1) (A 12 2) (A 12 3) (L 12 0) (L 12 1) row12 l110 l120 lo120
    have row13 :
        A 13 1=6+L 11 0 ∧ A 13 2=6 ∧ A 13 3=5 :=
      carry06_twelve_row13 (A 12 0) (L 11 0) (A 12 1) (A 12 2) (A 12 3) (L 12 1) (H 12 4) (L 12 2) (L 12 3) (H 12 1) (H 12 2) (H 12 3) (A 13 1) (A 13 2) (A 13 3) row12 l110 firstCarry12 h12 l121 l122 lo121 lo122 hi121 hi122 hi123 ev121 ev122 ev123
    have row14 : A 14 2=12+L 13 2 ∧ A 14 3=10 :=
      carry06_twelve_row14 (A 13 1) (L 11 0) (A 13 2) (A 13 3) (L 13 2) (H 13 4) (L 13 3) (H 13 2) (H 13 3) (A 14 2) (A 14 3) row13 l132 h13 lo132 hi132 hi133 od132 od133
    have last15 : A 15 3=4+L 13 2 :=
      carry06_twelve_last15 (A 14 2) (L 13 2) (A 14 3) (H 14 4) (L 14 2) (L 14 3) (H 14 3) (A 15 3) row14 l132 h14 l142 lo142 hi143 ev143
    have noWrap15 : A 15 3+L 15 3<10 :=
      carry06_twelve_no_wrap15 (A 15 3) (L 13 2) (L 15 3) last15 l132 l153
    have middle16 : A 16 2=2*A 15 3+L 15 3 :=
      carry06_bound_middle16 (A 15 3) (L 15 3) (A 16 2) noWrap15 crop15last
    have forced : L 13 2=0 ∧ A 15 3=4 ∧ L 15 3=1 ∧ A 16 2=9 :=
      carry06_twelve_forced15 (A 15 3) (L 13 2) (A 16 2) (L 15 3) last15 middle16 (late.2.2.2) l132 l153
    have second14 : A 14 1=2*A 13 1+L 13 1 :=
      carry06_twelve_second14 (A 13 1) (L 11 0) (A 13 2) (A 13 3) (L 13 1) (H 13 4) (H 13 2) (H 13 3) (A 14 1) row13 l110 l131 h13 hi132 hi133 od131
    have second14Bounds : 12≤A 14 1 ∧ A 14 1≤15 :=
      carry06_twelve_bounds14 (A 13 1) (L 11 0) (A 13 2) (A 13 3) (L 13 1) (A 14 1) row13 l110 l131 second14
    have secondCarry14 : L 14 2=1 :=
      carry06_twelve_carry14 (A 14 1) (L 14 1) (L 14 2) second14Bounds l141 lo141
    have second15 : A 15 2=3+(A 14 1+1)%10 :=
      carry06_twelve_second15 (A 14 2) (L 13 2) (A 14 3) (A 15 3) (L 15 3) (A 16 2) (L 14 2) (H 14 4) (H 14 2) (H 14 3) (A 15 2) (A 14 1) row14 forced secondCarry14 h14 hi142 hi143 ev142
    have second15Upper : A 15 2≤9 :=
      carry06_twelve_upper15 (A 15 2) (A 14 1) second15 second14Bounds
    have forced15 : A 15 2=9 ∧ L 15 2=1 :=
      carry06_twelve_forced_middle15 (A 15 2) (L 15 2) (L 15 3) (L 13 2) (A 15 3) (A 16 2) second15Upper l152 lo152 forced
    have first16 : A 16 1=9 :=
      carry06_twelve_first16 (A 15 2) (L 15 2) (A 16 1) (H 15 3) (A 15 3) (H 15 4) (L 13 2) (L 15 3) (A 16 2) forced15 crop15middle hi153 h15 forced
    have last17 : A 17 3=0 :=
      carry06_twelve_last17 (L 13 2) (A 15 3) (L 15 3) (A 16 2) (A 16 3) (A 17 3) (L 17 3) (H 16 4) (L 16 2) (L 16 3) (H 16 3) forced (late.1) (late.2.2.1) h16 l162 lo162 hi163 ev163
    have penult17 := later.1 last17
    have carry16 : L 16 2=0 ∨ L 16 2=1 :=
      carry06_twelve_carry16 (L 16 2) l162
    exact carry06_twelve_finish (L 16 2) (A 17 2) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (A 16 1) (A 16 3) (H 16 4) (H 16 2) (H 16 3) carry16 penult17 forced first16 (late.1) h16 hi162 hi163 ev162
  · intro hb
    have small11 := small hb
    have row12 :
        A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 ∧
        A 12 1=12+L 11 1 ∧ A 12 2=4 ∧ A 12 3=10 :=
      carry06_twenty_row12 (A 11 1) (A 11 2) (A 11 3) (H 11 4) (L 11 1) (L 11 2) (L 11 3) (H 11 1) (H 11 2) (H 11 3) (A 12 0) (A 11 0) (L 11 0) (A 12 1) (A 12 2) (A 12 3) hb hc hd h11 l111 lo111 lo112 hi111 hi112 hi113 od110 od111 od112 od113
    have row13 :
        A 13 1=2+L 11 1+L 12 1+(A 12 0+1)%10 ∧
        A 13 2=7+L 11 1 ∧ A 13 3=5 :=
      carry06_twenty_row13 (A 12 0) (A 11 0) (L 11 0) (A 12 1) (L 11 1) (A 12 2) (A 12 3) (H 12 4) (L 12 1) (L 12 2) (L 12 3) (H 12 1) (H 12 2) (H 12 3) (A 13 1) (A 13 2) (A 13 3) row12 l111 h12 l121 l122 lo121 lo122 hi121 hi122 hi123 ev121 ev122 ev123
    have row14 : A 14 2=14+2*L 11 1+L 13 2 ∧ A 14 3=10 :=
      carry06_twenty_row14 (A 13 1) (L 11 1) (L 12 1) (A 12 0) (A 13 2) (A 13 3) (L 13 2) (H 13 4) (L 13 3) (H 13 2) (H 13 3) (A 14 2) (A 14 3) row13 l111 l132 h13 lo132 hi132 hi133 od132 od133
    have last15 : A 15 3=6+2*L 11 1+L 13 2 :=
      carry06_bound_last15 (A 14 2) (L 11 1) (L 13 2) (A 14 3) (H 14 4) (L 14 2) (L 14 3) (H 14 3) (A 15 3) row14 l111 l132 h14 l142 lo142 hi143 ev143
    have last15Bounds : 6≤A 15 3 ∧ A 15 3≤9 :=
      carry06_bound_last15_bounds (A 15 3) (L 11 1) (L 13 2) last15 l111 l132
    have noWrap15 : A 15 3+L 15 3<10 :=
      carry06_bound_no_wrap15 (L 15 4) (A 15 3) (L 15 3) lo153 lowExit15
    have middle16 : A 16 2=2*A 15 3+L 15 3 :=
      carry06_bound_middle16 (A 15 3) (L 15 3) (A 16 2) noWrap15 crop15last
    have forced : L 11 1=0 ∧ L 13 2=0 ∧ A 15 3=6 ∧
        L 15 3=1 ∧ A 16 2=13 :=
      carry06_twenty_forced15 (A 15 3) (L 11 1) (L 13 2) (A 16 2) (L 15 3) last15 middle16 (late.2.2.2)
    have second14 : A 14 1=2*A 13 1+L 13 1 :=
      carry06_twenty_second14 (L 11 1) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (A 13 1) (L 13 1) (L 12 1) (A 12 0) (A 13 2) (A 13 3) (H 13 4) (H 13 2) (H 13 3) (A 14 1) forced lo131 row13 h13 hi132 hi133 od131
    have second15 : A 15 2=4+L 14 2+(A 14 1+1)%10 :=
      carry06_twenty_second15 (A 14 2) (L 11 1) (L 13 2) (A 14 3) (A 15 3) (L 15 3) (A 16 2) (L 14 2) (H 14 4) (H 14 2) (H 14 3) (A 15 2) (A 14 1) row14 forced l142 h14 hi142 hi143 ev142
    have second15Bounds : 9≤A 15 2 ∧ A 15 2≤14 :=
      carry06_twenty_bounds_middle15 (A 15 2) (L 14 2) (A 14 1) (L 11 1) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (L 15 2) second15 l142 forced lo152 l152
    have first16Upper : A 16 1≤9 :=
      carry06_twenty_upper16 (A 15 2) (L 15 2) (L 11 1) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (H 15 3) (H 15 4) (A 16 1) second15Bounds l152 forced lo152 hi153 h15 crop15middle
    have last17 : A 17 3=5 :=
      carry06_twenty_last17 (L 11 1) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (A 16 3) (H 16 4) (L 16 2) (L 16 3) (H 16 3) (A 17 3) forced (late.1) h16 l162 lo162 hi163 ev163
    have penult17 := later.2 last17
    have penult17Eq : A 17 2=3+L 16 2+(A 16 1+1)%10 :=
      carry06_twenty_penult17 (L 11 1) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (A 16 3) (H 16 4) (L 16 2) (H 16 2) (H 16 3) (A 17 2) (A 16 1) forced (late.1) h16 l162 hi162 hi163 ev162
    have first16 : A 16 1=1 ∨ A 16 1=3 :=
      carry06_twenty_first16 (A 16 1) (A 17 2) (L 16 2) (L 16 1) first16Upper penult17 penult17Eq l161 lo161
    have forced15 : (A 15 2=10 ∨ A 15 2=11) ∧ L 15 2=1 :=
      carry06_twenty_forced_middle15 (A 16 1) (A 15 2) (L 15 2) (L 11 1) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (H 15 3) (H 15 4) first16 second15Bounds l152 forced lo152 hi153 h15 crop15middle
    have second14Values : A 14 1=5 ∨ A 14 1=6 ∨ A 14 1=14 ∨ A 14 1=15 := by
      rcases forced15.1 with ht | he
      · have ff := terminal_fiber 6 1 (A 14 1) (L 14 1)
          (by decide) a141 l141
          (carry06_twenty_middle14_eq6 (A 15 2) (L 14 2) (A 14 1) (L 14 1) second15 lo141 ht)
        have hf : A 14 1=5 ∨ A 14 1=14 := by
          simpa [terminalBase] using ff.2
        exact hf.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
      · have ff := terminal_fiber 7 1 (A 14 1) (L 14 1)
          (by decide) a141 l141
          (carry06_twenty_middle14_eq7 (A 15 2) (L 14 2) (A 14 1) (L 14 1) second15 lo141 he)
        have hf : A 14 1=6 ∨ A 14 1=15 := by
          simpa [terminalBase] using ff.2
        exact hf.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
    have second13 : A 13 1=2 ∨ A 13 1=3 ∨ A 13 1=7 :=
      carry06_twenty_second13 (A 14 1) (A 13 1) (L 13 1) second14Values second14 l131
    have first12 : A 12 0=2*A 11 0+L 11 0 :=
      carry06_twenty_first12 (A 11 0) (A 12 0) (L 11 0) (A 12 1) (L 11 1) (A 12 2) (A 12 3) small11 row12 l110
    have first12Values : A 12 0=0 ∨ A 12 0=4 ∨ A 12 0=9 ∨ A 12 0=13 := by
      rcases second13 with ht | hthree | hs
      · have ff := terminal_fiber 0 1 (A 12 0) (L 12 0)
          (by decide) a120 l120
          (carry06_twenty_first12_eq0 (A 13 1) (L 11 1) (L 12 1) (A 12 0) (A 13 2) (A 13 3) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (L 12 0) row13 forced lo120 ht)
        have hf : A 12 0=0 ∨ A 12 0=9 := by
          simpa [terminalBase] using ff.2
        exact hf.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
      · have ff := terminal_fiber 1 1 (A 12 0) (L 12 0)
          (by decide) a120 l120
          (carry06_twenty_first12_eq1 (A 13 1) (L 11 1) (L 12 1) (A 12 0) (A 13 2) (A 13 3) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (L 12 0) row13 forced lo120 hthree)
        have hf : A 12 0=0 ∨ A 12 0=9 := by
          simpa [terminalBase] using ff.2
        exact hf.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
      · have ff := terminal_fiber 5 1 (A 12 0) (L 12 0)
          (by decide) a120 l120
          (carry06_twenty_first12_eq5 (A 13 1) (L 11 1) (L 12 1) (A 12 0) (A 13 2) (A 13 3) (L 13 2) (A 15 3) (L 15 3) (A 16 2) (L 12 0) row13 forced lo120 hs)
        have hf : A 12 0=4 ∨ A 12 0=13 := by
          simpa [terminalBase] using ff.2
        exact hf.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
    exact carry06_twenty_finish (A 12 0) (A 11 0) (L 11 0) first12 first12Values l110

/-- The genuine forward carry entering the phase-eleven fourth-last cap cell. -/
def fourthLastLowAtEleven (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (4+(R 0).length)

/-- The actual history through phase20 gives two further phase-eleven restrictions.
The entering carry in the second clause is the same physical prefix carry. -/
theorem returning_phase_eleven_late_twenty_restrictions
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) :
    (capCell k R 11 3=5 → capCell k R 11 4≠12) ∧
    (capCell k R 11 3=6 →
      (capCell k R 11 4=0 ∧ fourthLastLowAtEleven k R=0) ∨
      (capCell k R 11 4=2 ∧ fourthLastLowAtEleven k R=0) ∨
      (capCell k R 11 4=4 ∧ fourthLastLowAtEleven k R=1) ∨
      (capCell k R 11 4=6 ∧ fourthLastLowAtEleven k R=1)) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb,hr,j] using
      (existingCarry06AnchorLength 4 (R 0).length 4 (by decide))
  have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20)) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 := carry06_zero_crop_through_twenty u hu
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+3) (by rw [hlen] <;> exact existingCarry06LastLength j 3)
  have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17 ∨ u=19)
      (i : Nat) (hi : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20) := by
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    have hp : ¬u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      (by rw [hcrop u hb] <;> exact Nat.zero_le _)
      (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16 ∨ u=18)
      (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20) := by
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    have hp : u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi3)
      (by rw [hcrop u hb] <;> exact Nat.zero_le _)
      (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi3)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hp : ¬15%2=0 := by decide
    have hj : j+3-1=j+2 := existingCarry06CropIndex j 2
    have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
      change H 15 4=0
      rw [hhighEnd] <;> rfl
    have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
      (hedge 15) (existingCarry06AnchorPositive 4 (R 0).length 3 (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 3 (by decide))
      (by rw [hc] <;> exact existingCarry06AnchorPositive 4 (R 0).length 3 (by decide))
      (by rw [hc,hj,hlen] <;> exact existingCarry06TailLt j 3 2 (by decide))
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
  have crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hp : ¬15%2=0 := by decide
    have hj : j+2-1=j+1 := existingCarry06CropIndex j 1
    have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
      (hedge 15) (existingCarry06AnchorPositive 4 (R 0).length 2 (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 2 (by decide))
      (by rw [hc] <;> exact existingCarry06AnchorPositive 4 (R 0).length 2 (by decide))
      (by rw [hc,hj,hlen] <;> exact existingCarry06TailLt j 3 1 (by decide))
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
  have raw16 : A 16 3=10+L 15 4 := by
    have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
      exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
    have fhi : (rightFrameAt 15).highIn=0 := rfl
    have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
    have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
    have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
    have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
    have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
    have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
    have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
        then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
        [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
      have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
          exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := existingCarry06BitCases _ he
      rcases hb with hb | hb
      · simpa only [hb,ite_true,Nat.add_zero] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hwin : frameWindow (rightFrameAt 15) (Q 15)=
        window (Q 15) (rightFrameAt 15).lowIn 0
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
    have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
        10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
      rw [hwin]
      have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      exact hh.trans (existingCarry06RawFive (exitCarry (Q 15) (rightFrameAt 15).lowIn))
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
      rw [hc,hlen]
      exact existingCarry06CropLength j 3
    have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+3) (by rw [hlen] <;> exact existingCarry06TailLt j 3 3 (by decide))
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have term16 : 2=L 16 4+(A 16 3+1)%10 := by
    have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
      (by rw [existingPhaseElevenWidth k R hk h 16] <;> exact existingCarry06WidthPositive (R 0).length hw) (hedge 16)
      (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
      ((Q 16).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
  have term18 : 1=L 18 4+A 18 3%10 := by
    have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
      (by rw [existingPhaseElevenWidth k R hk h 18] <;> exact existingCarry06WidthPositive (R 0).length hw) (hedge 18)
      (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
      ((Q 18).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
    exact existingCarry06TerminalEighteen (L 18 4) (A 18 3%10) ht
  have exit17 : L 17 4=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
      (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have term20 : 5=L 20 4+(A 20 3+1)%10 := by
    have ht := even_edge_last_output 20 (periodicRow (304*k) R 20) (Q 21)
      (by rw [existingPhaseElevenWidth k R hk h 20] <;> exact existingCarry06WidthPositive (R 0).length hw) (hedge 20)
      (by rfl) (by rfl) (by change (Q 20).length=(Q 21).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 20) (rightFrameAt 20).lowIn+
      ((Q 20).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 20,hlast 20] using ht
  have exit19 : L 19 4=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 19) (Q 19) (Q 20) 5
      (low_in_le 19) (hedge 19) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
    have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
    have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
      rw [hb]
      exact existingCarry06CapIndex 4 (R 0).length 4 i (by decide)
        hw (Nat.le_trans hi (by decide : 3≤4))
    change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
      (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
      ((R 0).length-(4-i))
  have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by decide)
  have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by decide)
  have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by decide)
  have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by decide)
  have hlc0 : L 11 0=fourthLastLowAtEleven k R := rfl
  have small (hb6 : A 11 1=6) : A 11 0≤7 := by
    have hh := returning_phase_eleven_six_head_bound k R hk h hw
      (by simpa only [hc1] using hb6) hc hd
    simpa only [hc0] using hh
  have result := phase_eleven_twenty_scalar A L H hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) hodd heven
    (by simpa only [hc2] using hc) (by simpa only [hc3] using hd) small
    raw16 crop15last crop15middle term16 term18 exit17 term20 exit19
  simpa only [hc0,hc1,hlc0] using result

/-- A necessary finite relation for the genuine phase-nine fifth-last coefficient
and its entering carry. The seventeen residual pairs are not realization claims. -/
theorem returning_phase_nine_fifth_last_late_twenty_relation
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    (fifthLastLowAtNine k R=0 ∧
      ((capCell k R 9 5≤9 ∧ capCell k R 9 5≠2 ∧
        capCell k R 9 5≠4 ∧ capCell k R 9 5≠7) ∨ capCell k R 9 5=15)) ∨
    (fifthLastLowAtNine k R=1 ∧
      ((capCell k R 9 5≤10 ∧ capCell k R 9 5≠2 ∧
        capCell k R 9 5≠6 ∧ capCell k R 9 5≠8) ∨ capCell k R 9 5=14)) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let y := cell (Q 9) (j-1)
  let p := cell (Q 10) (j-1)
  let s9 := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let s10 := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb,hr,j] using
      (existingCarry06AnchorLength 4 (R 0).length 4 (by decide))
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      rw [hb]
      exact existingCarry06CapIndex 4 (R 0).length 4 i (by decide)
        (Nat.le_trans (by decide : 4≤5) hw) (Nat.le_trans hi (by decide : 3≤4))
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      rw [hb]
      exact existingCarry06CapPredecessor 4 (R 0).length 4 (by decide) hw
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have hs9cap : s9=fifthLastLowAtNine k R := by
    have hj : j-1=3+(R 0).length := carry06_predecessor_anchor (R 0).length
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by decide)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by decide)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by decide)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by decide)
    exact ⟨h0.trans ha,h1.trans hb,h2.trans hc,h3.trans hd⟩
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hybound : y≤18 :=
    existingPhaseElevenCellBound (Q 9) (hedge 9).1 (j-1)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hj : j-1+1=j := existingCarry06PredecessorSucc 4 (R 0).length (by decide)
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (existingCarry06PredecessorPositive 4 (R 0).length (by decide))
      (by rw [hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06PredecessorLt j 4 (by decide))
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 4 (R 0).length 0 (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 0 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 0 (by decide))
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 3 i hi3)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 3 i hi3)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by decide)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by decide)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by decide)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by decide)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by decide)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by decide)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by decide)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by decide)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by decide)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by decide)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by decide)
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by decide)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by decide)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by decide)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by decide)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by decide)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by decide)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by decide)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by decide) (by decide)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by decide) (by decide)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by decide) (by decide)
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by decide)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by decide)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by decide)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by decide)
  have reverse9 : H 9 0=0 ∧ H 9 1=1 :=
      carry06_late_reverse9 (A 9 0) (A 9 1) (A 9 2) (A 9 3) (H 9 4) (H 9 0) (H 9 1) (H 9 2) (H 9 3) start h9 hi90 hi91 hi92 hi93
  have row10 : A 10 0=13+L 9 0 ∧ A 10 1=1 ∧ A 10 2=1 ∧ A 10 3=13 :=
      carry06_late_row10 (A 9 0) (A 9 1) (A 9 2) (A 9 3) (H 9 4) (L 9 0) (L 9 1) (L 9 2) (L 9 3) (H 9 0) (H 9 1) (H 9 2) (H 9 3) (A 10 0) (A 10 1) (A 10 2) (A 10 3) start h9 l90 l91 l92 lo90 lo91 lo92 hi90 hi91 hi92 hi93 od90 od91 od92 od93
  have row11 : A 11 0=3+L 9 0+L 10 0+(p+1)%10 ∧
      A 11 1=5+L 9 0 ∧ A 11 2=2 ∧ A 11 3=5 :=
      carry06_late_row11 (A 10 0) (L 9 0) (A 10 1) (A 10 2) (A 10 3) (H 10 4) (L 10 0) (L 10 1) (L 10 2) (L 10 3) (H 10 0) (H 10 1) (H 10 2) (H 10 3) (A 11 0) (A 11 1) (A 11 2) (A 11 3) (p) row10 h10 l100 l101 l102 l103 lo100 lo101 lo102 hi100 hi101 hi102 hi103 edge100 ev101 ev102 ev103 l90
  have impossible
      (hbad : y=11 ∨ (y=4 ∧ s9=0) ∨ (y=8 ∧ s9=1) ∨ (y=15 ∧ s9=1)) :
      False := by
    have selected :
        (A 11 1=5 ∧ A 11 0=12) ∨
        (A 11 1=6 ∧ (A 11 0=7 ∨ A 11 0=8)) :=
      carry06_late_selected (A 11 0) (L 9 0) (L 10 0) (A 11 1) (A 11 2) (A 11 3) (H 9 0) (H 9 1) (y) (p) (s9) (s10) row11 reverse9 inlet9 inlet10 predecessor9 hs9 hs10 hbad
    have restricted := returning_phase_eleven_late_twenty_restrictions k R hk h
      (Nat.le_trans (by decide : 4≤5) hw)
      (c2.symm.trans row11.2.2.1) (c3.symm.trans row11.2.2.2)
    rcases selected with hf | hs
    · exact (restricted.1 (c1.symm.trans hf.1)) (c0.symm.trans hf.2)
    · have pairs := restricted.2 (c1.symm.trans hs.1)
      exact carry06_seven_eight_not_late_head (capCell k R 11 4)
        (fourthLastLowAtEleven k R) pairs
        (by simpa only [c0] using hs.2)
  have noEleven : y≠11 := fun hy => impossible (Or.inl hy)
  have fourCarry : y=4 → s9=1 := by
    intro hy
    apply Classical.byContradiction
    intro hn
    exact impossible (Or.inr (Or.inl ⟨hy,carry06_zero_of_not_one s9 hs9 hn⟩))
  have eightCarry : y=8 → s9=0 := by
    intro hy
    apply Classical.byContradiction
    intro hn
    exact impossible (Or.inr (Or.inr (Or.inl ⟨hy,carry06_one_of_not_zero s9 hs9 hn⟩)))
  have fifteenCarry : y=15 → s9=0 := by
    intro hy
    apply Classical.byContradiction
    intro hn
    exact impossible (Or.inr (Or.inr (Or.inr ⟨hy,carry06_one_of_not_zero s9 hs9 hn⟩)))
  have oldCarry := returning_phase_nine_fifth_last_carry_restriction k R hk h hw ha hb hc hd
  have oldValues := returning_phase_nine_fifth_last_value_restriction k R hk h hw ha hb hc hd
  have oldNotTwo := returning_phase_nine_fifth_last_not_two k R hk h hw ha hb hc hd
  have carryFacts :
      (y=6 → s9=0) ∧ (y=7 → s9=1) ∧ (y=10 → s9=1) ∧ (y=11 → s9=0) := by
    simpa only [←hycap,←hs9cap] using oldCarry
  have valueFacts : y≤15 ∧ y≠12 ∧ y≠13 ∧ (y=14 → s9=1) := by
    simpa only [←hycap,←hs9cap] using oldValues
  have notTwo : y≠2 := by simpa only [←hycap] using oldNotTwo
  rw [←hycap,←hs9cap]
  exact carry06_final_profile y s9 hs9 carryFacts valueFacts notTwo noEleven
    fourCarry eightCarry fifteenCarry

#print axioms returning_phase_eleven_late_twenty_restrictions
#print axioms returning_phase_nine_fifth_last_late_twenty_relation

#print axioms returning_phase_eleven_six_head_bound
#print axioms returning_phase_nine_fifth_last_value_restriction

#print axioms returning_phase_eleven_six_tail_obstruction
#print axioms returning_phase_nine_fifth_last_carry_restriction

end NeutralNineCap.EightBulkPhaseNineCarryRefinement
