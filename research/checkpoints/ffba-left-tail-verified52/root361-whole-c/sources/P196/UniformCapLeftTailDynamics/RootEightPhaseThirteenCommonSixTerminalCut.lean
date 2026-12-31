import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep

/-! Whole-word terminal restrictions after the shared six-cell Q13 prefix.
These are arbitrary-suffix implications. No inverse or retained-row list
is used as a completeness premise. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling TerminalSixteenDeficitStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenCommonSixTerminalCut

def q13CommonSix : List Nat := [2,7,10,10,13,5]
def q13B581Row107 : List Nat := [2,7,10,10,13,5,17,8,2,4]
abbrev Q13CommonSixForbiddenEight (P : List Nat) : Prop :=
  P=[2,7,10,10,13,5,12,13] ∨
  P=[2,7,10,10,13,5,12,18] ∨
  P=[2,7,10,10,13,5,17,3]

theorem terminal16_q13_common_six_cut
    (V : List Nat)
    (hState : Terminal16State (q13CommonSix++V) 2) :
    Terminal16State V 10 := by
  have h0 : Terminal16State (2::7::10::10::13::5::V) 2 := by
    simpa only [q13CommonSix,List.cons_append,List.nil_append] using hState
  have h1 : Terminal16State (7::10::10::13::5::V) 0 :=
    terminal16_normal_step _ 2 2 h0 (by decide) (by decide)
  have h2 : Terminal16State (10::10::13::5::V) 7 :=
    terminal16_normal_step _ 0 7 h1 (by decide) (by decide)
  have h3 : Terminal16State (10::13::5::V) 3 :=
    terminal16_normal_step _ 7 10 h2 (by decide) (by decide)
  have h4 : Terminal16State (13::5::V) 7 :=
    terminal16_normal_step _ 3 10 h3 (by decide) (by decide)
  have h5 : Terminal16State (5::V) 6 :=
    terminal16_normal_step _ 7 13 h4 (by decide) (by decide)
  exact terminal16_deficit_step V 6 (by decide) h5

theorem terminal16_q13_common_six_pair_bounds
    (a y : Nat) (V : List Nat)
    (ha0 : 10<=a) (ha9 : a<=19)
    (hState : Terminal16State (q13CommonSix++a::y::V) 2) :
    Terminal16State (y::V) (a-10) ∧ a-10<=y+1 ∧ y<=a := by
  have hTail : Terminal16State (a::y::V) 10 :=
    terminal16_q13_common_six_cut (a::y::V) hState
  have hNext : Terminal16State (y::V) (a-10) :=
    terminal16_normal_step (y::V) 10 a hTail ha0 ha9
  have hBounds : a-10<=y+1 ∧ y<=a-10+10 := by
    simpa only [List.cons_append,List.headD_cons] using
      terminal16_head_bounds (y::V) (a-10) hNext
  refine ⟨hNext,hBounds.1,?_⟩
  omega

theorem terminal16_q13_forbidden_eight
    (P V : List Nat) (hBad : Q13CommonSixForbiddenEight P)
    (hState : Terminal16State (P++V) 2) : False := by
  rcases hBad with rfl | rfl | rfl
  · have h0 : Terminal16State (q13CommonSix++12::13::V) 2 := by
      simpa only [q13CommonSix,List.cons_append,List.nil_append] using hState
    have hBounds := terminal16_q13_common_six_pair_bounds 12 13 V
      (by decide) (by decide) h0
    have hBad : (13 : Nat)<=12 := hBounds.2.2
    omega
  · have h0 : Terminal16State (q13CommonSix++12::18::V) 2 := by
      simpa only [q13CommonSix,List.cons_append,List.nil_append] using hState
    have hBounds := terminal16_q13_common_six_pair_bounds 12 18 V
      (by decide) (by decide) h0
    have hBad : (18 : Nat)<=12 := hBounds.2.2
    omega
  · have h0 : Terminal16State (q13CommonSix++17::3::V) 2 := by
      simpa only [q13CommonSix,List.cons_append,List.nil_append] using hState
    have hBounds := terminal16_q13_common_six_pair_bounds 17 3 V
      (by decide) (by decide) h0
    have hBad : (17 : Nat)-10<=3+1 := hBounds.2.1
    omega

theorem terminal16_q13_row107_cut
    (V : List Nat)
    (hState : Terminal16State (q13B581Row107++V) 2) :
    Terminal16State V 3 := by
  have hCommon : Terminal16State (q13CommonSix++17::8::2::4::V) 2 := by
    simpa only [q13CommonSix,q13B581Row107,List.cons_append,List.nil_append] using hState
  have h0 : Terminal16State (17::8::2::4::V) 10 :=
    terminal16_q13_common_six_cut (17::8::2::4::V) hCommon
  have h1 : Terminal16State (8::2::4::V) 7 :=
    terminal16_normal_step _ 10 17 h0 (by decide) (by decide)
  have h2 : Terminal16State (2::4::V) 1 :=
    terminal16_normal_step _ 7 8 h1 (by decide) (by decide)
  have h3 : Terminal16State (4::V) 1 :=
    terminal16_normal_step _ 1 2 h2 (by decide) (by decide)
  exact terminal16_normal_step V 1 4 h3 (by decide) (by decide)

#print axioms terminal16_q13_common_six_cut
#print axioms terminal16_q13_common_six_pair_bounds
#print axioms terminal16_q13_forbidden_eight
#print axioms terminal16_q13_row107_cut
end PhaseThirteenCommonSixTerminalCut
end UniformCapLeftTailDynamics
