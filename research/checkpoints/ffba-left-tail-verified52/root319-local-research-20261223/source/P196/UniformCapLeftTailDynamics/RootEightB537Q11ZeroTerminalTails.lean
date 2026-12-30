import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroResidualTransport

/-! Exact terminal states for the two remaining original B537 Q11 rows
and the same three transported suffixes. All displayed terminal pads
are retained; no signed-minus-one balance is coerced to a natural state.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537Q11ZeroResidualSources B537Q11ZeroResidualTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q11ZeroTerminalTails

def b537Q11ZeroFirstPrefix : List Nat := [9,11,10,4,3,10,17,12,11,14]
def b537Q11ZeroSecondPrefix : List Nat := [9,11,10,8,13,10,3,7,12,9]

theorem b537_q11_zero_first_terminal_tail
    (R : List Nat)
    (hState : Terminal16State ((b537Q11ZeroFirstPrefix++R)++[10,13]) 6) :
    Terminal16State (R++[10,13]) 7 := by
  have h0 : Terminal16State (9::11::10::4::3::10::17::12::11::14::(R++[10,13])) 6 := by
    simpa only [b537Q11ZeroFirstPrefix,List.append_assoc,List.cons_append,List.nil_append]
      using hState
  have h1 := terminal16_normal_step _ 6 9 h0 (by decide) (by decide)
  have h2 := terminal16_normal_step _ 3 11 h1 (by decide) (by decide)
  have h3 := terminal16_normal_step _ 8 10 h2 (by decide) (by decide)
  have h4 := terminal16_normal_step _ 2 4 h3 (by decide) (by decide)
  have h5 := terminal16_normal_step _ 2 3 h4 (by decide) (by decide)
  have h6 := terminal16_normal_step _ 1 10 h5 (by decide) (by decide)
  have h7 := terminal16_normal_step _ 9 17 h6 (by decide) (by decide)
  have h8 := terminal16_normal_step _ 8 12 h7 (by decide) (by decide)
  have h9 := terminal16_normal_step _ 4 11 h8 (by decide) (by decide)
  exact terminal16_normal_step _ 7 14 h9 (by decide) (by decide)

theorem b537_q11_zero_second_terminal_tail
    (R : List Nat)
    (hState : Terminal16State ((b537Q11ZeroSecondPrefix++R)++[10,13]) 6) :
    Terminal16State (R++[10,13]) 4 := by
  have h0 : Terminal16State (9::11::10::8::13::10::3::7::12::9::(R++[10,13])) 6 := by
    simpa only [b537Q11ZeroSecondPrefix,List.append_assoc,List.cons_append,List.nil_append]
      using hState
  have h1 := terminal16_normal_step _ 6 9 h0 (by decide) (by decide)
  have h2 := terminal16_normal_step _ 3 11 h1 (by decide) (by decide)
  have h3 := terminal16_normal_step _ 8 10 h2 (by decide) (by decide)
  have h4 := terminal16_normal_step _ 2 8 h3 (by decide) (by decide)
  have h5 := terminal16_normal_step _ 6 13 h4 (by decide) (by decide)
  have h6 := terminal16_normal_step _ 7 10 h5 (by decide) (by decide)
  have h7 := terminal16_normal_step _ 3 3 h6 (by decide) (by decide)
  have h8 := terminal16_normal_step _ 0 7 h7 (by decide) (by decide)
  have h9 := terminal16_normal_step _ 7 12 h8 (by decide) (by decide)
  exact terminal16_normal_step _ 5 9 h9 (by decide) (by decide)

abbrev B537ZeroTransportedTerminalStates (C T E : List Nat) : Prop :=
  Terminal16State (C.tail++[4,10]) (C.headD 0+1) ∧
    Terminal16State T.tail (T.headD 0+1) ∧
    Terminal16State (E.tail++[13]) (E.headD 0-5)

theorem b537_zero_tail_maps_terminal_states
    (R C T E : List Nat) (hMaps : B537ZeroResidualTailMaps R C T E) :
    B537ZeroResidualTailMaps R C T E ∧ B537ZeroTransportedTerminalStates C T E := by
  have h12 := hMaps.1
  have h14 := hMaps.2.1
  have h16 := hMaps.2.2
  obtain ⟨i12,p12,hi12,hb12,hm12⟩ := h12.scan
  obtain ⟨i14,p14,hi14,hb14,hm14⟩ := h14.scan
  obtain ⟨i16,p16,hi16,hb16,hm16⟩ := h16.scan
  have hCState := padded_terminal16_state
    (N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 1)
    (C.tail++[4]) i12 0 p12 2 (C.headD 0+1)
    h12.image_bounded hi12 (by decide) (by decide) hb12 hm12.symm
  have hTState : Terminal16State T.tail (T.headD 0+1) :=
    ⟨N152CarrySeparation.NeutralRunInverse.aligned C.tail 0 0,
      i14,p14,h14.image_bounded,hi14,hb14,hm14.symm⟩
  have hEState := padded_terminal16_state
    (N152CarrySeparation.NeutralRunInverse.aligned T.tail 0 1)
    E.tail i16 1 p16 4 (E.headD 0-5)
    h16.image_bounded hi16 (by decide) (by decide) hb16 hm16.symm
  refine ⟨hMaps,?_,hTState,?_⟩
  · simpa only [Nat.add_zero,Nat.reduceAdd,List.append_assoc,
      List.cons_append,List.nil_append] using hCState
  · simpa only [Nat.reduceAdd] using hEState

#print axioms b537_q11_zero_first_terminal_tail
#print axioms b537_q11_zero_second_terminal_tail
#print axioms b537_zero_tail_maps_terminal_states
end B537Q11ZeroTerminalTails
end UniformCapLeftTailDynamics
