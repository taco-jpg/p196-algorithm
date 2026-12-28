import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenThirtySixNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualEarlyTrace
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical

namespace UniformCapLeftTailDynamics.PhaseSixteenThirtySixNinePhysical
open N76UniformCapAccounting
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix PhaseThirtyTwoPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open CompletePrefixLinks PhaseSixteenThirtySixNineTables
open PhaseSixteenThirtySixNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev EarlierNinePhysicalParents (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseSixteenEighteenTrace Q B ∧ PhaseNineteenHeadTrace Q (Q 18) ∧
    PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    PhaseTwentySevenThirtyOneTrace Q (Q 27)

/-- Full original records remain the first result. Every normalized cut below
uses the same actual Q and the same phase15 tail B. -/
theorem earlier_nine_tail_of_physical
    (Q : Nat → List Nat) (B : List Nat)
    (hParents : EarlierNinePhysicalParents Q B) :
    EarlierNinePhysicalParents Q B ∧ CompleteEarlierNineTail Q B := by
  have hKeep := hParents
  obtain ⟨h16,h19,h23,h27⟩ := hParents
  obtain ⟨hB,hBne,h15word,hBf,hBr,hD,h16word,h17word,hE,
    h18word,hEf,hEr,hElast,hEdrop,hBlast⟩ := h16
  have h17 : bounded (Q 17) := by simpa only [h17word] using hE
  have h17r : exitCarry (Q 17).reverse 1=0 := by
    simpa only [h17word] using hEr
  have h18actual : Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
    simpa only [h17word] using h18word
  obtain ⟨h18,h20,h19Rows⟩ := h19
  obtain ⟨h18b,h18self,h19b,h19ne,h18cut,h20word,h19f,h19r,h19last⟩ := h18
  obtain ⟨h20b,h20self,h21b,h20cut,h22word,h21f,h21r,h22b,h22cut,
    h21ne,h21Rows⟩ := h20
  obtain ⟨h23b,h23self,h23f,h23r,h23ne,h24word,h24b,h24cut,h25b,
    h25f,h25r,h26word,h26b,h26r,h26cut,h25ne,h25lo,h25hi,h25edge⟩ := h23
  obtain ⟨h27b,h27self,h27f,h27r,h28word,h28b,h28cut,h29b,h30word,
    h29f,h29r,h30b,h30cut,h29ne,h29Rows⟩ := h27
  have h18aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [h18actual] using h18b
  have h22aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using h22b
  have h24aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using h24b
  have h26aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0) := by
    simpa only [h26word] using h26b
  have h28aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1) := by
    simpa only [h28word] using h28b
  have l16 : CompletePrefixLink p16Config B (Q 17) [] [] 1 1 4 := by
    refine ⟨hB,hD,hBr,?_,?_⟩
    · exact bounded_reflected_port _ 1 hD (by decide)
    · change phase16Prefix (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
        =([]++Q 17)++[]
      simpa only [List.nil_append,List.append_nil] using h17word.symm
  have l18 : CompletePrefixLink p18Config (Q 17) (Q 19) [] [4] 1 0 2 := by
    refine ⟨h17,h18aligned,h17r,?_,?_⟩
    · exact bounded_reflected_port _ 0 h18aligned (by decide)
    · change phase18Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1)
        =([]++Q 19)++[4]
      simpa only [h18actual,List.nil_append] using h18cut
  have l20 : CompletePrefixLink p20Config (Q 19) (Q 21) [] [16] 0 0 8 := by
    refine ⟨h19b,h20b,h19r,?_,?_⟩
    · exact bounded_reflected_port _ 0 h20b (by decide)
    · change phase20Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
        =([]++Q 21)++[16]
      simpa only [List.nil_append] using h20cut
  have l22 : CompletePrefixLink p22Config (Q 21) (Q 23) [10] [] 1 1 4 := by
    refine ⟨h21b,h22aligned,h21r,?_,?_⟩
    · exact bounded_reflected_port _ 1 h22aligned (by decide)
    · change phase22Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1)
        =([10]++Q 23)++[]
      simpa only [h22word,List.append_nil,List.cons_append,List.nil_append] using h22cut
  have l24 : CompletePrefixLink p24Config (Q 23) (Q 25) [] [4] 1 0 2 := by
    refine ⟨h23b,h24aligned,h23r,?_,?_⟩
    · exact bounded_reflected_port _ 0 h24aligned (by decide)
    · change phase24Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1)
        =([]++Q 25)++[4]
      simpa only [h24word,List.nil_append] using h24cut
  have l26 : CompletePrefixLink p26Config (Q 25) (Q 27) [] [16] 0 0 8 := by
    refine ⟨h25b,h26aligned,h25r,?_,?_⟩
    · have hport : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0).reverse 0=1 := by
        simpa only [h26word] using h26r
      change exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0).reverse 0∈([1]:List Nat)
      rw [hport] <;> decide
    · change phase26Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0)
        =([]++Q 27)++[16]
      simpa only [h26word,List.nil_append] using h26cut
  have l28 : CompletePrefixLink p28Config (Q 27) (Q 29) [] [10] 1 1 4 := by
    refine ⟨h27b,h28aligned,h27r,?_,?_⟩
    · exact bounded_reflected_port _ 1 h28aligned (by decide)
    · change phase28Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1)
        =([]++Q 29)++[10]
      simpa only [h28word,List.nil_append] using h28cut
  have h19heads : (Q 19).headD 0=11 ∨ (Q 19).headD 0=13 := by
    rcases h19Rows with h11|h13
    · exact Or.inl h11.1
    · exact Or.inr h13.1
  have h21heads : (Q 21).headD 0=3 ∨ (Q 21).headD 0=7 := by
    rcases h21Rows with h3|h7
    · exact Or.inl h3.1
    · exact Or.inr h7.1
  exact ⟨hKeep,⟨l28,l26,l24,l22,l20,l18,l16,
    head_seed_pair (Q 21) 3 7 (by decide) (by decide) h21heads,
    head_seed_pair (Q 19) 11 13 (by decide) (by decide) h19heads⟩⟩

theorem returning_earlier_nine_tail
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ B, EarlierNinePhysicalParents Q B ∧ CompleteEarlierNineTail Q B := by
  have hEnds := returning_phase13_actual_fourteen_ends Q h
  obtain ⟨B,h16⟩ := returning_phase15_ends_eighteen_trace Q h (Q 13) hEnds
  have h19 := returning_phase18_twenty_three_head Q h (Q 18) rfl
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  exact ⟨B,earlier_nine_tail_of_physical Q B ⟨h16,h19,h23,h27⟩⟩

/-- Standalone physical consumer for either later branch that proves the
identical actual 552-word Q29 frontier. No later-cell or phase12 premise enters. -/
theorem returning_q29_nine_frontier_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h29len : 9≤(Q 29).length) (hFrontier : Q29NineFrontier Q) : False := by
  obtain ⟨B,hPhysical,hTail⟩ := returning_earlier_nine_tail Q h
  exact complete_q29_nine_frontier_impossible Q B hTail h29len hFrontier

theorem returning_complete_earlier_nine_chain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h31 : PhaseThirtyOneThirtyEightTrace Q)
    (hSeed35 : ∃ R, Q 35=[7,5,2,11,18]++R)
    (hSeed33 : ∃ R, Q 33=[12,9,10]++R)
    (h37len : 9≤(Q 37).length) :
    ∃ B, EarlierNinePhysicalParents Q B ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ CompleteEarlierNineChain Q B := by
  obtain ⟨B,hPhysical,hTail⟩ := returning_earlier_nine_tail Q h
  have h31Keep := h31
  obtain ⟨h31b,h31f,h31r,h32word,h32b,h32cut,h33b,h34word,h33f,h33r,
    h34b,h34cut,h35b,h36word,h35f,h35r,h36b,h36cut,h37b,h38edge,
    h37r,h37ne,h37head,h37tailr⟩ := h31
  have h27 := hPhysical.2.2.2
  obtain ⟨h27b,h27self,h27f,h27r,h28word,h28b,h28cut,h29b,h30word,
    h29f,h29r,h30b,h30cut,h29ne,h29Rows⟩ := h27
  have h32aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 31) 0 0) := by
    simpa only [h32word] using h32b
  have h34aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1) := by
    simpa only [h34word] using h34b
  have h36aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1) := by
    simpa only [h36word] using h36b
  have h30aligned : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 29) 0 1) := by
    simpa only [h30word] using h30b
  have l36 : CompletePrefixLink p36Config (Q 35) (Q 37) [] [4] 1 0 2 := by
    refine ⟨h35b,h36aligned,h35r,?_,?_⟩
    · exact bounded_reflected_port _ 0 h36aligned (by decide)
    · change phase18Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1)
        =([]++Q 37)++[4]
      simpa only [h36word,List.nil_append] using h36cut
  have l34 : CompletePrefixLink p34Config (Q 33) (Q 35) [] [10] 1 1 4 := by
    refine ⟨h33b,h34aligned,h33r,?_,?_⟩
    · exact bounded_reflected_port _ 1 h34aligned (by decide)
    · change phase34Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1)
        =([]++Q 35)++[10]
      simpa only [h34word,List.nil_append] using h34cut
  have l32 : CompletePrefixLink p32Config (Q 31) (Q 33) [] [16] 0 0 8 := by
    refine ⟨h31b,h32aligned,h31r,?_,?_⟩
    · exact bounded_reflected_port _ 0 h32aligned (by decide)
    · change phase32Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 31) 0 0)
        =([]++Q 33)++[16]
      simpa only [h32word,List.nil_append] using h32cut
  have l30 : CompletePrefixLink p30Config (Q 29) (Q 31) [6] [] 1 0 2 := by
    refine ⟨h29b,h30aligned,h29r,?_,?_⟩
    · exact bounded_reflected_port _ 0 h30aligned (by decide)
    · change phase30Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 29) 0 1)
        =([6]++Q 31)++[]
      simpa only [h30word,List.append_nil,List.cons_append,List.nil_append] using h30cut
  exact ⟨B,hPhysical,h31Keep,
    ⟨l36,l34,l32,l30,hTail,hSeed35,hSeed33,h37len⟩⟩

theorem returning_earlier_nine_prefix_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h31 : PhaseThirtyOneThirtyEightTrace Q)
    (hSeed35 : ∃ R, Q 35=[7,5,2,11,18]++R)
    (hSeed33 : ∃ R, Q 33=[12,9,10]++R)
    (h37len : 9≤(Q 37).length)
    (hPrefix : (Q 37).take 8=[8,6,6,8,12,12,8,10] ∨
      (Q 37).take 8=[8,6,6,8,12,12,8,14]) : False := by
  obtain ⟨B,hPhysical,h31Keep,hChain⟩ :=
    returning_complete_earlier_nine_chain Q h h31 hSeed35 hSeed33 h37len
  exact complete_earlier_nine_impossible Q B hChain hPrefix

#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixNinePhysical.earlier_nine_tail_of_physical
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixNinePhysical.returning_earlier_nine_tail
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixNinePhysical.returning_q29_nine_frontier_impossible
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixNinePhysical.returning_complete_earlier_nine_chain
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixNinePhysical.returning_earlier_nine_prefix_impossible
end UniformCapLeftTailDynamics.PhaseSixteenThirtySixNinePhysical
