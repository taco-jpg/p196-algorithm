import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenThirtySixEightTables
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenThirtySixNineExclusion

/-! The b8 branch enters the same Q29 frontier as b9. The full maps,
actual ports, original terminal suffixes, and the shortest length are retained.
The shared Q29-to16 obstruction is imported, not reproved. -/
namespace UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open CompletePrefixTrieChecks CompletePrefixLinks
open PhaseSixteenThirtySixNineTables PhaseSixteenThirtySixEightTables
open PhaseSixteenThirtySixNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original complete phase38 and phase36 equalities select the actual
nine-cell phase35 prefix. Every possible bounded eighth output is covered. -/
theorem complete_phase38_phase36_eight_frontier
    (T V G : List Nat) (f : Nat)
    (hT : bounded T) (hV : bounded V)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hTlen : 8≤T.length) (hf : f≤18)
    (hTseed : ∃ A, T=[6,6,8,12]++A)
    (hVseed : ∃ A, V=[7,5,2,11,18]++A)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,14,8,f]++G)
    (h36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T)++[4]) :
    trieContains (V.take 9) b8P34Input=true := by
  have h38cover : T.take 8∈runPrefix b8Phase38Config
      [11,6,11,13,10,14,8,f] := by
    have hp := run_prefix_cover b8Phase38Config T [6,6,8,12]
      [11,6,11,13,10,14,8,f] G 0 0 8 hT hR
      (by decide) (by decide) (by decide) (by decide)
      (by simpa only [b8Phase38Config,List.nil_append,List.length_cons,
        List.length_nil] using hTlen)
      hTseed (by decide) hTr
      (bounded_reflected_port
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 0 hR (by decide))
      h38
    simpa only [b8Phase38Config,List.nil_append,List.length_cons,
      List.length_nil] using hp
  have h36link : CompletePrefixLink p36Config V T [8] [4] 1 0 2 := by
    refine ⟨hV,hU,hVr,?_,h36⟩
    exact bounded_reflected_port
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 hU (by decide)
  have hlength := complete_link_length p36Config V T [8] [4] 1 0 2 h36link
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at hlength
  have hVlen : 9≤V.length := by omega
  have h36cover : V.take 9∈runPrefix p36Config (8::T.take 8) := by
    have hp := complete_link_prefix_cover p36Config V T [8] [4]
      [7,5,2,11,18] 1 0 2 8 h36link rfl
      (by decide) (by decide) (by decide) (by decide) hTlen
      (by simpa only [List.length_cons,List.length_nil,Nat.reduceAdd] using hVlen)
      hVseed (by decide)
    simpa only [List.length_cons,List.length_nil,List.cons_append,
      List.nil_append,Nat.reduceAdd] using hp
  have hc := phase38_phase36_eight_frontier_table f hf
  change (runPrefix b8Phase38Config [11,6,11,13,10,14,8,f]).all
    (fun P => (runPrefix p36Config (8::P)).all
      (fun V => trieContains V b8P34Input))=true at hc
  exact List.all_eq_true.mp
    (List.all_eq_true.mp hc (T.take 8) h38cover) (V.take 9) h36cover

/-- Only the three new earlier inverse steps are used. The phase31 prefix
is cut to eight cells before the actual leading6 at phase30 is included. -/
theorem complete_eight_bridge_q29_frontier
    (Q : Nat → List Nat) (B : List Nat)
    (hChain : CompleteEarlierNineChain Q B)
    (h35 : trieContains ((Q 35).take 9) b8P34Input=true) :
    9≤(Q 29).length ∧ Q29NineFrontier Q := by
  have l36 := complete_link_length p36Config (Q 35) (Q 37)
    [] [4] 1 0 2 hChain.p36
  have l34 := complete_link_length p34Config (Q 33) (Q 35)
    [] [10] 1 1 4 hChain.p34
  have l32 := complete_link_length p32Config (Q 31) (Q 33)
    [] [16] 0 0 8 hChain.p32
  have l30 := complete_link_length p30Config (Q 29) (Q 31)
    [6] [] 1 0 2 hChain.p30
  simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.add_zero]
    at l36 l34 l32 l30
  have h37len := hChain.length37
  have h35len : 9≤(Q 35).length := by omega
  have h33len : 9≤(Q 33).length := by omega
  have h31len : 9≤(Q 31).length := by omega
  have h29len : 9≤(Q 29).length := by omega
  have m33 : trieContains ((Q 33).take 9) b8P34Output=true := by
    exact checked_complete_link p34Config 9 9 b8P34Input b8P34Output
      (Q 33) (Q 35) [] [10] [12,9,10] 1 1 4
      hChain.p34 rfl (by decide) (by decide) (by decide) (by decide)
      h35len (by decide) h33len hChain.seed33 (by decide) b8_p34_table
      (by exact h35)
  have m31 : trieContains ((Q 31).take 9) b8P32Output=true := by
    exact checked_complete_link p32Config 9 9 b8P34Output b8P32Output
      (Q 31) (Q 33) [] [16] [] 0 0 8
      hChain.p32 rfl (by decide) (by decide) (by decide) (by decide)
      h33len (by decide) h31len ⟨(Q 31),rfl⟩ (by decide) b8_p32_table
      (by exact m33)
  have m31cut : trieContains ((Q 31).take 8) b8Take31Output=true := by
    have hp := checked_take_step 9 8 b8P32Output b8Take31Output
      ((Q 31).take 9) b8_take31_table m31 (List.length_take_of_le h31len)
    simpa only [List.take_take,Nat.min_eq_left (by decide : 8≤9)] using hp
  have m29 : trieContains ((Q 29).take 9) p28Input=true := by
    exact checked_complete_link p30Config 9 8 b8P30Input p28Input
      (Q 29) (Q 31) [6] [] [] 1 0 2
      hChain.p30 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) h29len ⟨(Q 29),rfl⟩ (by decide) b8_p30_table
      (by exact m31cut)
  exact ⟨h29len,m29⟩

/-- A complete b8 phase38 source is incompatible with the retained same-Q
phase16-to36 chain. The downstream frontier obstruction is used once. -/
theorem complete_earlier_eight_impossible
    (Q : Nat → List Nat) (B T G : List Nat) (f : Nat)
    (hChain : CompleteEarlierNineChain Q B)
    (h37 : Q 37=8::T)
    (hT : bounded T)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hTr : exitCarry T.reverse 0=0)
    (hTseed : ∃ A, T=[6,6,8,12]++A)
    (hf : f≤18)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,14,8,f]++G) : False := by
  have hTlen : 8≤T.length := by
    have hl := hChain.length37
    rw [h37] at hl
    simp only [List.length_cons] at hl
    omega
  have h36 := hChain.p36.full_word
  rw [h37] at h36
  change paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1) 0 0
    (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1).reverse 0) 2
      =(8::T)++[4] at h36
  have h35 := complete_phase38_phase36_eight_frontier T (Q 35) G f
    hT hChain.p36.source_bound hR hChain.p36.aligned_bound
    hTlen hf hTseed hChain.seed35 hTr hChain.p36.source_reverse h38 h36
  obtain ⟨h29len,hFrontier⟩ := complete_eight_bridge_q29_frontier Q B hChain h35
  exact complete_q29_nine_frontier_impossible Q B hChain.earlier h29len hFrontier

#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightExclusion.complete_phase38_phase36_eight_frontier
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightExclusion.complete_eight_bridge_q29_frontier
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightExclusion.complete_earlier_eight_impossible
end UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightExclusion
