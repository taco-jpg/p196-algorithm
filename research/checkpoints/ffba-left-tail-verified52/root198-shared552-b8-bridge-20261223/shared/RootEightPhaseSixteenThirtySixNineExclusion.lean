import P196.UniformCapLeftTailDynamics.RootEightCompletePrefixLinks
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenThirtySixNineTables

namespace UniformCapLeftTailDynamics.PhaseSixteenThirtySixNineExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open CompletePrefixTrieChecks CompletePrefixLinks PhaseSixteenThirtySixNineTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Complete same-Q maps from the actual phase15 tail through phase28. -/
structure CompleteEarlierNineTail (Q : Nat → List Nat) (B : List Nat) : Prop where
  p28 : CompletePrefixLink p28Config (Q 27) (Q 29) [] [10] 1 1 4
  p26 : CompletePrefixLink p26Config (Q 25) (Q 27) [] [16] 0 0 8
  p24 : CompletePrefixLink p24Config (Q 23) (Q 25) [] [4] 1 0 2
  p22 : CompletePrefixLink p22Config (Q 21) (Q 23) [10] [] 1 1 4
  p20 : CompletePrefixLink p20Config (Q 19) (Q 21) [] [16] 0 0 8
  p18 : CompletePrefixLink p18Config (Q 17) (Q 19) [] [4] 1 0 2
  p16 : CompletePrefixLink p16Config (B) (Q 17) [] [] 1 1 4
  seed21 : ∃ seed, seed∈([[3],[7]]:List (List Nat)) ∧ ∃ R, Q 21=seed++R
  seed19 : ∃ seed, seed∈([[11],[13]]:List (List Nat)) ∧ ∃ R, Q 19=seed++R

/-- The concrete 552-word necessary frontier, on the actual Q29 prefix. -/
abbrev Q29NineFrontier (Q : Nat → List Nat) : Prop :=
  trieContains ((Q 29).take 9) p28Input=true

structure CompleteEarlierNineChain (Q : Nat → List Nat) (B : List Nat) : Prop where
  p36 : CompletePrefixLink p36Config (Q 35) (Q 37) [] [4] 1 0 2
  p34 : CompletePrefixLink p34Config (Q 33) (Q 35) [] [10] 1 1 4
  p32 : CompletePrefixLink p32Config (Q 31) (Q 33) [] [16] 0 0 8
  p30 : CompletePrefixLink p30Config (Q 29) (Q 31) [6] [] 1 0 2
  earlier : CompleteEarlierNineTail Q B
  seed35 : ∃ R, Q 35=[7,5,2,11,18]++R
  seed33 : ∃ R, Q 33=[12,9,10]++R
  length37 : 9≤(Q 37).length

/-- A shared frontier obstruction. Every terminal-bearing equation is retained.
The phase22 leading10 read and the shorter phase15 tail use explicit eight-cell
cuts, so the statement includes the shortest common length-nine boundary. -/
theorem complete_q29_nine_frontier_impossible
    (Q : Nat → List Nat) (B : List Nat)
    (hTail : CompleteEarlierNineTail Q B)
    (h29len : 9≤(Q 29).length) (hFrontier : Q29NineFrontier Q) : False := by
  have l28 := complete_link_length p28Config (Q 27) (Q 29)
    [] [10] 1 1 4 hTail.p28
  have l26 := complete_link_length p26Config (Q 25) (Q 27)
    [] [16] 0 0 8 hTail.p26
  have l24 := complete_link_length p24Config (Q 23) (Q 25)
    [] [4] 1 0 2 hTail.p24
  have l22 := complete_link_length p22Config (Q 21) (Q 23)
    [10] [] 1 1 4 hTail.p22
  have l20 := complete_link_length p20Config (Q 19) (Q 21)
    [] [16] 0 0 8 hTail.p20
  have l18 := complete_link_length p18Config (Q 17) (Q 19)
    [] [4] 1 0 2 hTail.p18
  have l16 := complete_link_length p16Config (B) (Q 17)
    [] [] 1 1 4 hTail.p16
  simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.add_zero]
    at l28 l26 l24 l22 l20 l18 l16
  have h27len : 9≤(Q 27).length := by omega
  have h25len : 9≤(Q 25).length := by omega
  have h23len : 9≤(Q 23).length := by omega
  have h21len : 9≤(Q 21).length := by omega
  have h19len : 9≤(Q 19).length := by omega
  have h17len : 9≤(Q 17).length := by omega
  have hBlen : 8≤B.length := by omega
  obtain ⟨seed21,hseed21mem,hseed21⟩ := hTail.seed21
  obtain ⟨seed19,hseed19mem,hseed19⟩ := hTail.seed19
  have m27 : trieContains ((Q 27).take 9) p28Output=true := by
    exact checked_complete_link p28Config 9 9 p28Input p28Output
      (Q 27) (Q 29) [] [10] [] 1 1 4
      hTail.p28 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) ⟨(Q 27),rfl⟩ (by decide) p28_table
      (by exact hFrontier)
  have m25 : trieContains ((Q 25).take 9) p26Output=true := by
    exact checked_complete_link p26Config 9 9 p26Input p26Output
      (Q 25) (Q 27) [] [16] [] 0 0 8
      hTail.p26 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) ⟨(Q 25),rfl⟩ (by decide) p26_table
      (by exact m27)
  have m23 : trieContains ((Q 23).take 9) p24Output=true := by
    exact checked_complete_link p24Config 9 9 p24Input p24Output
      (Q 23) (Q 25) [] [4] [] 1 0 2
      hTail.p24 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) ⟨(Q 23),rfl⟩ (by decide) p24_table
      (by exact m25)
  have m23cut : trieContains ((Q 23).take 8) take23Output=true := by
    have ht := checked_take_step 9 8 take23Input take23Output
      ((Q 23).take 9) take23_table m23 (List.length_take_of_le h23len)
    simpa only [List.take_take,Nat.min_eq_left (by decide : 8≤9)] using ht
  have m21 : trieContains ((Q 21).take 9) p22Output=true := by
    exact checked_complete_link p22Config 9 8 p22Input p22Output
      (Q 21) (Q 23) [10] [] seed21 1 1 4
      hTail.p22 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) hseed21 hseed21mem p22_table
      (by exact m23cut)
  have m19 : trieContains ((Q 19).take 9) p20Output=true := by
    exact checked_complete_link p20Config 9 9 p20Input p20Output
      (Q 19) (Q 21) [] [16] seed19 0 0 8
      hTail.p20 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) hseed19 hseed19mem p20_table
      (by exact m21)
  have m17 : trieContains ((Q 17).take 9) p18Output=true := by
    exact checked_complete_link p18Config 9 9 p18Input p18Output
      (Q 17) (Q 19) [] [4] [] 1 0 2
      hTail.p18 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) ⟨(Q 17),rfl⟩ (by decide) p18_table
      (by exact m19)
  have m17cut : trieContains ((Q 17).take 8) take17Output=true := by
    have ht := checked_take_step 9 8 take17Input take17Output
      ((Q 17).take 9) take17_table m17 (List.length_take_of_le h17len)
    simpa only [List.take_take,Nat.min_eq_left (by decide : 8≤9)] using ht
  have mB : trieContains ((B).take 8) p16Output=true := by
    exact checked_complete_link p16Config 8 8 p16Input p16Output
      (B) (Q 17) [] [] [] 1 1 4
      hTail.p16 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) ⟨(B),rfl⟩ (by decide) p16_table
      (by exact m17cut)
  have hfalse : trieContains (B.take 8) p16Output=false :=
    trie_contains_empty (B.take 8)
  have hbad : false=true := hfalse.symm.trans mB
  cases hbad

/-- The two actual b9 phase37 prefixes enter the shared Q29 frontier. -/
theorem complete_earlier_nine_impossible
    (Q : Nat → List Nat) (B : List Nat)
    (hChain : CompleteEarlierNineChain Q B)
    (hPrefix : (Q 37).take 8=[8,6,6,8,12,12,8,10] ∨
      (Q 37).take 8=[8,6,6,8,12,12,8,14]) : False := by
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
  have m37 : trieContains ((Q 37).take 8) p36Input=true := by
    rcases hPrefix with h10|h14
    · simpa only [h10] using
        (show trieContains [8,6,6,8,12,12,8,10] p36Input=true from by decide)
    · simpa only [h14] using
        (show trieContains [8,6,6,8,12,12,8,14] p36Input=true from by decide)
  have m35 : trieContains ((Q 35).take 8) p36Output=true := by
    exact checked_complete_link p36Config 8 8 p36Input p36Output
      (Q 35) (Q 37) [] [4] [7,5,2,11,18] 1 0 2
      hChain.p36 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) hChain.seed35 (by decide) p36_table
      (by exact m37)
  have m33 : trieContains ((Q 33).take 8) p34Output=true := by
    exact checked_complete_link p34Config 8 8 p34Input p34Output
      (Q 33) (Q 35) [] [10] [12,9,10] 1 1 4
      hChain.p34 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) hChain.seed33 (by decide) p34_table
      (by exact m35)
  have m31 : trieContains ((Q 31).take 8) p32Output=true := by
    exact checked_complete_link p32Config 8 8 p32Input p32Output
      (Q 31) (Q 33) [] [16] [] 0 0 8
      hChain.p32 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) ⟨(Q 31),rfl⟩ (by decide) p32_table
      (by exact m33)
  have m29 : trieContains ((Q 29).take 9) p30Output=true := by
    exact checked_complete_link p30Config 9 8 p30Input p30Output
      (Q 29) (Q 31) [6] [] [] 1 0 2
      hChain.p30 rfl (by decide) (by decide) (by decide) (by decide)
      (by omega) (by decide) (by omega) ⟨(Q 29),rfl⟩ (by decide) p30_table
      (by exact m31)
  exact complete_q29_nine_frontier_impossible Q B hChain.earlier h29len m29

#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixNineExclusion.complete_q29_nine_frontier_impossible
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixNineExclusion.complete_earlier_nine_impossible
end UniformCapLeftTailDynamics.PhaseSixteenThirtySixNineExclusion
