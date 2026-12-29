import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourTwentyEightHighThreeRows
import Init.Data.List.Nat.TakeDrop

/-! The SAME phase22 predecessor removes two of the four low-port
phase24/26/28 rows. The complete phase22 output consumes head10, so its
eight-cell cover uses only seven cells of P. The arbitrary-word cover is
reused unchanged; the new finite certificate checks only the two rejected
low rows. No prefix is asserted to have a returning realization.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyFourTwentyEightHighThreeRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoTwentyEightHighThreeRows

def highThreePhase22LowPairs : List (List Nat × List Nat) := [
  ([1,1,11,5,6,6,6,9],[5,9,10,11,10,11,10,13]),
  ([1,1,11,5,6,6,6,9],[5,9,10,11,10,11,15,7])]

def phase22PrefixPossible (ps : List Nat) : Bool :=
  decide (prefixPreimages (10::ps.take 7) [] 0 0 0 0 4≠[] ∨
    prefixPreimages (10::ps.take 7) [] 0 0 0 1 5≠[])

def phase22Phase24Preimages (xs : List Nat) : List (List Nat) :=
  ((prefixPreimages xs [] 1 0 0 0 1)++
    (prefixPreimages xs [] 1 0 0 1 2)).filter phase22PrefixPossible

theorem phase22_high_three_low_pairs_check :
    highThreePhase24LowPairs.all (fun tx =>
      decide (tx∈highThreePhase22LowPairs ∨
        phase22Phase24Preimages tx.2=[]))=true := by
  decide

/-- The phase22 and phase24 covers meet at the actual P.take8. The
consumed phase22 head contributes one cell, and the seven-cell P prefix
is covered at its exact source length. Neither terminal is discarded. -/
theorem complete_phase22_phase24_high_three_prefix_pairs
    (W P X T : List Nat) (k : Nat)
    (hW : bounded W) (hP : bounded P)
    (hGW : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hWr : exitCarry W.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hX8 : 8≤X.length)
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 0 1
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      10::P)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      X++[4])
    (hRows :
      (k=0 ∧ (T.take 8,X.take 8)∈highThreePhase24LowPairs) ∨
      (k=1 ∧ (T.take 8,X.take 8)∈highThreePhase24HighPairs)) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 0 1
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      10::P) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      X++[4]) ∧
    ((k=0 ∧ (T.take 8,X.take 8)∈highThreePhase22LowPairs) ∨
     (k=1 ∧ (T.take 8,X.take 8)∈highThreePhase24HighPairs)) := by
  have hPX : P.length=X.length := by
    have he := congrArg List.length h24
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hWP : W.length=P.length := by
    have he := congrArg List.length h22
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_cons] at he
    omega
  have hXtake : (X.take 8).length=8 := List.length_take_of_le hX8
  have hP7 : (P.take 7).length=7 :=
    List.length_take_of_le (by omega)
  have h22len : (10::P.take 7).length≤W.length := by
    simp only [List.length_cons,hP7]
    all_goals omega
  have h22cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 0 1
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      (10::P.take 7)++P.drop 7 := by
    rw [h22,List.cons_append,List.take_append_drop]
  have h22cover := prefix_preimages_cover
    W [] (10::P.take 7) (P.drop 7) 0 1 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4
    hW hGW (by decide) (by decide) (by decide) (by decide)
    h22len ⟨W,by simp only [List.nil_append]⟩ h22cut
  have h22port : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1≤1 :=
    exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1
      (by decide) (fun a ha => hGW a (List.mem_reverse.mp ha))
  have h22cases : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1=0 ∨
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1=1 := by
    omega
  have hPossible : prefixPreimages (10::P.take 7) [] 0 0 0 0 4≠[] ∨
      prefixPreimages (10::P.take 7) [] 0 0 0 1 5≠[] := by
    rcases h22cases with h0 | h1
    · left
      intro he
      simpa only [hWr,h0,Nat.reduceAdd,he,List.not_mem_nil] using h22cover
    · right
      intro he
      simpa only [hWr,h1,Nat.reduceAdd,he,List.not_mem_nil] using h22cover
  have hPossibleTake : phase22PrefixPossible (P.take 8)=true := by
    apply decide_eq_true
    have hMin : min (7:Nat) 8=7 := by decide
    simpa only [List.take_take,hMin] using hPossible
  have h24len : (X.take 8).length≤P.length := by omega
  have h24cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      X.take 8++(X.drop 8++[4]) := by
    rw [h24,←List.append_assoc,List.take_append_drop]
  have h24cover := prefix_preimages_cover
    P [] (X.take 8) (X.drop 8++[4]) 1 1 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2
    hP hGP (by decide) (by decide) (by decide) (by decide)
    h24len ⟨P,by simp only [List.nil_append]⟩ h24cut
  have h24port : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0≤1 :=
    exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0
      (by decide) (fun a ha => hGP a (List.mem_reverse.mp ha))
  have h24cases : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0=0 ∨
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0=1 := by
    omega
  have hInput : P.take 8∈
      (prefixPreimages (X.take 8) [] 1 0 0 0 1)++
        (prefixPreimages (X.take 8) [] 1 0 0 1 2) := by
    rcases h24cases with h0 | h1
    · apply List.mem_append_left
      simpa only [hPr,h0,Nat.reduceAdd,hXtake] using h24cover
    · apply List.mem_append_right
      simpa only [hPr,h1,Nat.reduceAdd,hXtake] using h24cover
  have hFilter : P.take 8∈phase22Phase24Preimages (X.take 8) :=
    List.mem_filter.mpr ⟨hInput,hPossibleTake⟩
  refine ⟨h22,h24,?_⟩
  rcases hRows with hLow | hHigh
  · refine Or.inl ⟨hLow.1,?_⟩
    have hCheck := (List.all_eq_true.mp phase22_high_three_low_pairs_check)
      (T.take 8,X.take 8) hLow.2
    have hClass : (T.take 8,X.take 8)∈highThreePhase22LowPairs ∨
        phase22Phase24Preimages (X.take 8)=[] := of_decide_eq_true hCheck
    rcases hClass with hGood | hEmpty
    · exact hGood
    · exact False.elim (by
        simpa only [hEmpty,List.not_mem_nil] using hFilter)
  · exact Or.inr hHigh

#print axioms phase22_high_three_low_pairs_check
#print axioms complete_phase22_phase24_high_three_prefix_pairs
end PhaseTwentyTwoTwentyEightHighThreeRows
end UniformCapLeftTailDynamics
