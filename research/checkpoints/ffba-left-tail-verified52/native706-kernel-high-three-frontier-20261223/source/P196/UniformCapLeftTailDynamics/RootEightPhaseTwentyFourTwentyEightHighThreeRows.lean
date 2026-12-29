import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreeActualRows

/-! The SAME phase24 predecessor further restricts the actual phase26/28
prefixes. Every complete map keeps its terminal4/16/10 coefficient.
The accepted arbitrary-word prefix cover supplies both cuts; only the two
new finite row certificates are checked here. No listed prefix is claimed
to extend to a full returning orbit. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentySixTwentyEightHighThreeActualRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyFourTwentyEightHighThreeRows

def highThreePhase24LowPairs : List (List Nat × List Nat) := [
  ([1,1,11,5,6,1,16,8],[5,9,10,11,15,9,2,11]),
  ([1,1,11,5,6,6,6,9],[5,9,10,11,10,11,10,13]),
  ([1,1,11,5,6,6,6,9],[5,9,10,11,10,11,15,7]),
  ([1,1,15,10,11,5,16,8],[5,9,12,16,17,9,2,11])]

def highThreePhase24HighPairs : List (List Nat × List Nat) := [
  ([5,11,10,15,1,6,6,9],[7,12,12,9,5,2,1,3]),
  ([5,11,10,15,1,6,6,9],[7,12,12,9,5,2,1,8]),
  ([5,11,10,15,1,6,6,9],[7,12,12,9,5,2,5,13]),
  ([5,11,10,15,1,6,6,9],[7,12,12,9,5,6,11,7]),
  ([5,11,10,15,5,11,11,9],[7,12,12,9,7,7,3,1]),
  ([5,11,10,15,5,11,11,9],[7,12,12,9,7,7,3,6]),
  ([5,11,10,15,5,11,11,9],[7,12,12,9,7,7,7,11]),
  ([5,11,10,15,5,11,11,8],[7,12,12,9,7,7,3,1]),
  ([5,11,10,15,5,11,11,8],[7,12,12,9,7,7,3,5]),
  ([5,11,10,15,5,11,11,8],[7,12,12,9,7,7,7,11])]

def phase24PrefixPossible (xs : List Nat) : Bool :=
  decide (prefixPreimages xs [] 1 0 0 0 1≠[] ∨
    prefixPreimages xs [] 1 0 0 1 2≠[])

theorem phase24_high_three_low_pairs_check :
    highThreePredecessorsLow.all (fun ys =>
      ((prefixPreimages ys [] 0 0 0 1 0).filter phase24PrefixPossible).all
        (fun xs => decide ((ys,xs)∈highThreePhase24LowPairs)))=true := by
  decide

theorem phase24_high_three_high_pairs_check :
    highThreePredecessorsHighAtPhase26One.all (fun ys =>
      ((prefixPreimages ys [] 0 0 0 1 0).filter phase24PrefixPossible).all
        (fun xs => decide ((ys,xs)∈highThreePhase24HighPairs)))=true := by
  decide

/-- The complete phase24 image selects the actual X prefix which occurs
in the complete phase26 preimage list. Both uses share the same X.
The phase28 reflected port remains correlated with both earlier prefixes. -/
theorem complete_phase24_to28_high_three_prefix_pairs
    (P X T R : List Nat)
    (hP : bounded P) (hX : bounded X) (hT : bounded T)
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hGX : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hGT : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hPr : exitCarry P.reverse 1=0)
    (hXr : exitCarry X.reverse 0=0)
    (hTr : exitCarry T.reverse 1=0)
    (hGXr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      X++[4])
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16])
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10]) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      X++[4]) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16]) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10]) ∧
    ((exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=0 ∧
      (T.take 8,X.take 8)∈highThreePhase24LowPairs) ∨
     (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 ∧
      (T.take 8,X.take 8)∈highThreePhase24HighPairs)) := by
  have hRows := (complete_phase26_one_phase28_high_three_prefix_rows
    X T R hX hT hGX hGT hXr hTr hGXr h26 h28).2.2
  have hTlen : 8≤T.length := by
    have he := congrArg List.length h28
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,highThreeTargetPrefix,
      List.length_cons,List.length_nil] at he
    omega
  have hPX : P.length=X.length := by
    have he := congrArg List.length h24
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hXT : X.length=T.length := by
    have he := congrArg List.length h26
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hTtake : (T.take 8).length=8 := by
    have he := congrArg List.length (List.take_append_drop 8 T)
    simp only [List.length_append,List.length_drop] at he
    omega
  have hTakeX : (X.take 8).length≤P.length := by
    have he := congrArg List.length (List.take_append_drop 8 X)
    simp only [List.length_append] at he
    omega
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
    hTakeX ⟨P,by simp only [List.nil_append]⟩ h24cut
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
  have hPossible :
      prefixPreimages (X.take 8) [] 1 0 0 0 1≠[] ∨
      prefixPreimages (X.take 8) [] 1 0 0 1 2≠[] := by
    rcases h24cases with h0 | h1
    · left
      intro he
      simpa only [hPr,h0,Nat.reduceAdd,he,List.not_mem_nil] using h24cover
    · right
      intro he
      simpa only [hPr,h1,Nat.reduceAdd,he,List.not_mem_nil] using h24cover
  have hTakeT : (T.take 8).length≤X.length := by omega
  have h26cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T.take 8++(T.drop 8++[16]) := by
    rw [h26,←List.append_assoc,List.take_append_drop]
  have h26cover := prefix_preimages_cover
    X [] (T.take 8) (T.drop 8++[16]) 0 0 0 0 0 8
    hX hGX (by decide) (by decide) (by decide) (by decide)
    hTakeT ⟨X,by simp only [List.nil_append]⟩ h26cut
  have hInput : X.take 8∈prefixPreimages (T.take 8) [] 0 0 0 1 0 := by
    simpa only [hPr,hXr,hGXr,hTtake] using h26cover
  have hFilter : X.take 8∈
      (prefixPreimages (T.take 8) [] 0 0 0 1 0).filter phase24PrefixPossible :=
    List.mem_filter.mpr ⟨hInput,decide_eq_true hPossible⟩
  refine ⟨h24,h26,h28,?_⟩
  rcases hRows with hLow | hHigh
  · refine Or.inl ⟨hLow.1,?_⟩
    have hCheck := (List.all_eq_true.mp phase24_high_three_low_pairs_check)
      (T.take 8) hLow.2
    exact of_decide_eq_true ((List.all_eq_true.mp hCheck) (X.take 8) hFilter)
  · refine Or.inr ⟨hHigh.1,?_⟩
    have hCheck := (List.all_eq_true.mp phase24_high_three_high_pairs_check)
      (T.take 8) hHigh.2
    exact of_decide_eq_true ((List.all_eq_true.mp hCheck) (X.take 8) hFilter)

#print axioms phase24_high_three_low_pairs_check
#print axioms phase24_high_three_high_pairs_check
#print axioms complete_phase24_to28_high_three_prefix_pairs
end PhaseTwentyFourTwentyEightHighThreeRows
end UniformCapLeftTailDynamics
