import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Init.Data.List.TakeDrop

/-! Necessary correlated eight-cell predecessors of the high-three Q29
opening under the SAME complete phase26 and phase28 maps.
Both terminal16/10 outputs and the true aligned/reflected inlets remain.
The accepted generic prefix cover is reused without another induction.
The two finite decide certificates are source-only until native checking.
This is a raw full-map restriction, not a ReturningLeftCap construction
or a claim that any listed prefix extends to a complete physical word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentySixTwentyEightHighThreePrefixRows

def highThreeTargetPrefix : List Nat := [10,6,5,4,5,6,6,12]

def highThreePredecessorsLow : List (List Nat) := [
  [1,1,11,5,6,1,16,8],
  [1,1,11,5,6,6,6,9],
  [1,1,15,10,11,5,16,8],
  [1,1,15,15,1,1,16,8],
  [1,1,15,15,1,6,6,9],
  [1,1,15,15,5,11,11,9],
  [1,1,15,15,5,11,11,8],
  [1,6,5,11,1,1,16,8],
  [1,6,5,11,1,6,6,9],
  [1,6,5,11,5,11,11,9],
  [1,6,5,11,5,11,11,8]]

def highThreePredecessorsHigh : List (List Nat) := [
  [5,11,10,10,11,5,16,8],
  [5,11,10,10,15,11,1,9],
  [5,11,10,10,15,15,11,4],
  [5,11,10,10,15,15,11,9],
  [5,11,10,10,15,15,11,8],
  [5,11,10,10,15,15,15,18],
  [5,11,10,15,1,1,16,8],
  [5,11,10,15,1,6,6,9],
  [5,11,10,15,5,11,11,9],
  [5,11,10,15,5,11,11,8],
  [5,11,15,5,6,6,6,9]]

def highThreePredecessorRows : Nat → List (List Nat)
  | 0 => highThreePredecessorsLow
  | _+1 => highThreePredecessorsHigh

def phase26PrefixPossible (ys : List Nat) : Bool :=
  decide (prefixPreimages ys [] 0 0 0 0 0≠[] ∨
    prefixPreimages ys [] 0 0 0 1 0≠[])

/-- Two finite checks, indexed by the actual reflected phase28 image port.
No source suffix or terminal is replaced by an unconstrained surrogate. -/
theorem phase26_phase28_high_three_prefix_check
    (s : Nat) (hs : s≤1) :
    ((prefixPreimages highThreeTargetPrefix [] 1 0 0 s (7+s)).filter
      phase26PrefixPossible).all
        (fun ys => decide (ys∈highThreePredecessorRows s))=true := by
  have hCases : s=0 ∨ s=1 := by omega
  rcases hCases with rfl | rfl <;> decide +kernel

/-- The same complete intermediate word T is used in both maps.
The result keeps both original maps and records the actual image port
together with its eleven necessary eight-cell prefixes. -/
theorem complete_phase26_phase28_high_three_prefix_rows
    (X T R : List Nat)
    (hX : bounded X) (hT : bounded T)
    (hGX : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hGT : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hXr : exitCarry X.reverse 0=0)
    (hTr : exitCarry T.reverse 1=0)
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16])
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10]) :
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
      T.take 8∈highThreePredecessorsLow) ∨
     (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 ∧
      T.take 8∈highThreePredecessorsHigh)) := by
  have hTlength : highThreeTargetPrefix.length≤T.length := by
    have he := congrArg List.length h28
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,highThreeTargetPrefix,
      List.length_cons,List.length_nil] at he ⊢
    omega
  have hLengths : X.length=T.length := by
    have he := congrArg List.length h26
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hTakeLength : (T.take 8).length≤X.length := by
    have he := congrArg List.length (List.take_append_drop 8 T)
    simp only [List.length_append] at he
    omega
  have h26cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T.take 8++(T.drop 8++[16]) := by
    rw [h26,←List.append_assoc,List.take_append_drop]
  have h26cover := prefix_preimages_cover
    X [] (T.take 8) (T.drop 8++[16]) 0 0 0 0 0 8
    hX hGX (by decide) (by decide) (by decide) (by decide)
    hTakeLength ⟨X,by simp only [List.nil_append]⟩ h26cut
  have h26port :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0≤1 :=
    exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0
      (by decide) (fun a ha => hGX a (List.mem_reverse.mp ha))
  have h26cases :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=0 ∨
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1 := by
    omega
  have hPossible :
      prefixPreimages (T.take 8) [] 0 0 0 0 0≠[] ∨
      prefixPreimages (T.take 8) [] 0 0 0 1 0≠[] := by
    rcases h26cases with h0 | h1
    · left
      intro he
      simpa only [hXr,h0,he,List.not_mem_nil] using h26cover
    · right
      intro he
      simpa only [hXr,h1,he,List.not_mem_nil] using h26cover
  have h28port :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1≤1 :=
    exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1
      (by decide) (fun a ha => hGT a (List.mem_reverse.mp ha))
  have h28cover := prefix_preimages_cover
    T [] highThreeTargetPrefix (R++[10]) 1 1 0 1
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4
    hT hGT (by decide) (by decide) (by decide) (by decide)
    hTlength ⟨T,by simp only [List.nil_append]⟩
    (by simpa only [List.append_assoc] using h28)
  have hInput :
      T.take 8∈prefixPreimages highThreeTargetPrefix [] 1 0 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) := by
    simpa only [hTr,highThreeTargetPrefix,
      List.length_cons,List.length_nil] using h28cover
  have hFilter :
      T.take 8∈
        (prefixPreimages highThreeTargetPrefix [] 1 0 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)
          (7+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)).filter
          phase26PrefixPossible := by
    exact List.mem_filter.mpr ⟨hInput,decide_eq_true hPossible⟩
  have hRows :
      T.take 8∈highThreePredecessorRows
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) :=
    of_decide_eq_true ((List.all_eq_true.mp
      (phase26_phase28_high_three_prefix_check _ h28port)) _ hFilter)
  refine ⟨h26,h28,?_⟩
  have hCases :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=0 ∨
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 := by
    omega
  rcases hCases with h0 | h1
  · exact Or.inl ⟨h0,by simpa only [h0,highThreePredecessorRows] using hRows⟩
  · exact Or.inr ⟨h1,by simpa only [h1,highThreePredecessorRows] using hRows⟩

#print axioms phase26_phase28_high_three_prefix_check
#print axioms complete_phase26_phase28_high_three_prefix_rows
end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
