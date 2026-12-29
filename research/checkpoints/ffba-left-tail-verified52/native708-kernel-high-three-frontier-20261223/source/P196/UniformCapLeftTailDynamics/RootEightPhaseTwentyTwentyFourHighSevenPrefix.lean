import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Five-cell correlated restriction for the complementary phase23 head7 lane.
All three complete padded maps retain their terminal coefficients.
The finite certificate uses only the existing proved arbitrary-word cover.
It does not claim that any enumerated prefix has a physical realization. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourHighSevenPrefix

def phase20ThirteenPossible (ys : List Nat) : Bool :=
  decide (prefixPreimages ys [13] 1 0 1 0 0≠[] ∨
    prefixPreimages ys [13] 1 0 1 1 1≠[])

def phase22SevenPreimages (ps : List Nat) : List (List Nat) :=
  ((prefixPreimages (10::ps.take 4) [7] 0 0 0 0 4)++
    (prefixPreimages (10::ps.take 4) [7] 0 0 0 1 5)).filter
      phase20ThirteenPossible

def phase24FivePreimages (d : Nat) : List (List Nat) :=
  (prefixPreimages [7,12,12,9,d] [] 1 0 0 0 1)++
    (prefixPreimages [7,12,12,9,d] [] 1 0 0 1 2)

theorem high_seven_five_prefix_check (d : Nat) (hd : d=5 ∨ d=7) :
    (phase24FivePreimages d).all (fun ps =>
      (phase22SevenPreimages ps).all (fun a =>
        decide (ps.take 2=[7,3] ∧ a.take 3=[7,10,10])))=true := by
  rcases hd with rfl | rfl <;> decide

theorem complete_phase20_phase22_phase24_high_seven_prefixes
    (S A P V : List Nat) (d : Nat)
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hSr : exitCarry S.reverse 0=1)
    (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedS : ∃ T, S=13::T) (hSeedA : ∃ T, A=7::T)
    (hd : d=5 ∨ d=7)
    (h20 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16])
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      10::P)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      ([7,12,12,9,d]++V)++[4]) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16]) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      10::P) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      ([7,12,12,9,d]++V)++[4]) ∧
    P.take 2=[7,3] ∧ A.take 3=[7,10,10] := by
  have hPA : P.length=A.length := by
    have he := congrArg List.length h22
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_cons] at he
    omega
  have hSA : S.length=A.length := by
    have he := congrArg List.length h20
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hP5 : 5≤P.length := by
    have he := congrArg List.length h24
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hA5 : 5≤A.length := by omega
  have hS5 : 5≤S.length := by omega
  have hP4len : (P.take 4).length=4 := List.length_take_of_le (by omega)
  have hA5len : (A.take 5).length=5 := List.length_take_of_le hA5
  have h20cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A.take 5++(A.drop 5++[16]) := by
    rw [h20,←List.append_assoc,List.take_append_drop]
  have h20cover := prefix_preimages_cover
    S [13] (A.take 5) (A.drop 5++[16]) 1 0 0 0
    (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8
    hS hGS (by decide) (by decide) (by decide) (by decide)
    (by rw [hA5len]; exact hS5) hSeedS h20cut
  have hsBound : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun a ha => hGS a (List.mem_reverse.mp ha))
  have hsCases : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0=1 := by omega
  have h20Possible : phase20ThirteenPossible (A.take 5)=true := by
    apply decide_eq_true
    rcases hsCases with h0 | h1
    · left
      intro he
      simpa only [hSr,h0,he,List.not_mem_nil] using h20cover
    · right
      intro he
      simpa only [hSr,h1,he,List.not_mem_nil] using h20cover
  have h22cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      (10::P.take 4)++P.drop 4 := by
    rw [h22,List.cons_append,List.take_append_drop]
  have h22len : (10::P.take 4).length≤A.length := by
    simp only [List.length_cons,hP4len]
    exact hA5
  have h22cover := prefix_preimages_cover
    A [7] (10::P.take 4) (P.drop 4) 0 1 0 1
    (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4
    hA hGA (by decide) (by decide) (by decide) (by decide)
    h22len hSeedA h22cut
  have haBound : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun a ha => hGA a (List.mem_reverse.mp ha))
  have haCases : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1=1 := by omega
  have h22Input : A.take 5∈
      (prefixPreimages (10::P.take 4) [7] 0 0 0 0 4)++
      (prefixPreimages (10::P.take 4) [7] 0 0 0 1 5) := by
    rcases haCases with h0 | h1
    · apply List.mem_append_left
      simpa only [hAr,h0,Nat.reduceAdd,List.length_cons,hP4len] using h22cover
    · apply List.mem_append_right
      simpa only [hAr,h1,Nat.reduceAdd,List.length_cons,hP4len] using h22cover
  have hMin4 : min (4:Nat) 5=4 := by decide
  have hFilter : A.take 5∈phase22SevenPreimages (P.take 5) := by
    apply List.mem_filter.mpr
    exact ⟨by simpa only [List.take_take,hMin4] using h22Input,h20Possible⟩
  have h24cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      [7,12,12,9,d]++(V++[4]) := by
    simpa only [List.append_assoc] using h24
  have h24cover := prefix_preimages_cover
    P [] [7,12,12,9,d] (V++[4]) 1 1 0 0
    (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2
    hP hGP (by decide) (by decide) (by decide) (by decide)
    hP5 ⟨P,by simp only [List.nil_append]⟩ h24cut
  have hpBound : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun a ha => hGP a (List.mem_reverse.mp ha))
  have hpCases : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0=1 := by omega
  have h24Input : P.take 5∈phase24FivePreimages d := by
    rcases hpCases with h0 | h1
    · apply List.mem_append_left
      simpa only [hPr,h0,Nat.reduceAdd,List.length_cons,List.length_nil] using h24cover
    · apply List.mem_append_right
      simpa only [hPr,h1,Nat.reduceAdd,List.length_cons,List.length_nil] using h24cover
  have hOuter := (List.all_eq_true.mp (high_seven_five_prefix_check d hd))
    (P.take 5) h24Input
  have hInner := (List.all_eq_true.mp hOuter) (A.take 5) hFilter
  have hCells : (P.take 5).take 2=[7,3] ∧
      (A.take 5).take 3=[7,10,10] := of_decide_eq_true hInner
  have hMin2 : min (2:Nat) 5=2 := by decide
  have hMin3 : min (3:Nat) 5=3 := by decide
  have hShort : P.take 2=[7,3] ∧ A.take 3=[7,10,10] := by
    simpa only [List.take_take,hMin2,hMin3] using hCells
  exact ⟨h20,h22,h24,hShort.1,hShort.2⟩

#print axioms high_seven_five_prefix_check
#print axioms complete_phase20_phase22_phase24_high_seven_prefixes
end PhaseTwentyTwentyFourHighSevenPrefix
end UniformCapLeftTailDynamics
