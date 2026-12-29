import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenPrefix

/-! Six-cell same-word strengthening for the phase23 head7 lane.
The two actual phase25 fifth/sixth alternatives with fifth5 share five
correlated source rows; the fifth7 alternative has five rows of its own.
Only the existing arbitrary-word cover is used. The finite certificate
is kernel reduction, without a native evaluator or a converse claim.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourHighSevenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourHighSevenSixCellRows

def highSevenSixRowsFive : List (List Nat × List Nat) := [
  ([7,3,3,6],[7,10,10,10,6]),
  ([7,3,3,6],[7,10,10,14,16]),
  ([7,3,7,11],[7,10,10,12,7]),
  ([7,3,7,11],[7,10,10,16,12]),
  ([7,3,7,11],[7,10,10,16,17])]

def highSevenSixRowsSeven : List (List Nat × List Nat) := [
  ([7,3,3,6],[7,10,10,10,6]),
  ([7,3,3,6],[7,10,10,14,12]),
  ([7,3,3,6],[7,10,10,14,16]),
  ([7,3,7,11],[7,10,10,12,7]),
  ([7,3,7,11],[7,10,10,16,12])]

def highSevenSixCorrelatedRows : Nat → List (List Nat × List Nat)
  | 5 => highSevenSixRowsFive
  | _ => highSevenSixRowsSeven

def phase22SevenSixPreimages (ps : List Nat) : List (List Nat) :=
  ((prefixPreimages (10::ps.take 5) [7] 0 0 0 0 4)++
    (prefixPreimages (10::ps.take 5) [7] 0 0 0 1 5)).filter
      phase20ThirteenPossible

def phase24SixPreimages (d e : Nat) : List (List Nat) :=
  (prefixPreimages [7,12,12,9,d,e] [] 1 0 0 0 1)++
    (prefixPreimages [7,12,12,9,d,e] [] 1 0 0 1 2)

theorem high_seven_six_prefix_check (d e : Nat)
    (hde : (d=5 ∧ e=2) ∨ (d=5 ∧ e=6) ∨ (d=7 ∧ e=7)) :
    (phase24SixPreimages d e).all (fun ps =>
      (phase22SevenSixPreimages ps).all (fun a =>
        decide ((ps.take 4,a.take 5)∈highSevenSixCorrelatedRows d)))=true := by
  rcases hde with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem complete_phase20_phase22_phase24_high_seven_six_cell_rows
    (S A P V : List Nat) (d e : Nat)
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hSr : exitCarry S.reverse 0=1)
    (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedS : ∃ T, S=13::T) (hSeedA : ∃ T, A=7::T)
    (hde : (d=5 ∧ e=2) ∨ (d=5 ∧ e=6) ∨ (d=7 ∧ e=7))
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
      ([7,12,12,9,d,e]++V)++[4]) :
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
      ([7,12,12,9,d,e]++V)++[4]) ∧
    (P.take 4,A.take 5)∈highSevenSixCorrelatedRows d := by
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
  have hP6 : 6≤P.length := by
    have he := congrArg List.length h24
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hA6 : 6≤A.length := by omega
  have hS6 : 6≤S.length := by omega
  have hP5len : (P.take 5).length=5 := List.length_take_of_le (by omega)
  have hA6len : (A.take 6).length=6 := List.length_take_of_le hA6
  have h20cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A.take 6++(A.drop 6++[16]) := by
    rw [h20,←List.append_assoc,List.take_append_drop]
  have h20cover := prefix_preimages_cover
    S [13] (A.take 6) (A.drop 6++[16]) 1 0 0 0
    (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8
    hS hGS (by decide) (by decide) (by decide) (by decide)
    (by rw [hA6len]; exact hS6) hSeedS h20cut
  have hsBound : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun a ha => hGS a (List.mem_reverse.mp ha))
  have hsCases : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0=1 := by omega
  have h20Possible : phase20ThirteenPossible (A.take 6)=true := by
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
      (10::P.take 5)++P.drop 5 := by
    rw [h22,List.cons_append,List.take_append_drop]
  have h22len : (10::P.take 5).length≤A.length := by
    simp only [List.length_cons,hP5len]
    exact hA6
  have h22cover := prefix_preimages_cover
    A [7] (10::P.take 5) (P.drop 5) 0 1 0 1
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
  have h22Input : A.take 6∈
      (prefixPreimages (10::P.take 5) [7] 0 0 0 0 4)++
      (prefixPreimages (10::P.take 5) [7] 0 0 0 1 5) := by
    rcases haCases with h0 | h1
    · apply List.mem_append_left
      simpa only [hAr,h0,Nat.reduceAdd,List.length_cons,hP5len] using h22cover
    · apply List.mem_append_right
      simpa only [hAr,h1,Nat.reduceAdd,List.length_cons,hP5len] using h22cover
  have hMin5 : min (5:Nat) 6=5 := by decide
  have hFilter : A.take 6∈phase22SevenSixPreimages (P.take 6) := by
    apply List.mem_filter.mpr
    exact ⟨by simpa only [List.take_take,hMin5] using h22Input,h20Possible⟩
  have h24cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      [7,12,12,9,d,e]++(V++[4]) := by
    simpa only [List.append_assoc] using h24
  have h24cover := prefix_preimages_cover
    P [] [7,12,12,9,d,e] (V++[4]) 1 1 0 0
    (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2
    hP hGP (by decide) (by decide) (by decide) (by decide)
    hP6 ⟨P,by simp only [List.nil_append]⟩ h24cut
  have hpBound : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun a ha => hGP a (List.mem_reverse.mp ha))
  have hpCases : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0=1 := by omega
  have h24Input : P.take 6∈phase24SixPreimages d e := by
    rcases hpCases with h0 | h1
    · apply List.mem_append_left
      simpa only [hPr,h0,Nat.reduceAdd,List.length_cons,List.length_nil] using h24cover
    · apply List.mem_append_right
      simpa only [hPr,h1,Nat.reduceAdd,List.length_cons,List.length_nil] using h24cover
  have hOuter := (List.all_eq_true.mp (high_seven_six_prefix_check d e hde))
    (P.take 6) h24Input
  have hInner := (List.all_eq_true.mp hOuter) (A.take 6) hFilter
  have hCells :
      ((P.take 6).take 4,(A.take 6).take 5)∈highSevenSixCorrelatedRows d :=
    of_decide_eq_true hInner
  have hMin4 : min (4:Nat) 6=4 := by decide
  have hShort : (P.take 4,A.take 5)∈highSevenSixCorrelatedRows d := by
    simpa only [List.take_take,hMin4,hMin5] using hCells
  exact ⟨h20,h22,h24,hShort⟩

#print axioms high_seven_six_prefix_check
#print axioms complete_phase20_phase22_phase24_high_seven_six_cell_rows
end PhaseTwentyTwentyFourHighSevenSixCellRows
end UniformCapLeftTailDynamics
