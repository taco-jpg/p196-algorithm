import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenHighSevenCoupledSevenBridge
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds

/-! A7 selects six complete seven-cell S prefixes. The finite statement uses
the two existing prefixPreimages summands and the conservative strong check.
The complete-map consumer keeps the SAME S and its arbitrary terminal suffix.
Saved diagnostic ddd0283e92f9f56ea427d3904fc21d4430983f72 is provenance only.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open TerminalSixteenReversePrefixBounds
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseSixteenEighteenHighSevenCoupledSevenBridge
open PhaseSixteenEighteenThirteenOneEightBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyHighSevenA7SourceCertificate

def aSevenSourcePreimages : List (List Nat) :=
  prefixPreimages [7,10,10,10,6,10,9] [13] 1 0 1 0 0 ++
    prefixPreimages [7,10,10,10,6,10,9] [13] 1 0 1 1 1

def aSevenSourceRows : List (List Nat) :=
  [[13,1,8,6,6,8,1],[13,1,8,6,6,8,5],
   [13,5,13,15,11,3,1],[13,5,13,15,11,3,5],
   [13,5,13,15,11,7,11],[13,5,13,15,15,13,5]]

theorem a_seven_source_kernel :
    (aSevenSourcePreimages.filter
      (fun S => terminal16StrongPrefixPossible S 3)).all
        (fun S => decide (S∈aSevenSourceRows))=true := by
  decide +kernel

theorem a_seven_source_of_membership (S : List Nat)
    (hMem : S∈aSevenSourcePreimages)
    (hKeep : terminal16StrongPrefixPossible S 3=true) :
    S∈aSevenSourceRows := by
  have hf : S∈aSevenSourcePreimages.filter
      (fun X => terminal16StrongPrefixPossible X 3) :=
    List.mem_filter.mpr ⟨hMem,hKeep⟩
  have ht : decide (S∈aSevenSourceRows)=true :=
    List.all_eq_true.mp a_seven_source_kernel S hf
  exact of_decide_eq_true ht

theorem complete_phase20_A7_source_rows
    (S A Y : List Nat)
    (hS : bounded S)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hSr : exitCarry S.reverse 0=1)
    (hSeed : ∃ T, S=[13]++T)
    (hA7 : A.take 7=[7,10,10,10,6,10,9])
    (hSY : bounded (S++Y))
    (hState : Terminal16State (S++Y) 3)
    (h20 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16]) :
    S.take 7∈aSevenSourceRows := by
  have hAcut : (A.take 7).length=7 := by
    rw [hA7]
  have hA7len : 7≤A.length := by
    simpa only [hAcut] using List.length_take_le' 7 A
  have h20len := congrArg List.length h20
  rw [padded_scan_length,
    PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20len
  simp only [List.length_append,List.length_cons,List.length_nil] at h20len
  have hS7 : 7≤S.length := by omega
  have h20cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A.take 7++(A.drop 7++[16]) := by
    rw [Nat.zero_add,h20,←List.append_assoc,List.take_append_drop]
  have hm := full_padded_prefix_mem S [13] (A.take 7) (A.drop 7++[16])
    1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
    (by rw [hAcut]; exact hS7) hSeed h20cut
  have hMem : S.take 7∈aSevenSourcePreimages := by
    change S.take (A.take 7).length∈
      (prefixPreimages (A.take 7) [13] 1 0 1 0 0 ++
        prefixPreimages (A.take 7) [13] 1 0 1 1 (0+1)) at hm
    simpa only [hAcut,hA7,aSevenSourcePreimages,Nat.reduceAdd] using hm
  have hJoin : S.take 7++(S.drop 7++Y)=S++Y := by
    rw [←List.append_assoc,List.take_append_drop]
  have hKeep : terminal16StrongPrefixPossible (S.take 7) 3=true :=
    terminal16_strong_prefix_possible_of_state
      (S.take 7) (S.drop 7++Y) 3
      (by simpa only [hJoin] using hSY)
      (by simpa only [hJoin] using hState)
  exact a_seven_source_of_membership (S.take 7) hMem hKeep


theorem complete_phase16_phase18_phase20_A7_impossible
    (B E S A Y : List Nat)
    (hB : bounded B) (hE : bounded E) (hS : bounded S)
    (hGB : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hGE : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hBr : exitCarry B.reverse 1=1)
    (hEr : exitCarry E.reverse 1=0)
    (hSr : exitCarry S.reverse 0=1)
    (hHeads : (E.headD 0=4 ∧ B.headD 0=10) ∨
      (E.headD 0=9 ∧ B.headD 0=12))
    (hSeed : ∃ T, S=[13]++T)
    (hBstate : Terminal16State B 4)
    (hEstate : Terminal16State (E++[13]) 3)
    (hSY : bounded (S++Y))
    (hSstate : Terminal16State (S++Y) 3)
    (hB7 : 7≤B.length)
    (hA7 : A.take 7=[7,10,10,10,6,10,9])
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      S++[4])
    (h20 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16]) : False := by
  have hRows := complete_phase20_A7_source_rows
    S A Y hS hGS hSr hSeed hA7 hSY hSstate h20
  have hEhead : E.headD 0=4 ∨ E.headD 0=9 := by
    rcases hHeads with h4 | h9
    · exact Or.inl h4.1
    · exact Or.inr h9.1
  have hLow (z : Nat)
      (hTake : S.take 7=[13,1,8,6,6,8,z]) : False := by
    have hWord : S=13::1::8::6::([6,8,z]++S.drop 7) := by
      simpa only [hTake,List.cons_append,List.nil_append]
        using (List.take_append_drop 7 S).symm
    exact phase16_phase18_thirteen_one_eight_low_impossible
      E ([6,8,z]++S.drop 7) 6 hE hGE hEhead hEstate
      (h18.trans (congrArg (fun X : List Nat => X++[4]) hWord))
      (by decide)
  have hCoupled
      (hSelected : S.take 7=[13,5,13,15,11,3,1] ∨
        S.take 7=[13,5,13,15,11,3,5] ∨
        S.take 7=[13,5,13,15,11,7,11] ∨
        S.take 7=[13,5,13,15,15,13,5]) : False := by
    have h18cut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (S.take 7++S.drop 7)++[4] := by
      simpa only [List.take_append_drop] using h18
    exact complete_phase16_phase18_coupled_seven_impossible
      B E (S.take 7) (S.drop 7) hB hE hGB hGE hBr hEr hHeads
      hBstate hEstate hB7 h16 h18cut hSelected
  simp only [aSevenSourceRows,List.mem_cons,List.not_mem_nil,or_false] at hRows
  rcases hRows with h1 | h5 | h31 | h35 | h711 | hExtra
  · exact hLow 1 h1
  · exact hLow 5 h5
  · exact hCoupled (Or.inl h31)
  · exact hCoupled (Or.inr (Or.inl h35))
  · exact hCoupled (Or.inr (Or.inr (Or.inl h711)))
  · exact hCoupled (Or.inr (Or.inr (Or.inr hExtra)))

#print axioms a_seven_source_kernel
#print axioms a_seven_source_of_membership
#print axioms complete_phase20_A7_source_rows
#print axioms complete_phase16_phase18_phase20_A7_impossible
end PhaseTwentyHighSevenA7SourceCertificate
end UniformCapLeftTailDynamics
