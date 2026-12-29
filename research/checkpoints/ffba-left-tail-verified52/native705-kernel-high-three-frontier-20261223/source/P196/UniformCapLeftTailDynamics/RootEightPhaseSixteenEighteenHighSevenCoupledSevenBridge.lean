import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourHighSevenCoupledSevenCertificate
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourBadSevenActualExclusion

/-! Exact same-B/E full maps supply the two coupled finite memberships.
Each actual seven-cell prefix keeps its own arbitrary remaining suffix.
Both terminal states and both complete padded maps are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open TerminalSixteenReversePrefixBounds
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseSixteenTwentyFourHighSevenCoupledSevenCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenEighteenHighSevenCoupledSevenBridge

private theorem positive_head_seed (X : List Nat) (a : Nat)
    (ha : 0<a) (hhead : X.headD 0=a) :
    ∃ T, X=[a]++T := by
  cases X with
  | nil =>
    have hz : (0:Nat)=a := by
      simpa only [List.headD_nil] using hhead
    omega
  | cons x T =>
    have hx : x=a := by
      simpa only [List.headD_cons] using hhead
    subst x
    exact ⟨T,rfl⟩

theorem complete_phase16_phase18_coupled_seven_impossible
    (B E S7 R : List Nat)
    (hB : bounded B) (hE : bounded E)
    (hGB : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hGE : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hBr : exitCarry B.reverse 1=1)
    (hEr : exitCarry E.reverse 1=0)
    (hHeads : (E.headD 0=4 ∧ B.headD 0=10) ∨
      (E.headD 0=9 ∧ B.headD 0=12))
    (hBstate : Terminal16State B 4)
    (hEstate : Terminal16State (E++[13]) 3)
    (hB7 : 7≤B.length)
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      (S7++R)++[4])
    (hSelected : S7=[13,5,13,15,11,3,1] ∨
      S7=[13,5,13,15,11,3,5] ∨ S7=[13,5,13,15,11,7,11] ∨
      S7=[13,5,13,15,15,13,5]) : False := by
  have hSlen : S7.length=7 := by
    rcases hSelected with h1 | h5 | h11 | hExtra
    · rw [h1]
    · rw [h5]
    · rw [h11]
    · rw [hExtra]
  have h16len := congrArg List.length h16
  rw [padded_scan_length,
    PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h16len
  have hE7 : 7≤E.length := by omega
  have hEtake : (E.take 7).length=7 := List.length_take_of_le hE7
  have hEhead : (E.take 7).headD 0=E.headD 0 := by
    cases E <;> rfl
  have h16prefix : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      E.take 7++E.drop 7 :=
    h16.trans (List.take_append_drop 7 E).symm
  have h18prefix : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      S7++(R++[4]) := by
    simpa only [List.append_assoc] using h18
  have hEcover (seed : List Nat) (hSeed : ∃ T, E=seed++T) :
      E.take 7∈(prefixPreimages S7 seed 1 0 0 0 3 ++
        prefixPreimages S7 seed 1 0 0 1 4) := by
    have hm := full_padded_prefix_mem E seed S7 (R++[4])
      1 1 0 0 3 2 hE hGE (by decide) (by decide) (by decide) hEr
      (by rw [hSlen]; exact hE7) hSeed h18prefix
    change E.take S7.length∈(prefixPreimages S7 seed 1 0 0 0 3 ++
      prefixPreimages S7 seed 1 0 0 1 (3+1)) at hm
    simpa only [hSlen,Nat.reduceAdd] using hm
  have hBcover (seed : List Nat) (hSeed : ∃ T, B=seed++T) :
      B.take 7∈(prefixPreimages (E.take 7) seed 1 0 1 0 3 ++
        prefixPreimages (E.take 7) seed 1 0 1 1 4) := by
    have hm := full_padded_prefix_mem B seed (E.take 7) (E.drop 7)
      1 1 1 1 3 4 hB hGB (by decide) (by decide) (by decide) hBr
      (by rw [hEtake]; exact hB7) hSeed h16prefix
    change B.take (E.take 7).length∈
      (prefixPreimages (E.take 7) seed 1 0 1 0 3 ++
        prefixPreimages (E.take 7) seed 1 0 1 1 (3+1)) at hm
    simpa only [hEtake,Nat.reduceAdd] using hm
  have hMembers : E.take 7∈coupledEPreimages S7 ∧
      B.take 7∈coupledBPreimages (E.take 7) := by
    rcases hHeads with h4 | h9
    · have he := hEcover [4] (positive_head_seed E 4 (by decide) h4.1)
      have hb := hBcover [10] (positive_head_seed B 10 (by decide) h4.2)
      have hYes : (E.take 7).headD 0=4 := hEhead.trans h4.1
      refine ⟨List.mem_append_left _ he,?_⟩
      simpa only [coupledBPreimages,if_pos hYes] using hb
    · have he := hEcover [9] (positive_head_seed E 9 (by decide) h9.1)
      have hb := hBcover [12] (positive_head_seed B 12 (by decide) h9.2)
      have hNo : (E.take 7).headD 0≠4 := by
        rw [hEhead,h9.1]
        decide
      refine ⟨List.mem_append_right _ he,?_⟩
      simpa only [coupledBPreimages,if_neg hNo] using hb
  have hEpad : bounded (E++[13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hE x hx
    · have heq : x=13 := List.mem_singleton.mp hx
      rw [heq]
      decide
  have hEjoin : E.take 7++(E.drop 7++[13])=E++[13] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hEkeep : terminal16StrongPrefixPossible (E.take 7) 3=true :=
    terminal16_strong_prefix_possible_of_state
      (E.take 7) (E.drop 7++[13]) 3
      (by simpa only [hEjoin] using hEpad)
      (by simpa only [hEjoin] using hEstate)
  have hBkeep : terminal16StrongPrefixPossible (B.take 7) 4=true :=
    terminal16_strong_prefix_possible_of_state (B.take 7) (B.drop 7) 4
      (by simpa only [List.take_append_drop] using hB)
      (by simpa only [List.take_append_drop] using hBstate)
  have hReject := coupled_seven_membership_rejected
    S7 (E.take 7) (B.take 7) hSelected hMembers.1 hEkeep hMembers.2
  exact (by decide : (false : Bool)≠true) (hReject.symm.trans hBkeep)

#print axioms positive_head_seed
#print axioms complete_phase16_phase18_coupled_seven_impossible
end PhaseSixteenEighteenHighSevenCoupledSevenBridge
end UniformCapLeftTailDynamics
