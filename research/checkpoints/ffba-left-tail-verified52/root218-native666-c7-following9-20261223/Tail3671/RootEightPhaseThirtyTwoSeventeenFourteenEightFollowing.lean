import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenNineFollowingUpper
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction

/-! Complete phase32 continuation after10,18,17,14,8.
The five normal cells retain the original source word and true forward inlet.
The excess12 reverse-port restriction reuses accepted zero-scan obstruction;
no new induction or finite census is introduced. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyNinePrefixFilters
open PhaseThirtyTwoSeventeenNineFollowingUpper
open PhaseThirtyEightZeroScanReverseObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoSeventeenFourteenEightFollowing

theorem phase32_normal_excess_reverse_one_impossible
    (L C : List Nat) (u i b : Nat)
    (hL : bounded L) (hC : bounded C) (hi : i≤1)
    (hState : (u+exitCarry L.reverse 0)%10+i=b+exitCarry L.reverse 0)
    (hCr : exitCarry C.reverse 1=1)
    (hMap : phase32AfterSecond L u i=((b+10)::C)++[16]) : False := by
  have hTailNe : C++[16]≠[] := by
    intro hn
    have hLen := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hLen
    omega
  have hScan : phase38Scan L i ((u+exitCarry L.reverse 0)%10)=
      (b+10)::(C++[16]) := by
    change phase32AfterSecond L u i=(b+10)::(C++[16])
    simpa only [List.cons_append] using hMap
  obtain ⟨A,hA,hAr,hWord⟩ := o17_scan_excess_ten_step L (C++[16]) i
    ((u+exitCarry L.reverse 0)%10) b hL hi hTailNe hState hScan
  have hImage : bounded (C++[16]) := by
    intro x hx
    rcases List.mem_append.mp hx with hLeft | hRight
    · exact hC x hLeft
    · have hx16 : x=16 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hRight
      subst x
      decide
  have hImageR : exitCarry (C++[16]).reverse 1=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCr
  have hBound : bounded (phase38Scan A 0 0) := by
    simpa only [←hWord] using hImage
  have hReverse : exitCarry (phase38Scan A 0 0).reverse 1=1 := by
    simpa only [←hWord] using hImageR
  exact phase38_zero_scan_reverse_one_impossible A hA hBound hAr hReverse

theorem phase32_ten_eighteen_seventeen_fourteen_eight_state
    (L E : List Nat) (u i : Nat) (hL : bounded L)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hMap : phase32AfterSecond L u i=(10::18::17::14::8::E)++[16]) :
    phase32AfterSecond L u i=(10::18::17::14::8::E)++[16] ∧
      ∃ (a0 a1 a2 a3 a4 : Nat) (R : List Nat) (j : Nat),
        L=a0::a1::a2::a3::a4::R ∧ bounded R ∧ j≤1 ∧
        j=(a4+(a3+(a2+(a1+(a0+i)/10)/10)/10)/10)/10 ∧
        phase32AfterSecond R a4 j=E++[16] ∧
        (a4+exitCarry R.reverse 0)%10+j=2+exitCarry R.reverse 0 := by
  refine ⟨hMap,?_⟩
  have hi : i≤1 := by
    rcases hui with ⟨hu,hi⟩ | ⟨hu,hi⟩ <;> omega
  have hrL : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hState1 : (u+exitCarry L.reverse 0)%10+i=1+exitCarry L.reverse 0 := by
    rcases hui with ⟨hu,hi⟩ | ⟨hu,hi⟩ <;> omega
  obtain ⟨hKeep0,a0,A0,hLword,hA0,ha0,hi0,hCut0,hState0⟩ :=
    phase32_normal_complete_step L (18::17::14::8::E) u i 1 10
      hL hi hState1 (by decide) (by decide) hMap
  let j0 := (a0+i)/10
  have hS0 : (a0+exitCarry A0.reverse 0)%10+j0=9+exitCarry A0.reverse 0 := by
    simpa only [Nat.reduceSub] using hState0
  obtain ⟨hKeep1,a1,A1,hA0word,hA1,ha1,hi1,hCut1,hState1'⟩ :=
    phase32_normal_complete_step A0 (17::14::8::E) a0 j0 9 18
      hA0 hi0 hS0 (by decide) (by decide) hCut0
  let j1 := (a1+j0)/10
  have hS1 : (a1+exitCarry A1.reverse 0)%10+j1=9+exitCarry A1.reverse 0 := by
    simpa only [Nat.reduceSub] using hState1'
  obtain ⟨hKeep2,a2,A2,hA1word,hA2,ha2,hi2,hCut2,hState2⟩ :=
    phase32_normal_complete_step A1 (14::8::E) a1 j1 9 17
      hA1 hi1 hS1 (by decide) (by decide) hCut1
  let j2 := (a2+j1)/10
  have hS2 : (a2+exitCarry A2.reverse 0)%10+j2=8+exitCarry A2.reverse 0 := by
    simpa only [Nat.reduceSub] using hState2
  obtain ⟨hKeep3,a3,A3,hA2word,hA3,ha3,hi3,hCut3,hState3⟩ :=
    phase32_normal_complete_step A2 (8::E) a2 j2 8 14
      hA2 hi2 hS2 (by decide) (by decide) hCut2
  let j3 := (a3+j2)/10
  have hS3 : (a3+exitCarry A3.reverse 0)%10+j3=6+exitCarry A3.reverse 0 := by
    simpa only [Nat.reduceSub] using hState3
  obtain ⟨hKeep4,a4,R,hA3word,hR,ha4,hi4,hCut4,hState4⟩ :=
    phase32_normal_complete_step A3 E a3 j3 6 8
      hA3 hi3 hS3 (by decide) (by decide) hCut3
  let j4 := (a4+j3)/10
  have hS4 : (a4+exitCarry R.reverse 0)%10+j4=2+exitCarry R.reverse 0 := by
    simpa only [Nat.reduceSub] using hState4
  have hWord : L=a0::a1::a2::a3::a4::R := by
    simpa only [hA0word,hA1word,hA2word,hA3word] using hLword
  exact ⟨a0,a1,a2,a3,a4,R,j4,hWord,hR,hi4,rfl,hCut4,hS4⟩

theorem phase32_ten_eighteen_seventeen_fourteen_eight_upper
    (L E : List Nat) (u i : Nat) (hL : bounded L)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hMap : phase32AfterSecond L u i=(10::18::17::14::8::E)++[16]) :
    phase32AfterSecond L u i=(10::18::17::14::8::E)++[16] ∧
      E≠[] ∧ E.headD 0≤12 := by
  obtain ⟨hKeep,a0,a1,a2,a3,a4,R,j,hWord,hR,hj,hjword,hCut,hState⟩ :=
    phase32_ten_eighteen_seventeen_fourteen_eight_state L E u i hL hui hMap
  have hUpper := seventeen_nine32_scan_upper R j
    ((a4+exitCarry R.reverse 0)%10) 2 hR hState
  change (phase32AfterSecond R a4 j).headD 0≤2+10 at hUpper
  rw [hCut] at hUpper
  have hEne : E≠[] := by
    intro hn
    have hBad : (16:Nat)≤12 := by
      simpa only [hn,List.nil_append,List.headD_cons,Nat.reduceAdd] using hUpper
    omega
  refine ⟨hMap,hEne,?_⟩
  cases E with
  | nil => exact False.elim (hEne rfl)
  | cons e F =>
    simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper

theorem phase32_ten_eighteen_seventeen_fourteen_eight_twelve_reverse_one_impossible
    (L F : List Nat) (u i : Nat) (hL : bounded L) (hF : bounded F)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hFr : exitCarry F.reverse 1=1)
    (hMap : phase32AfterSecond L u i=(10::18::17::14::8::12::F)++[16]) :
    False := by
  obtain ⟨hKeep,a0,a1,a2,a3,a4,R,j,hWord,hR,hj,hjword,hCut,hState⟩ :=
    phase32_ten_eighteen_seventeen_fourteen_eight_state L (12::F) u i hL hui hMap
  apply phase32_normal_excess_reverse_one_impossible R F a4 j 2 hR hF hj hState hFr
  simpa only [Nat.reduceAdd] using hCut

theorem phase32_ten_eighteen_seventeen_fourteen_eight_actual_bounds
    (L E : List Nat) (u i : Nat) (hL : bounded L) (hE : bounded E)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hEr : exitCarry E.reverse 1=1)
    (hMap : phase32AfterSecond L u i=(10::18::17::14::8::E)++[16]) :
    phase32AfterSecond L u i=(10::18::17::14::8::E)++[16] ∧
      E≠[] ∧ 9≤E.headD 0 ∧ E.headD 0≤12 ∧
      (E.headD 0=12 → exitCarry E.tail.reverse 1=0) := by
  have hUpper := phase32_ten_eighteen_seventeen_fourteen_eight_upper L E u i hL hui hMap
  refine ⟨hMap,hUpper.2.1,?_,hUpper.2.2,?_⟩
  · cases E with
    | nil => exact False.elim (hUpper.2.1 rfl)
    | cons e F =>
      have hF : bounded F := fun x hx => hE x (List.mem_cons_of_mem e hx)
      have hr : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
        (fun x hx => hF x (List.mem_reverse.mp hx))
      have hHead : (e+exitCarry F.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hEr
      change 9≤e
      omega
  · intro hTwelve
    cases E with
    | nil => exact False.elim (hUpper.2.1 rfl)
    | cons e F =>
      have he12 : e=12 := by simpa only [List.headD_cons] using hTwelve
      have hF : bounded F := fun x hx => hE x (List.mem_cons_of_mem e hx)
      have hr : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
        (fun x hx => hF x (List.mem_reverse.mp hx))
      change exitCarry F.reverse 1=0
      by_cases hz : exitCarry F.reverse 1=0
      · exact hz
      · have ho : exitCarry F.reverse 1=1 := by omega
        have hMap12 : phase32AfterSecond L u i=(10::18::17::14::8::12::F)++[16] := by
          simpa only [he12] using hMap
        exact False.elim
          (phase32_ten_eighteen_seventeen_fourteen_eight_twelve_reverse_one_impossible
            L F u i hL hF hui ho hMap12)

#print axioms phase32_normal_excess_reverse_one_impossible
#print axioms phase32_ten_eighteen_seventeen_fourteen_eight_state
#print axioms phase32_ten_eighteen_seventeen_fourteen_eight_upper
#print axioms phase32_ten_eighteen_seventeen_fourteen_eight_twelve_reverse_one_impossible
#print axioms phase32_ten_eighteen_seventeen_fourteen_eight_actual_bounds

end PhaseThirtyTwoSeventeenFourteenEightFollowing
end UniformCapLeftTailDynamics
