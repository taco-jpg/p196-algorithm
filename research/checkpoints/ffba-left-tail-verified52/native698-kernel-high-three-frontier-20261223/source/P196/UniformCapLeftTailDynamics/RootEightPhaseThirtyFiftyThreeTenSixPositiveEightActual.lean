import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFortyNineTenSixPositiveEightActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyThreeSevenEightSources

/-! The complete physical phase50/52 maps force both carries on the SAME
second-eight suffix. The full positive-eight parent remains first.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortySixFiftyComplete PhaseFiftyOneFiftyThreeComplete
open PhaseFortyThreeSevenLaterSources PhaseFortyNineFiftyTwoHeadRows
open PhaseThirtyThirtyEightTenSixCarryCoupling
open PhaseThirtyFortyNineTenSixPositiveEightActual
open PhaseFortyNineFiftyThreeSevenEightSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyFiftyThreeTenSixPositiveEightActual

abbrev PositiveEightTrace (Q : Nat → List Nat) (R : List Nat) : Prop :=
    PositiveEightNineTrace Q R ∧ AcceptedSevenNineExclusionTrace Q ∧
    ∃ k A a M V Y1 H1,
      k≤1 ∧ bounded A ∧ a=exitCarry A.reverse 1 ∧ a≤1 ∧
      Q 45=8::9::5::(12+k)::A ∧ M=aligned A 1 1 ∧ bounded M ∧
      V=paddedScan M 0 1 (4+2*k+a+exitCarry M.reverse 1) 4 ∧ bounded V ∧
      Q 47=16::11::(6+2*k+a)::V ∧
      exitCarry ((6+2*k+a)::V).reverse 1=0 ∧
      Y1=aligned ((6+2*k+a)::V) 1 1 ∧ bounded Y1 ∧
      Q 48=14::3::Y1 ∧ exitCarry (3::Y1).reverse 0=0 ∧
      Q 49=7::8::H1 ∧ bounded H1 ∧ exitCarry (8::H1).reverse 0=0 ∧
      H1++[4]=paddedScan Y1 0 0 (3+exitCarry Y1.reverse 0) 2

private theorem two_before_terminal
    (A B : List Nat) (a b z : Nat) (haz : a≠z) (hbz : b≠z)
    (hmap : A++[z]=a::b::B) :
    ∃ T : List Nat, A=a::b::T ∧ T++[z]=B := by
  have hhead : (A++[z]).headD 0=a := by
    simpa only [List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hmap
  have hFirst : ∃ C : List Nat, A=a::C := head_before_terminal A a z hhead haz
  obtain ⟨C,hA⟩ := hFirst
  have hCmap : C++[z]=b::B := by
    have he := hmap
    rw [hA] at he
    exact (List.cons.inj (by simpa only [List.cons_append] using he)).2
  have hheadC : (C++[z]).headD 0=b := by
    simpa only [List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hCmap
  have hSecond : ∃ T : List Nat, C=b::T := head_before_terminal C b z hheadC hbz
  obtain ⟨T,hC⟩ := hSecond
  have hTail : T++[z]=B := by
    have he := hCmap
    rw [hC] at he
    exact (List.cons.inj (by simpa only [List.cons_append] using he)).2
  refine ⟨T,?_,hTail⟩
  rw [hA,hC]

theorem returning_ten_six_positive_eight_coupled_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    PositiveEightTrace Q R ∧
    ∃ Y H N E M s F,
      bounded Y ∧ bounded H ∧ Q 48=14::3::Y ∧ Q 49=7::8::H ∧
      H++[4]=paddedScan Y 0 0 (3+exitCarry Y.reverse 0) 2 ∧
      exitCarry H.reverse 0=1 ∧
      N=aligned H 0 0 ∧ bounded N ∧ Q 50=15::17::N ∧
      bounded E ∧ Q 51=7::14::E ∧ exitCarry E.reverse 1=1 ∧
      E++[16]=paddedScan N 1 0 (7+exitCarry N.reverse 0) 8 ∧
      M=aligned E 1 1 ∧ bounded M ∧ Q 52=15::9::M ∧
      s=exitCarry M.reverse 1 ∧ s≤1 ∧ bounded F ∧ Q 53=9::(5+s)::F ∧
      F++[10]=paddedScan M 1 1 ((9+s)%10) 4 ∧
      exitCarry ((5+s)::F).reverse 1=0 := by
  have hParent : PositiveEightTrace Q R :=
    returning_ten_six_positive_eight_words Q h R h29
  have hSaved := hParent
  have hSeven : SevenContinuationTrace Q := hParent.1.2.1
  rcases hParent.2.2 with
    ⟨k,A,a,M0,V,Y,H,hk,hA,hadef,ha,h45,hM0def,hM0,hVdef,hV,h47,
      hReverse,hYdef,hY,h48,hYr,h49,hH,hHr,hHmap⟩
  rcases hSeven with
    ⟨hHead,hSix,hRows,h50Trace,h47Trace,h51Trace,h49Trace,hActual⟩
  rcases h49Trace.1 with
    ⟨hb49,hb50,hb51,h49f,h49r,h50word,h50map,hExactWords⟩
  rcases h51Trace with
    ⟨hEdges,hb51Again,hb52,hb53,h51f,h51r,h52word,h52map,
      h53map,h53r,h51rows,hSuffix⟩
  rcases hSuffix with ⟨S,h53word,hS,hSne,hSr,h54word⟩
  let r := exitCarry H.reverse 0
  have hr : r≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  let N := aligned H 0 0
  have h50 : Q 50=15::(16+r)::N := by
    rw [h49] at h50word
    exact h50word.trans (phase49_seven_eight_aligned_prefix H hH)
  have hN : bounded N := by
    intro x hx
    apply hb50 x
    rw [h50]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have h51cut : Q 51++[16]=7::(13+r)::
      paddedScan N 1 0 (6+r+exitCarry N.reverse 0) 8 := by
    rw [h50] at h50map
    exact h50map.symm.trans (phase50_seven_eight_scan_prefix N r hN hr)
  have hSecondNe : 13+r≠16 :=
    Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hr 13) (by decide : 13+1<16))
  have hSplit : ∃ E : List Nat, Q 51=7::(13+r)::E ∧
      E++[16]=paddedScan N 1 0 (6+r+exitCarry N.reverse 0) 8 :=
    two_before_terminal (Q 51)
      (paddedScan N 1 0 (6+r+exitCarry N.reverse 0) 8)
      7 (13+r) 16 (by decide) hSecondNe h51cut
  obtain ⟨E,h51,hEmap⟩ := hSplit
  have hE : bounded E := by
    intro x hx
    apply hb51 x
    rw [h51]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  let z := exitCarry E.reverse 1
  have hz : z≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  let M := aligned E 1 1
  have h52 : Q 52=15::(6+2*r+z)::M := by
    rw [h51] at h52word
    exact h52word.trans (phase51_seven_high_aligned_prefix E r hE hr)
  have hM : bounded M := by
    intro x hx
    apply hb52 x
    rw [h52]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have h52cut : phase52Prefix (15::(6+2*r+z)::M)=(9::S)++[10] := by
    simpa only [h52,h53word] using h52map
  have hForced : r=1 ∧ z=1 ∧ ∃ s F,
      s=exitCarry M.reverse 1 ∧ s≤1 ∧ S=(5+s)::F ∧ bounded F ∧
      F++[10]=paddedScan M 1 1 ((9+s)%10) 4 ∧
      exitCarry ((5+s)::F).reverse 1=0 :=
    phase52_seven_eight_carry_forced M S r z hM hS hr hz h52cut hSr
  rcases hForced with ⟨hrOne,hzOne,s,F,hsdef,hs,hSshape,hF,hFmap,hFReverse⟩
  have hHcarry : exitCarry H.reverse 0=1 := hrOne
  have hEcarry : exitCarry E.reverse 1=1 := hzOne
  have h50new : Q 50=15::17::N := by
    simpa only [hrOne,Nat.reduceAdd] using h50
  have h51new : Q 51=7::14::E := by
    simpa only [hrOne,Nat.reduceAdd] using h51
  have hEmapNew : E++[16]=paddedScan N 1 0 (7+exitCarry N.reverse 0) 8 := by
    simpa only [hrOne,Nat.reduceAdd] using hEmap
  have h52new : Q 52=15::9::M := by
    simpa only [hrOne,hzOne,Nat.reduceMul,Nat.reduceAdd] using h52
  have h53new : Q 53=9::(5+s)::F := by
    rw [h53word,hSshape]
  exact ⟨hSaved,Y,H,N,E,M,s,F,hY,hH,h48,h49,hHmap,hHcarry,rfl,hN,h50new,
    hE,h51new,hEcarry,hEmapNew,rfl,hM,h52new,hsdef,hs,hF,h53new,hFmap,hFReverse⟩

#print axioms two_before_terminal
#print axioms returning_ten_six_positive_eight_coupled_words
end PhaseThirtyFiftyThreeTenSixPositiveEightActual
end UniformCapLeftTailDynamics
