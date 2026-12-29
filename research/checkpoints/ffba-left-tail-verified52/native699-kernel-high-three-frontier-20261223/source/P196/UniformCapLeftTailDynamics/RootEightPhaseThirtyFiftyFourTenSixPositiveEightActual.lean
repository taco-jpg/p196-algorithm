import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiftyThreeTenSixPositiveEightActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenNineLateSources

/-! The zero carry in the SAME phase52 residual forces a positive
reverse port on its phase53 suffix. The complete physical phase54 word
then has head11,12,or13. The full coupled parent remains first.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources PhaseFiftyOneFiftyThreeComplete
open PhaseThirtyFortyNineTenSixPositiveEightActual
open PhaseThirtyFiftyThreeTenSixPositiveEightActual
open PhaseTwentyTwoSeventeenNineLateSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyFiftyFourTenSixPositiveEightActual

abbrev PositiveEightCoupledTrace (Q : Nat → List Nat) (R : List Nat) : Prop :=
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
      exitCarry ((5+s)::F).reverse 1=0

private theorem bounded_bit_nonzero (f : Nat) (hf : f≤1) (hn : f≠0) : f=1 := by
  omega

theorem phase52_zero_source_target_reverse_one
    (M F : List Nat) (hF : bounded F)
    (hMr : exitCarry M.reverse 1=0)
    (hmap : F++[10]=paddedScan M 1 1 9 4) :
    exitCarry F.reverse 1=1 := by
  have hf : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hn : exitCarry F.reverse 1≠0 := by
    intro hzero
    have he := congrArg (fun X : List Nat => exitCarry X.reverse 1) hmap
    have hExit : exitCarry F.reverse 1=
        exitCarry (paddedScan M 1 1 9 4).reverse 1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using he
    exact padded_one_nine_reflected_one_reverse_zero_impossible M hMr
      (hExit.symm.trans hzero)
  exact bounded_bit_nonzero (exitCarry F.reverse 1) hf hn

theorem phase53_five_six_aligned_suffix
    (F : List Nat) (s : Nat) (hF : bounded F) (hs : s≤1) :
    aligned ((5+s)::F) 0 1++[1+exitCarry ((5+s)::F) 0]=
      (10+2*s+exitCarry F.reverse 1)::
        (aligned F 0 1++[1+exitCarry F 0]) := by
  have hf : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hq : (5+s)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+s)%10=5+s := Nat.mod_eq_of_lt (by omega)
  have hmr : (5+s+exitCarry F.reverse 1)%10=5+s+exitCarry F.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hadd : (5+s)+(5+s+exitCarry F.reverse 1)=10+2*s+exitCarry F.reverse 1 := by omega
  simp only [aligned_cons,exitCarry,Nat.add_zero,hq,hm,hmr,hadd,List.cons_append]

private theorem five_six_head_choices
    (s f : Nat) (hs : s≤1) (hf : f≤1) (hzero : s=0 → f=1) :
    10+2*s+f=11 ∨ 10+2*s+f=12 ∨ 10+2*s+f=13 := by
  by_cases hz : s=0
  · have hfOne := hzero hz
    omega
  · omega

theorem returning_ten_six_positive_eight_phase54_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    PositiveEightCoupledTrace Q R ∧
    ∃ M s F f,
      bounded M ∧ bounded F ∧ s=exitCarry M.reverse 1 ∧ s≤1 ∧
      f=exitCarry F.reverse 1 ∧ f≤1 ∧ Q 53=9::(5+s)::F ∧
      F++[10]=paddedScan M 1 1 ((9+s)%10) 4 ∧
      Q 54=(10+2*s+f)::(aligned F 0 1++[1+exitCarry F 0]) ∧
      (s=0 → f=1) ∧
      ((Q 54).headD 0=11 ∨ (Q 54).headD 0=12 ∨ (Q 54).headD 0=13) := by
  have hParent : PositiveEightCoupledTrace Q R :=
    returning_ten_six_positive_eight_coupled_words Q h R h29
  have hSaved := hParent
  have hSeven : SevenContinuationTrace Q := hParent.1.1.2.1
  rcases hSeven with
    ⟨hHead,hSix,hRows,h50Trace,h47Trace,h51Trace,h49Trace,hActual⟩
  rcases h51Trace with
    ⟨hEdges,hb51,hb52,hb53,h51f,h51r,h52word,h52map,
      h53map,h53r,h51rows,hSuffix⟩
  rcases hSuffix with ⟨S,h53word,hS,hSne,hSr,h54word⟩
  rcases hParent.2 with
    ⟨Y,H,N,E,M,s,F,hY,hH,h48,h49,hHmap,hHr,hNdef,hN,h50,hE,h51,hEr,
      hEmap,hMdef,hM,h52,hsdef,hs,hF,h53,hFmap,hSreverse⟩
  have hSsame : S=(5+s)::F := (List.cons.inj (h53word.symm.trans h53)).2
  let f := exitCarry F.reverse 1
  have hf : f≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hZero : s=0 → f=1 := by
    intro hz
    have hMrZero : exitCarry M.reverse 1=0 := hsdef.symm.trans hz
    have hMapZero : F++[10]=paddedScan M 1 1 9 4 := by
      simpa only [hz,Nat.add_zero,Nat.reduceMod] using hFmap
    exact phase52_zero_source_target_reverse_one M F hF hMrZero hMapZero
  have h54 : Q 54=(10+2*s+f)::(aligned F 0 1++[1+exitCarry F 0]) := by
    rw [hSsame] at h54word
    exact h54word.trans (phase53_five_six_aligned_suffix F s hF hs)
  have hHeads : (Q 54).headD 0=11 ∨ (Q 54).headD 0=12 ∨ (Q 54).headD 0=13 := by
    have hc : 10+2*s+f=11 ∨ 10+2*s+f=12 ∨ 10+2*s+f=13 :=
      five_six_head_choices s f hs hf hZero
    simpa only [h54,List.headD_cons] using hc
  exact ⟨hSaved,M,s,F,f,hM,hF,hsdef,hs,rfl,hf,h53,hFmap,h54,hZero,hHeads⟩

#print axioms bounded_bit_nonzero
#print axioms phase52_zero_source_target_reverse_one
#print axioms phase53_five_six_aligned_suffix
#print axioms five_six_head_choices
#print axioms returning_ten_six_positive_eight_phase54_words
end PhaseThirtyFiftyFourTenSixPositiveEightActual
end UniformCapLeftTailDynamics
