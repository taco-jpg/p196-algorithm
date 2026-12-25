import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTenSixHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenLateHead

/-! A necessary reverse-tail carry in the same B10 third10 branch.
The complete previous six-state conclusion and all residual terminals stay.
This source is outside Completion36 and has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSevenTenSixHeadsReversePort

/-- Both heads and the reverse-tail carry come from the exact complete
aligned image. The source reverse outlet0 makes both head remainders small. -/
theorem aligned_zero_source_head_six_reverse_one
    (A D : List Nat) (z : Nat) (hAne : A≠[])
    (hD : bounded D) (hDne : D≠[])
    (hDr : exitCarry D.reverse 1=0)
    (himage : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (hA12 : A.headD 0≠12) :
    A.headD 0=2*D.headD 0+exitCarry D.tail.reverse 1 ∧
      (D.headD 0=6 → exitCarry D.tail.reverse 1=1) := by
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d P =>
    have hP : bounded P := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    let c := exitCarry P.reverse 1
    have hc : c≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hquot : (d+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hDr
    have hsmall : d+c<10 := by omega
    have hdsmall : d<10 := by omega
    have hcat : (A++[z,14]).headD 0=A.headD 0 := by
      cases A with
      | nil => exact False.elim (hAne rfl)
      | cons a C => rfl
    have hcell : A.headD 0=d%10+(d+c)%10 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) himage
      simpa only [hcat,aligned_cons,List.headD_cons,Nat.add_zero,c] using hh
    have hlinear : A.headD 0=2*d+c := by
      rw [Nat.mod_eq_of_lt hdsmall,Nat.mod_eq_of_lt hsmall] at hcell
      omega
    constructor
    · simpa only [List.headD_cons,List.tail_cons,c] using hlinear
    · intro hd6
      have hd : d=6 := by simpa only [List.headD_cons] using hd6
      have hc1 : c=1 := by omega
      simpa only [List.tail_cons,c] using hc1

private theorem same_early_trace_B
    (Q : Nat → List Nat) (V B C : List Nat)
    (hB : PhaseTenEarlyTwoBranchTrace Q V B)
    (hC : PhaseTenEarlyTwoBranchTrace Q V C) : B=C := by
  have hBbase := hB.1
  have hCbase := hC.1
  rcases hBbase with ⟨_,hB16,_,_,_⟩
  rcases hCbase with ⟨_,hC16,_,_,_⟩
  rcases hB16 with ⟨_,_,hB15,_⟩
  rcases hC16 with ⟨_,_,hC15,_⟩
  have hh := congrArg (fun W : List Nat => W.tail) (hB15.symm.trans hC15)
  simpa only [List.tail_cons] using hh

end PhaseSevenTenSixHeadsReversePort

/-- Keep the original six-row producer output as a literal prefix.
The independently obtained late witness is identified by the same Q15,
and its A is identified by the complete R=3::9::A equation. -/
theorem returning_phase10_two_seven_third10_six_heads_reverse_port
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := PhaseTwelvePrefix.phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned
        (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T) ∧
      (B.headD 0=10 →
        4≤(Q 9).tail.tail.headD 0 ∧ (Q 9).tail.tail.headD 0≤9 ∧
        2≤(Q 7).tail.tail.tail.length) ∧
      (B.headD 0=10 →
        ((Q 7).tail.tail.headD 0=10 →
          1≤(Q 7).tail.tail.tail.headD 0 ∧ (Q 7).tail.tail.tail.headD 0≤8) ∧
        ((Q 7).tail.tail.headD 0=12 →
          9≤(Q 7).tail.tail.tail.headD 0 ∧ (Q 7).tail.tail.tail.headD 0≤15)) ∧
      (B.headD 0=10 → (Q 7).tail.tail.headD 0=10 →
        ∃ A T b D E F a6 m6 n6 K,
          PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
          bounded D ∧ D≠[] ∧ Q 9=11::b::D ∧ (b=4 ∨ b=9) ∧
          exitCarry D.reverse 1=0 ∧ exitCarry D ((b+1)/10)=1 ∧
          A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 ∧
          bounded E ∧ E≠[] ∧ Q 8=3::1::E ∧ exitCarry (Q 8) 1=0 ∧
          bounded F ∧ F≠[] ∧ Q 7=8::11::10::F ∧
          exitCarry F.reverse 0=0 ∧ exitCarry F 1=0 ∧
          E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] ∧
          PhaseTenTwoSevenSource.phase8Residual E 1=D++[16] ∧
          5≤F.headD 0 ∧ F.headD 0≤8 ∧
          PhaseSevenTenSixHeads.SixHeadRows (F.headD 0)
            (exitCarry F.tail.reverse 0) (E.headD 0) (D.headD 0) ∧
          exitCarry E.reverse 0=1 ∧
          Q 6=a6::m6::n6::K ∧ (a6=7 ∨ a6=16) ∧
          (m6=4 ∨ m6=13) ∧ (n6=6 ∨ n6=15) ∧
          bounded K ∧ PhaseSixSevenComplete.phase6Residual K n6=F++[4] ∧
          6≤F.headD 0+1 ∧ (n6=6 → 6≤F.headD 0)) ∧
      (B.headD 0=10 → (Q 7).tail.tail.headD 0=10 →
        Q 9=11::4::(Q 9).tail.tail ∧
        R.tail.tail.headD 0=2*(Q 9).tail.tail.headD 0+
          exitCarry (Q 9).tail.tail.tail.reverse 1 ∧
        ((Q 9).tail.tail.headD 0=6 →
          exitCarry (Q 9).tail.tail.tail.reverse 1=1)) := by
  let V := PhaseTwelvePrefix.phase12Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned
      (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
  obtain ⟨B,hbase,hsource,h9bounds,hfourth,hsix⟩ :=
    returning_phase10_two_seven_third10_six_heads Q h R z hz hrow10
  refine ⟨B,hbase,hsource,h9bounds,hfourth,hsix,?_⟩
  intro hB10 hs10
  obtain ⟨A,T,b,D,E,F,a6,m6,n6,K,hsrc,hD,hDne,h9word,hb,hDr,hDf,hAimage,_⟩ :=
    hsix hB10 hs10
  have hAne : A≠[] := hsrc.2.1
  have hRword : R=3::9::A := hsrc.2.2.1
  obtain ⟨hold9,b9,D9,a9,x9,E9,U9,r9,s9,F9,hd9,hd9ne,hr9,hb9,hdr9,hdf9,haim9,
      he9,hene9,hr8,ha9,hfront9,hq9,hres9,hr7,hu9,hune9,hur9,huf9,huim9,
      h8f9,huw9,hf9,hfne9,hfirst9,hsecond9,hqf9,hff9,heim9,ha3,hr11,hc1,hjoint9,
      hs14,hthree9,hfour9,hnine9,hdlen9,hflen9,hftwo9⟩ :=
    returning_phase10_two_seven_phase9_head_bounds Q h R A T z hz hrow10 hsrc
  have hs9 : s9=10 := by
    simpa only [hr7,huw9,List.tail_cons,List.headD_cons] using hs10
  have hb94 : b9=4 := by
    rcases hthree9 with h10|h14|h12
    · exact h10.1
    · have he := h14.2.2.2.1
      omega
    · have he := h12.2.2.2.1
      omega
  have hbb9 : b=b9 := by
    have hh := congrArg (fun W : List Nat => W.tail.headD 0) (h9word.symm.trans hr9)
    simpa only [List.tail_cons,List.headD_cons] using hh
  have hb4 : b=4 := hbb9.trans hb94
  have hAimage0 : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 := by
    simpa only [hb4,Nat.reduceAdd,Nat.reduceDiv] using hAimage
  obtain ⟨B',hbase',hlate⟩ :=
    returning_phase10_two_seven_late_source_heads Q h R z hz hrow10
  have hBB : B'=B :=
    PhaseSevenTenSixHeadsReversePort.same_early_trace_B Q V B' B hbase' hbase
  have hB10' : B'.headD 0=10 := by simpa only [hBB] using hB10
  obtain ⟨A',T',hsrc',hT2',hA12'⟩ := hlate hB10'
  have hRword' : R=3::9::A' := hsrc'.2.2.1
  have hAA : A'=A := by
    have hh := congrArg (fun W : List Nat => W.tail.tail) (hRword'.symm.trans hRword)
    simpa only [List.tail_cons] using hh
  have hA12 : A.headD 0≠12 := by simpa only [hAA] using hA12'
  obtain ⟨hlinear,hcarry⟩ :=
    PhaseSevenTenSixHeadsReversePort.aligned_zero_source_head_six_reverse_one
      A D z hAne hD hDne hDr hAimage0 hA12
  have hDcanonical : (Q 9).tail.tail=D := by
    simp only [h9word,List.tail_cons]
  have hAcanonical : R.tail.tail=A := by
    simp only [hRword,List.tail_cons]
  refine ⟨?_,?_,?_⟩
  · simp only [h9word,hb4,List.tail_cons]
  · simpa only [hDcanonical,hAcanonical] using hlinear
  · simpa only [hDcanonical] using hcarry

#print axioms PhaseSevenTenSixHeadsReversePort.aligned_zero_source_head_six_reverse_one
#print axioms returning_phase10_two_seven_third10_six_heads_reverse_port
end UniformCapLeftTailDynamics
