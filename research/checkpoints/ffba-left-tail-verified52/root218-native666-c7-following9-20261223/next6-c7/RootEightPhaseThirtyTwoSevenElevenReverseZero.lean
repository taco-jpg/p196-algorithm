import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenFourteenEightFollowing

/-! SAME next6 final7/final11 cut. The following reverse-one arm is
excluded by the complete excess-step obstruction, including terminal16.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyNinePrefixFilters
open PhaseThirtyTwoTenFourteenFollowing PhaseThirtyTwoTenEighteenNineUpper
open PhaseThirtyTwoSeventeenNineFollowingUpper
open PhaseThirtyTwoSeventeenFourteenEightFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyTwoSevenElevenReverseZero

theorem phase32_ten_eighteen_seventeen_fourteen_seven_eleven_reverse_zero
    (L C : List Nat) (u i : Nat) (hL : bounded L) (hC : bounded C)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hMap : phase32AfterSecond L u i=(10::18::17::14::7::11::C)++[16]) :
    phase32AfterSecond L u i=(10::18::17::14::7::11::C)++[16] ∧
      exitCarry C.reverse 1=0 := by
  refine ⟨hMap,?_⟩
  obtain ⟨p,A,hp,hLword,hA,hFirst,hCut⟩ :=
    phase32_ten_eighteen_complete_cut L (17::14::7::11::C) u i hL hui hMap
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hpi : p/10≤1 := by
    rcases hp with hp9 | hp18
    · simpa only [hp9] using (show (9:Nat)/10≤1 by decide)
    · simpa only [hp18] using (show (18:Nat)/10≤1 by decide)
  have hState9 : (p+exitCarry A.reverse 0)%10+p/10=
      9+exitCarry A.reverse 0 := by
    rcases hp with hp9 | hp18
    · have hHead : (9:Nat)+(9+(9+exitCarry A.reverse 0)/10)%10=18 := by
        simpa only [hp9,phase32_after_second_cons,List.cons_append,
          List.headD_cons,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] using
            congrArg (fun W : List Nat => W.headD 0) hFirst
      have hz := nine_following32_nine_eighteen (exitCarry A.reverse 0) hr hHead
      simp only [hp9,hz,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    · have hBits : exitCarry A.reverse 0=0 ∨ exitCarry A.reverse 0=1 := by omega
      rcases hBits with hz | ho
      · simp only [hp18,hz,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      · simp only [hp18,ho,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  obtain ⟨hKeep17,a,B,hAword,hB,ha,hiB,hBcut,hBstate⟩ :=
    phase32_normal_complete_step A (14::7::11::C) p (p/10) 9 17
      hA hpi hState9 (by decide) (by decide) hCut
  have hState8 : (a+exitCarry B.reverse 0)%10+(a+p/10)/10=
      8+exitCarry B.reverse 0 := by
    simpa only [Nat.reduceSub] using hBstate
  obtain ⟨hKeep14,b,D,hBword,hD,hb,hiD,hDcut,hDstate⟩ :=
    phase32_normal_complete_step B (7::11::C) a ((a+p/10)/10) 8 14
      hB hiB hState8 (by decide) (by decide) hBcut
  have hState6 : (b+exitCarry D.reverse 0)%10+
      (b+(a+p/10)/10)/10=6+exitCarry D.reverse 0 := by
    simpa only [Nat.reduceSub] using hDstate
  obtain ⟨hKeep7,d,F,hDword,hF,hd,hiF,hFcut,hFstate⟩ :=
    phase32_normal_complete_step D (11::C) b ((b+(a+p/10)/10)/10) 6 7
      hD hiD hState6 (by decide) (by decide) hDcut
  have hState1 : (d+exitCarry F.reverse 0)%10+
      (d+(b+(a+p/10)/10)/10)/10=1+exitCarry F.reverse 0 := by
    simpa only [Nat.reduceSub] using hFstate
  have hCrBound : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hBits : exitCarry C.reverse 1=0 ∨ exitCarry C.reverse 1=1 := by omega
  rcases hBits with hZero | hOne
  · exact hZero
  · exact False.elim (phase32_normal_excess_reverse_one_impossible F C d
      ((d+(b+(a+p/10)/10)/10)/10) 1 hF hC hiF hState1 hOne hFcut)

#print axioms phase32_ten_eighteen_seventeen_fourteen_seven_eleven_reverse_zero

end PhaseThirtyTwoSevenElevenReverseZero
end UniformCapLeftTailDynamics
