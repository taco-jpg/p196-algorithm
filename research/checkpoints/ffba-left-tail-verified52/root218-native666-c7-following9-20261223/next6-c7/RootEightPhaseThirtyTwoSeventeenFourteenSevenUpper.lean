import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenNineFollowingUpper

/-! Distinct next6 final7 instance. Reuses full normal steps and retains
terminal16 and the true inlet. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyNinePrefixFilters
open PhaseThirtyTwoTenFourteenFollowing PhaseThirtyTwoTenEighteenNineUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseThirtyTwoSeventeenNineFollowingUpper
namespace PhaseThirtyTwoSeventeenFourteenSevenUpper

theorem phase32_ten_eighteen_seventeen_fourteen_seven_following_upper
    (L C : List Nat) (u i : Nat) (hL : bounded L) (hCne : C≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hMap : phase32AfterSecond L u i=(10::18::17::14::7::C)++[16]) :
    phase32AfterSecond L u i=(10::18::17::14::7::C)++[16] ∧ C.headD 0≤11 := by
  refine ⟨hMap,?_⟩
  obtain ⟨p,A,hp,hLword,hA,hFirst,hCut⟩ :=
    phase32_ten_eighteen_complete_cut L (17::14::7::C) u i hL hui hMap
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
    phase32_normal_complete_step A (14::7::C) p (p/10) 9 17
      hA hpi hState9 (by decide) (by decide) hCut
  have hState8 : (a+exitCarry B.reverse 0)%10+(a+p/10)/10=
      8+exitCarry B.reverse 0 := by
    simpa only [Nat.reduceSub] using hBstate
  obtain ⟨hKeep14,b,D,hBword,hD,hb,hiD,hDcut,hDstate⟩ :=
    phase32_normal_complete_step B (7::C) a ((a+p/10)/10) 8 14
      hB hiB hState8 (by decide) (by decide) hBcut
  have hState6 : (b+exitCarry D.reverse 0)%10+
      (b+(a+p/10)/10)/10=6+exitCarry D.reverse 0 := by
    simpa only [Nat.reduceSub] using hDstate
  obtain ⟨hKeep7,d,F,hDword,hF,hd,hiF,hFcut,hFstate⟩ :=
    phase32_normal_complete_step D C b ((b+(a+p/10)/10)/10) 6 7
      hD hiD hState6 (by decide) (by decide) hDcut
  have hState1 : (d+exitCarry F.reverse 0)%10+
      (d+(b+(a+p/10)/10)/10)/10=1+exitCarry F.reverse 0 := by
    simpa only [Nat.reduceSub] using hFstate
  have hUpper := seventeen_nine32_scan_upper F
    ((d+(b+(a+p/10)/10)/10)/10) ((d+exitCarry F.reverse 0)%10) 1 hF hState1
  change (phase32AfterSecond F d
    ((d+(b+(a+p/10)/10)/10)/10)).headD 0≤1+10 at hUpper
  rw [hFcut] at hUpper
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons c C =>
    simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper

#print axioms phase32_ten_eighteen_seventeen_fourteen_seven_following_upper

end PhaseThirtyTwoSeventeenFourteenSevenUpper
end UniformCapLeftTailDynamics
