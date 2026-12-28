import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenEighteenNineUpper
import Lean.PrivateName

/-! Complete phase32 prefix10,18,17,9 bounds the following actual target.
The full terminal16 equation and the true forward inlet are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyNinePrefixFilters
open PhaseThirtyTwoTenFourteenFollowing PhaseThirtyTwoTenEighteenNineUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "seventeen_nine32_scan_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_upper))

namespace PhaseThirtyTwoSeventeenNineFollowingUpper

theorem phase32_normal_complete_step
    (L T : List Nat) (u i b y : Nat)
    (hL : bounded L) (hi : i≤1)
    (hState : (u+exitCarry L.reverse 0)%10+i=b+exitCarry L.reverse 0)
    (hLow : b≤y) (hHigh : y≤b+9)
    (hMap : phase32AfterSecond L u i=(y::T)++[16]) :
    phase32AfterSecond L u i=(y::T)++[16] ∧
      ∃ a A, L=a::A ∧ bounded A ∧ a≤18 ∧ (a+i)/10≤1 ∧
        phase32AfterSecond A a ((a+i)/10)=T++[16] ∧
        (a+exitCarry A.reverse 0)%10+(a+i)/10=(y-b)+exitCarry A.reverse 0 := by
  refine ⟨hMap,?_⟩
  cases L with
  | nil =>
    have hBad : ([] : List Nat)=T++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hMap
    have hLen := congrArg List.length hBad
    simp only [List.length_append,List.length_cons,List.length_nil] at hLen
    omega
  | cons a A =>
    have ha : a≤18 := hL a List.mem_cons_self
    have hA : bounded A := fun x hx => hL x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hState' : (u+(a+exitCarry A.reverse 0)/10)%10+i=
        b+(a+exitCarry A.reverse 0)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hState
    have hHead : (a+i)%10+(u+(a+exitCarry A.reverse 0)/10)%10=y := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hMap
    have hNext := nine_following32_normal_cell a i (exitCarry A.reverse 0)
      ((u+(a+exitCarry A.reverse 0)/10)%10) b y ha hi hr hState'
      hHead hLow hHigh
    have hCut : phase32AfterSecond A a ((a+i)/10)=T++[16] := by
      have hh := hMap
      rw [phase32_after_second_cons] at hh
      exact (List.cons.inj hh).2
    exact ⟨a,A,rfl,hA,ha,by omega,hCut,hNext⟩

theorem phase32_ten_eighteen_seventeen_nine_following_upper
    (L C : List Nat) (u i : Nat) (hL : bounded L) (hCne : C≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hMap : phase32AfterSecond L u i=(10::18::17::9::C)++[16]) :
    phase32AfterSecond L u i=(10::18::17::9::C)++[16] ∧ C.headD 0≤11 := by
  refine ⟨hMap,?_⟩
  obtain ⟨p,A,hp,hLword,hA,hFirst,hCut⟩ :=
    phase32_ten_eighteen_complete_cut L (17::9::C) u i hL hui hMap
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
    phase32_normal_complete_step A (9::C) p (p/10) 9 17
      hA hpi hState9 (by decide) (by decide) hCut
  have hState8 : (a+exitCarry B.reverse 0)%10+(a+p/10)/10=
      8+exitCarry B.reverse 0 := by
    simpa only [Nat.reduceSub] using hBstate
  obtain ⟨hKeep9,b,D,hBword,hD,hb,hiD,hDcut,hDstate⟩ :=
    phase32_normal_complete_step B C a ((a+p/10)/10) 8 9
      hB hiB hState8 (by decide) (by decide) hBcut
  have hState1 : (b+exitCarry D.reverse 0)%10+
      (b+(a+p/10)/10)/10=1+exitCarry D.reverse 0 := by
    simpa only [Nat.reduceSub] using hDstate
  have hUpper := seventeen_nine32_scan_upper D ((b+(a+p/10)/10)/10)
    ((b+exitCarry D.reverse 0)%10) 1 hD hState1
  change (phase32AfterSecond D b ((b+(a+p/10)/10)/10)).headD 0≤1+10 at hUpper
  rw [hDcut] at hUpper
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons c C =>
    simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper

#print axioms phase32_normal_complete_step
#print axioms phase32_ten_eighteen_seventeen_nine_following_upper

end PhaseThirtyTwoSeventeenNineFollowingUpper
end UniformCapLeftTailDynamics
