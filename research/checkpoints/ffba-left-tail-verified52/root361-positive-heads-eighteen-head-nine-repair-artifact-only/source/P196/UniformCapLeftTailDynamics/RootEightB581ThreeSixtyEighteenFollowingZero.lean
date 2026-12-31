import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! The complete SAME-Q phase54 map forces the following reverse carry
after the literal phase53 prefix [9,5,18] to be zero.
No earlier source-head or finite-tail hypothesis is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeThreeSixtySources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581ThreeSixtyEighteenFollowingZero

theorem three_sixty_eighteen_following_reverse_zero
    (Q : Nat → List Nat) (C : List Nat)
    (hSixty : ThreeSixtySourceTrace Q)
    (h53 : Q 53=[9,5,18]++C) : exitCarry C.reverse 1=0 := by
  obtain ⟨z0,s,t,q,a,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49,h50,h51,h52,h53Old,hS0,h54,h55,h56,
    hR0,hX0,hJ0,hY0,hSBound,hT0,hTNonempty,hV0,hB0,hBNonempty,
    ht,hq,hSReverse,hTForward,hBForward,hVDef,haRelation,hd0,
    hMap54,hLength,hMap50,hMap52,hRows,hRows52,hRows50⟩ := hSixty
  have hWhole53 : 9::s::T0=9::5::18::C := by
    simpa only [hS0,List.cons_append,List.nil_append] using h53Old.symm.trans h53
  have hs : s=5 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.tail.headD 0) hWhole53
  have hTWord : T0=18::C := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hWhole53
  have hC : bounded C := fun n hn =>
    hT0 n (by rw [hTWord]; exact List.mem_cons_of_mem 18 hn)
  have hCBit : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun n hn => hC n (List.mem_reverse.mp hn))
  have hRowsExact : a=11 ∧ q=0 := by
    rcases hRows with hFive | hSeven0 | hSeven1 | hSeven2
    · exact ⟨hFive.2.2.2.1,hFive.2.2.1⟩
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven0.1
      omega
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven1.1
      omega
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven2.1
      omega
  by_cases hZero : exitCarry C.reverse 1=0
  · exact hZero
  · have hOne : exitCarry C.reverse 1=1 := by omega
    let F := aligned C 1 1
    have hVWord : V0=17::F := by
      rw [hVDef,hTWord,aligned_cons]
      change ((18+0)%10+(18+exitCarry C.reverse 1)%10)::
        aligned C ((18+0)/10) 1=17::F
      simp only [hOne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,F]
    have hF : bounded F := fun n hn =>
      hV0 n (by rw [hVWord]; exact List.mem_cons_of_mem 17 hn)
    have hFBit : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
      (fun n hn => hF n (List.mem_reverse.mp hn))
    have hVReverse : exitCarry V0.reverse 0=1 := by
      rw [hVWord,List.reverse_cons,exit_append]
      change (17+exitCarry F.reverse 0)/10=1
      omega
    have hBMap : paddedScan V0 1 0 2 2=B0 := by
      change paddedScan (a::V0) 1 0
        (8+exitCarry (a::V0).reverse 0) 2=a::B0 at hMap54
      have hx := congrArg List.tail hMap54
      rw [hRowsExact.1,padded_scan_cons] at hx
      simp only [List.tail_cons] at hx
      change paddedScan V0 ((11+1)/10) 0
        ((11+exitCarry V0.reverse 0)%10) 2=B0 at hx
      simpa only [hVReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hx
    obtain ⟨b,D,hBWord0⟩ := List.exists_cons_of_ne_nil hBNonempty
    have hb : b=10 := by
      have hx := congrArg (fun X : List Nat => X.headD 0) hBMap
      rw [hVWord,padded_scan_cons,hBWord0] at hx
      have he : (10 : Nat)=b := by
        simpa only [Nat.reduceAdd,Nat.reduceMod,List.headD_cons] using hx
      exact he.symm
    have hBWord : B0=10::D := hBWord0.trans
      (congrArg (fun n : Nat => n::D) hb)
    have hD : bounded D := fun n hn =>
      hB0 n (by rw [hBWord]; exact List.mem_cons_of_mem 10 hn)
    have hDBit : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun n hn => hD n (List.mem_reverse.mp hn))
    have hBReverse : exitCarry B0.reverse 0=1 := by
      rw [hBWord,List.reverse_cons,exit_append]
      change (10+exitCarry D.reverse 0)/10=1
      omega
    have hBZero : exitCarry B0.reverse 0=0 := hq.symm.trans hRowsExact.2
    exact False.elim (by omega)

end B581ThreeSixtyEighteenFollowingZero
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581ThreeSixtyEighteenFollowingZero.three_sixty_eighteen_following_reverse_zero
