import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveElevenTwelveFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources

/-! The SAME complete phase50/52 and phase54--60 records exclude
phase49 fourth12 with its actual following reverse inlet0 equal to1.
No source43 head premise or finite-tail restriction is introduced.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeThreeSixtySources
open B581U9SevenTwelveElevenTwelveFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581TwelveTwelvePositiveFollowingExclusion

theorem twelve_twelve_positive_following_impossible
    (Q : Nat → List Nat)
    (hFollowing : TwelveElevenTwelveTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hFourth : ((Q 49).drop 3).headD 0=12)
    (hPositive : exitCarry ((Q 49).drop 4).reverse 0=1) : False := by
  obtain ⟨k,b,c,d,a,z,S,G,A,I,C,hCut⟩ := hFollowing
  have hk : k=12 := hCut.source_cell.trans hFourth
  have hc : c=1 := hCut.source_bit_actual.trans
    ((congrArg (fun X : List Nat => exitCarry X.reverse 0)
      hCut.canonical_source).trans hPositive)
  have hb : b=6 := by
    have hx := hCut.image_relation
    rw [hk,hc] at hx
    omega
  have ha : a=11 := by
    have hx := hCut.target_relation
    rw [hb] at hx
    omega
  have hz : z=1 := by
    rcases hCut.head_cases with hEleven | hTwelve
    · have hBad : (12 : Nat)=11 := hk.symm.trans hEleven.1
      omega
    · exact hTwelve.2.2
  obtain ⟨a0,R,hAWord0⟩ := List.exists_cons_of_ne_nil hCut.target_nonempty
  have hAHead : A.headD 0=11 := by
    have hx := (congrArg (fun X : List Nat => X.headD 0)
      hCut.canonical_target).trans hCut.target_cell.symm
    exact hx.trans ha
  have ha0 : a0=11 := by
    simpa only [hAWord0,List.headD_cons] using hAHead
  have hAWord : A=11::R := hAWord0.trans
    (congrArg (fun n : Nat => n::R) ha0)
  have hR : bounded R := fun n hn =>
    hCut.target_bound n (by rw [hAWord]; exact List.mem_cons_of_mem 11 hn)
  let dR := exitCarry R.reverse 1
  have hdR : dR≤1 := exit_bound R.reverse 1 (by decide)
    (fun n hn => hR n (List.mem_reverse.mp hn))
  let J := aligned R 1 1
  have hIHead : (11+1)%10+(11+dR)%10=3+dR := by omega
  have hIDiv : (11+1)/10=1 := by decide
  have hIWord : I=(3+dR)::J := by
    rw [hCut.next_image_word,hAWord,aligned_cons]
    change ((11+1)%10+(11+dR)%10)::
      aligned R ((11+1)/10) 1=(3+dR)::J
    rw [hIHead,hIDiv]
  have hJ : bounded J := fun n hn =>
    hCut.next_image_bound n
      (by rw [hIWord]; exact List.mem_cons_of_mem (3+dR) hn)
  let u := exitCarry J.reverse 1
  have hu : u≤1 := exit_bound J.reverse 1 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hIReverse : exitCarry I.reverse 1=0 := by
    rw [hIWord,List.reverse_cons,exit_append]
    change (3+dR+u)/10=0
    omega
  have hMap52 : paddedScan I 0 1 8 4=C++[10] := by
    simpa only [hz,hIReverse,Nat.reduceAdd] using hCut.phase52_tail
  have hCNonempty : C≠[] := by
    intro hNil
    have hl := congrArg List.length hMap52
    simp only [padded_scan_length,hIWord,hNil,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨c0,E,hCWord0⟩ := List.exists_cons_of_ne_nil hCNonempty
  have hCHead : c0=11+dR := by
    have hx := congrArg (fun X : List Nat => X.headD 0) hMap52
    rw [hIWord,padded_scan_cons,hCWord0] at hx
    have hg : (3+dR)%10=3+dR := by omega
    have he : (3+dR)+8=c0 := by
      simpa only [Nat.add_zero,hg,List.cons_append,List.headD_cons] using hx
    omega
  have hCWord : C=(11+dR)::E := hCWord0.trans
    (congrArg (fun n : Nat => n::E) hCHead)
  have hE : bounded E := fun n hn =>
    hCut.next_target_bound n
      (by rw [hCWord]; exact List.mem_cons_of_mem (11+dR) hn)
  have hEBit : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun n hn => hE n (List.mem_reverse.mp hn))
  have hCReverse : exitCarry C.reverse 1=1 := by
    rw [hCWord,List.reverse_cons,exit_append]
    change (11+dR+exitCarry E.reverse 1)/10=1
    omega
  have hQ53 : Q 53=9::5::18::C := by
    simpa only [hz,Nat.reduceAdd,List.cons_append,List.nil_append] using hCut.word53
  obtain ⟨z0,s,t,q,a54,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49,h50,h51,h52,h53,hS0,h54,h55,h56,
    hR0,hX0,hJ0,hY0,hSBound,hT0,hTNonempty,hV0,hB0,hBNonempty,
    ht,hq,hSReverse,hTForward,hBForward,hVDef,ha54Relation,hd0,
    hMap54,hLength,hMap50,hMap52Old,hRows,hRows52,hRows50⟩ := hSixty
  have hWhole53 : 9::s::T0=9::5::18::C := by
    have hx := h53.symm.trans hQ53
    simpa only [hS0] using hx
  have hs : s=5 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.tail.headD 0) hWhole53
  have hTWord : T0=18::C := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hWhole53
  have hRowsExact : a54=11 ∧ q=0 := by
    rcases hRows with hFive | hSeven0 | hSeven1 | hSeven2
    · exact ⟨hFive.2.2.2.1,hFive.2.2.1⟩
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven0.1
      omega
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven1.1
      omega
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven2.1
      omega
  let F := aligned C 1 1
  have hVWord : V0=17::F := by
    rw [hVDef,hTWord,aligned_cons]
    change ((18+0)%10+(18+exitCarry C.reverse 1)%10)::
      aligned C ((18+0)/10) 1=17::F
    simp only [hCReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hF : bounded F := fun n hn =>
    hV0 n (by rw [hVWord]; exact List.mem_cons_of_mem 17 hn)
  have hFBit : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hVReverse : exitCarry V0.reverse 0=1 := by
    rw [hVWord,List.reverse_cons,exit_append]
    change (17+exitCarry F.reverse 0)/10=1
    omega
  have hBMap : paddedScan V0 1 0 2 2=B0 := by
    change paddedScan (a54::V0) 1 0
      (8+exitCarry (a54::V0).reverse 0) 2=a54::B0 at hMap54
    have hx := congrArg List.tail hMap54
    rw [hRowsExact.1,padded_scan_cons] at hx
    simp only [List.tail_cons] at hx
    change paddedScan V0 ((11+1)/10) 0
      ((11+exitCarry V0.reverse 0)%10) 2=B0 at hx
    simpa only [hVReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hx
  obtain ⟨b0,D,hBWord0⟩ := List.exists_cons_of_ne_nil hBNonempty
  have hb0 : b0=10 := by
    have hx := congrArg (fun X : List Nat => X.headD 0) hBMap
    rw [hVWord,padded_scan_cons,hBWord0] at hx
    have he : (10 : Nat)=b0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod,List.headD_cons] using hx
    exact he.symm
  have hBWord : B0=10::D := hBWord0.trans
    (congrArg (fun n : Nat => n::D) hb0)
  have hD : bounded D := fun n hn =>
    hB0 n (by rw [hBWord]; exact List.mem_cons_of_mem 10 hn)
  have hDBit : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  have hBReverse : exitCarry B0.reverse 0=1 := by
    rw [hBWord,List.reverse_cons,exit_append]
    change (10+exitCarry D.reverse 0)/10=1
    omega
  have hZero : exitCarry B0.reverse 0=0 := hq.symm.trans hRowsExact.2
  have hBad : (1 : Nat)=0 := hBReverse.symm.trans hZero
  omega

end B581TwelveTwelvePositiveFollowingExclusion
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581TwelveTwelvePositiveFollowingExclusion.twelve_twelve_positive_following_impossible
