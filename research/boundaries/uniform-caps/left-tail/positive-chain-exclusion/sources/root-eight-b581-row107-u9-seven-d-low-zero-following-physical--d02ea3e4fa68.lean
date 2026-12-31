import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDLowFollowingPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581ThreeSixtyEighteenFollowingZero

/-! The SAME LOW phase50/52/54 maps force the actual phase45 and phase47
following reverse inlet1 carries to be zero. Complete prior records remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9SevenTwelveElevenTwelveFollowing
open B581Row107U9SevenDLowFollowingPhysical
open B581ThreeSixtyEighteenFollowingZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDLowZeroFollowingPhysical

structure U9SevenDLowZeroFollowingCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDLowFollowingCutData Q
  source45_zero : exitCarry (((Q 45).drop 4).drop 2).reverse 1=0
  source47_zero : exitCarry (((Q 47).drop 3).drop 2).reverse 1=0
  following51_reverse : exitCarry ((Q 51).drop 3).tail.reverse 1=0
  source53_reverse : exitCarry ((Q 53).drop 3).reverse 1=0
  following53_reverse : exitCarry ((Q 53).drop 3).tail.reverse 1=0
  word45 : (Q 45).drop 4=[9,7]++((Q 45).drop 4).drop 2
  word47 : (Q 47).drop 3=[16,5]++((Q 47).drop 3).drop 2
  word49 : (Q 49).drop 3=[12,5]++((Q 49).drop 3).drop 2
  word51 : Q 51=[7,14,13,10]++((Q 51).drop 3).tail
  word53 : Q 53=[9,5,18,9]++((Q 53).drop 3).tail
  following51_head : ((Q 51).drop 3).tail.headD 0=
    7+exitCarry (((Q 49).drop 3).drop 2).reverse 0
  phase50_following : paddedScan ((Q 50).drop 4) 0 0 6 8=
    ((Q 51).drop 3).tail++[16]
  phase52_following : paddedScan (aligned ((Q 51).drop 3).tail 1 1) 0 1
    (1+exitCarry (aligned ((Q 51).drop 3).tail 1 1).reverse 1) 4=
      ((Q 53).drop 3).tail++[10]

theorem low_following_source45_source47_zero
    (Q : Nat → List Nat) (hPrior : U9SevenDLowFollowingCutData Q) :
    U9SevenDLowZeroFollowingCutData Q := by
  have hLow := hPrior.earlier.phase46_48
  obtain ⟨k,b50,c,d,a,z,S,G,A,I,C,hCut⟩ := hPrior.following
  let B := ((Q 49).drop 3).drop 2
  let y := exitCarry (((Q 45).drop 4).drop 2).reverse 1
  let b := exitCarry (((Q 47).drop 3).drop 2).reverse 1
  let r := exitCarry B.reverse 0
  have hy : y≤1 := hLow.source45_port_bit
  have hb : b≤1 := hLow.source47_port_bit
  have hr : r≤1 := exit_bound B.reverse 0 (by decide)
    (fun n hn => hLow.following49_bounded n (List.mem_reverse.mp hn))
  have hNWord : (Q 49).drop 3=12::(5+2*y+b)::B := by
    simpa only [hPrior.source43_zero,Nat.reduceMul,Nat.add_zero] using hLow.word49
  have hNHead : ((Q 49).drop 3).headD 0=12 := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hNWord
  have hk : k=12 := hCut.source_cell.trans hNHead
  have hc : c=0 := hCut.source_bit_actual.trans
    ((congrArg (fun X : List Nat => exitCarry X.reverse 0)
      hCut.canonical_source).trans hPrior.following49_reverse)
  have hb50 : b50=5 := by
    have hh := hCut.image_relation
    rw [hk,hc] at hh
    omega
  have ha : a=10 := by
    have hh := hCut.target_relation
    rw [hb50] at hh
    omega
  have hz : z=1 := by
    rcases hCut.head_cases with hEleven | hTwelve
    · have hBad : (12 : Nat)=11 := hk.symm.trans hEleven.1
      omega
    · exact hTwelve.2.2
  obtain ⟨a0,R,hAWord0⟩ := List.exists_cons_of_ne_nil hCut.target_nonempty
  have hAHead : A.headD 0=10 := by
    have hh := (congrArg (fun X : List Nat => X.headD 0)
      hCut.canonical_target).trans hCut.target_cell.symm
    exact hh.trans ha
  have ha0 : a0=10 := by
    simpa only [hAWord0,List.headD_cons] using hAHead
  have hAWord : A=10::R := hAWord0.trans
    (congrArg (fun n : Nat => n::R) ha0)
  have hR : bounded R := fun n hn =>
    hCut.target_bound n (by rw [hAWord]; exact List.mem_cons_of_mem 10 hn)
  let dR := exitCarry R.reverse 1
  have hdR : dR≤1 := exit_bound R.reverse 1 (by decide)
    (fun n hn => hR n (List.mem_reverse.mp hn))
  let F := aligned R 1 1
  have hIScalar : (10+1)%10+(10+dR)%10=1+dR := by omega
  have hIWord : I=(1+dR)::F := by
    rw [hCut.next_image_word,hAWord,aligned_cons]
    change ((10+1)%10+(10+dR)%10)::
      aligned R ((10+1)/10) 1=(1+dR)::F
    simpa only [hIScalar,Nat.reduceAdd,Nat.reduceDiv]
  have hF : bounded F := fun n hn =>
    hCut.next_image_bound n
      (by rw [hIWord]; exact List.mem_cons_of_mem (1+dR) hn)
  have hFBit : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hIReverse : exitCarry I.reverse 1=0 := by
    rw [hIWord,List.reverse_cons,exit_append]
    change (1+dR+exitCarry F.reverse 1)/10=0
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
  have hc0 : c0=9+dR := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap52
    rw [hIWord,padded_scan_cons,hCWord0] at hh
    have hMod : (1+dR)%10=1+dR := by omega
    have hEq : (1+dR)+8=c0 := by
      simpa only [Nat.add_zero,hMod,List.cons_append,List.headD_cons] using hh
    omega
  have hCWord : C=(9+dR)::E := hCWord0.trans
    (congrArg (fun n : Nat => n::E) hc0)
  have hE : bounded E := fun n hn =>
    hCut.next_target_bound n
      (by rw [hCWord]; exact List.mem_cons_of_mem (9+dR) hn)
  have hQ53 : Q 53=[9,5,18]++C := by
    simpa only [hz,Nat.reduceAdd] using hCut.word53
  have hCZero : exitCarry C.reverse 1=0 :=
    three_sixty_eighteen_following_reverse_zero Q C hPrior.sixty hQ53
  have hCQuot : (9+dR+exitCarry E.reverse 1)/10=0 := by
    have hh := hCZero
    rw [hCWord,List.reverse_cons,exit_append] at hh
    exact hh
  have hdRZero : dR=0 := by omega
  have hRZero : exitCarry R.reverse 1=0 := hdRZero
  have hEZero : exitCarry E.reverse 1=0 := by omega
  have hRNonempty : R≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hRZero
    omega
  have hENonempty : E≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hEZero
    omega
  have hIWord1 : I=1::F := by
    simpa only [hdRZero,Nat.add_zero] using hIWord
  have hCWord9 : C=9::E := by
    simpa only [hdRZero,Nat.add_zero] using hCWord
  have hFMod : (1+exitCarry F.reverse 1)%10=1+exitCarry F.reverse 1 := by omega
  have hMap52Tail : paddedScan F 0 1
      (1+exitCarry F.reverse 1) 4=E++[10] := by
    have hh := congrArg List.tail hMap52
    rw [hIWord1,padded_scan_cons,hCWord9] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hFMod] using hh
  have hDrop49 : (Q 49).drop 4=(5+2*y+b)::B := by
    have hh := congrArg (fun X : List Nat => X.drop 4) hLow.original.word49
    rw [hNWord] at hh
    simpa only [List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hSWord : S=(5+2*y+b)::B := hCut.canonical_source.trans hDrop49
  have hSZero : exitCarry S.reverse 0=0 := hCut.source_bit_actual.symm.trans hc
  have hSQuot : (5+2*y+b+r)/10=0 := by
    have hh := hSZero
    rw [hSWord,List.reverse_cons,exit_append] at hh
    exact hh
  let g := 11+4*y+2*b+r
  let J := aligned B 0 0
  have hLeftMod : (5+2*y+b+1)%10=5+2*y+b+1 := by omega
  have hRightMod : (5+2*y+b+r)%10=5+2*y+b+r := by omega
  have hLeftDiv : (5+2*y+b+1)/10=0 := by omega
  have hGScalar : (5+2*y+b+1)+(5+2*y+b+r)=g := by
    dsimp only [g]
    omega
  have hGDef : G=aligned S 1 0 := by
    have hh := congrArg List.tail hCut.image_word
    rw [hk,aligned_cons] at hh
    simpa only [List.tail_cons,Nat.reduceAdd,Nat.reduceDiv] using hh.symm
  have hGWord : G=g::J := by
    rw [hGDef,hSWord,aligned_cons]
    change ((5+2*y+b+1)%10+(5+2*y+b+r)%10)::
      aligned B ((5+2*y+b+1)/10) 0=g::J
    simpa only [hLeftMod,hRightMod,hLeftDiv,hGScalar]
  have hgLower : 11≤g := by dsimp only [g]; omega
  have hgUpper : g≤18 := hCut.image_bound g
    (by rw [hGWord]; exact List.mem_cons_self)
  have hJ : bounded J := fun n hn =>
    hCut.image_bound n (by rw [hGWord]; exact List.mem_cons_of_mem g hn)
  have hJBit : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hGReverse : exitCarry G.reverse 0=1 := by
    rw [hGWord,List.reverse_cons,exit_append]
    change (g+exitCarry J.reverse 0)/10=1
    omega
  have hMap50 : paddedScan G 0 0 6 8=R++[16] := by
    simpa only [hb50,hGReverse,Nat.reduceAdd,hAWord,List.tail_cons]
      using hCut.phase50_tail
  obtain ⟨x,D,hRWord⟩ := List.exists_cons_of_ne_nil hRNonempty
  have hHead50 : g%10+6=x := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap50
    rw [hGWord,padded_scan_cons,hRWord] at hh
    simpa only [Nat.add_zero,List.cons_append,List.headD_cons] using hh
  have hX : x=7+4*y+2*b+r := by
    have hg : g=11+4*y+2*b+r := rfl
    omega
  have hRQuot : (x+exitCarry D.reverse 1)/10=0 := by
    have hh := hRZero
    rw [hRWord,List.reverse_cons,exit_append] at hh
    exact hh
  have hyZero : y=0 := by omega
  have hbZero : b=0 := by
    by_cases hZero : b=0
    · exact hZero
    · have hOne : b=1 := by omega
      have hxNine : x=9 := by omega
      have hDZero : exitCarry D.reverse 1=0 := by omega
      have hRWord9 : R=9::D := hRWord.trans
        (congrArg (fun n : Nat => n::D) hxNine)
      have hFWord : F=9::aligned D 1 1 := by
        dsimp only [F]
        rw [hRWord9,aligned_cons]
        simp only [hDZero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      obtain ⟨e0,E0,hEWord⟩ := List.exists_cons_of_ne_nil hENonempty
      let f := exitCarry F.reverse 1
      have hMap : paddedScan F 0 1 (1+f) 4=E++[10] := hMap52Tail
      have hEHead : 9+(1+f)=e0 := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hMap
        rw [hFWord,padded_scan_cons,hEWord] at hh
        change (9+0)%10+(1+f)=e0 at hh
        simpa only [Nat.reduceAdd,Nat.reduceMod] using hh
      have hEQuot : (e0+exitCarry E0.reverse 1)/10=0 := by
        have hh := hEZero
        rw [hEWord,List.reverse_cons,exit_append] at hh
        exact hh
      exact False.elim (by omega)
  have hYZero : exitCarry (((Q 45).drop 4).drop 2).reverse 1=0 := hyZero
  have hBZero : exitCarry (((Q 47).drop 3).drop 2).reverse 1=0 := hbZero
  have hCanonicalR : R=((Q 51).drop 3).tail := by
    have hTail : A.tail=R := by
      simpa only [List.tail_cons] using congrArg List.tail hAWord
    exact hTail.symm.trans (congrArg List.tail hCut.canonical_target)
  have hCanonicalE : E=((Q 53).drop 3).tail := by
    have hTail : C.tail=E := by
      simpa only [List.tail_cons] using congrArg List.tail hCWord9
    exact hTail.symm.trans (congrArg List.tail hCut.canonical_next_target)
  have h51Head : R.headD 0=7+r := by
    have hh : R.headD 0=x := by
      simpa only [List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hRWord
    simpa only [hyZero,hbZero,Nat.reduceMul,Nat.add_zero] using hh.trans hX
  refine {
    earlier := hPrior
    source45_zero := hYZero
    source47_zero := hBZero
    following51_reverse := ?_
    source53_reverse := ?_
    following53_reverse := ?_
    word45 := ?_
    word47 := ?_
    word49 := ?_
    word51 := ?_
    word53 := ?_
    following51_head := ?_
    phase50_following := ?_
    phase52_following := ?_ }
  · simpa only [hCanonicalR] using hRZero
  · simpa only [hCut.canonical_next_target] using hCZero
  · simpa only [hCanonicalE] using hEZero
  · simpa only [hPrior.source43_zero,Nat.reduceAdd,
      List.cons_append,List.nil_append] using hLow.word45
  · simpa only [hPrior.source43_zero,hYZero,Nat.reduceMul,
      Nat.reduceAdd,Nat.add_zero,List.cons_append,List.nil_append] using hLow.word47
  · simpa only [hPrior.source43_zero,hYZero,hBZero,Nat.reduceMul,
      Nat.reduceAdd,Nat.add_zero,List.cons_append,List.nil_append] using hLow.word49
  · simpa only [hAWord,hCanonicalR,List.cons_append,List.nil_append] using hCut.word51
  · simpa only [hCWord9,hCanonicalE,List.cons_append,List.nil_append] using hQ53
  · simpa only [hCanonicalR] using h51Head
  · simpa only [hCut.canonical_image,hCanonicalR] using hMap50
  · have hh : paddedScan (aligned R 1 1) 0 1
        (1+exitCarry (aligned R 1 1).reverse 1) 4=E++[10] := hMap52Tail
    simpa only [hCanonicalR,hCanonicalE] using hh

structure U9SevenDLowZeroFollowingOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDLowFollowingOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 35).drop 6).tail.headD 0=11 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=0 →
      U9SevenDLowZeroFollowingCutData Q

theorem closing_b581_row107_u9_seven_d_low_zero_following_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDLowZeroFollowingOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_low_following_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{earlier := hKeep.2.2,late := ?_}⟩
  intro X hThree hFourthEleven hPZero hZOne hEleven hFollowingZero
  exact low_following_source45_source47_zero Q
    (hKeep.2.2.late X hThree hFourthEleven hPZero hZOne hEleven hFollowingZero)

end B581Row107U9SevenDLowZeroFollowingPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowZeroFollowingPhysical.low_following_source45_source47_zero
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowZeroFollowingPhysical.closing_b581_row107_u9_seven_d_low_zero_following_physical
