import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDLowElevenZeroLatePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveElevenTwelveFollowing
import P196.UniformCapLeftTailDynamics.RootEightB581TwelveTwelvePositiveFollowingExclusion

/-! SAME-original LOW coupling through the existing full phase50/52 and
phase54--60 records. All prior LOW records remain retained.
The actual following49 reverse port is zero. Its full coefficient inequality
then excludes source43 following-port1 by the SAME phase48 map and state8.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeThreeSixtySources
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581DLowSevenOriginalFortySixFortyEight
open B581Row107U9SevenDLowElevenZeroLatePhysical
open B581U9SevenTwelveElevenTwelveFollowing
open B581TwelveTwelvePositiveFollowingExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDLowFollowingPhysical

private theorem source_one_zero_ports_impossible
    (Q : Nat → List Nat) (Z U T : List Nat) (a : Nat)
    (hLow : LowSevenOriginalFortySixFortyEightData Q Z U T a)
    (heOne : exitCarry (((Q 43).drop 4).drop 2).reverse 0=1)
    (hyZero : exitCarry (((Q 45).drop 4).drop 2).reverse 1=0)
    (hbZero : exitCarry (((Q 47).drop 3).drop 2).reverse 1=0)
    (hrZero : exitCarry (((Q 49).drop 3).drop 2).reverse 0=0) : False := by
  let A := ((Q 47).drop 3).drop 2
  let B := ((Q 49).drop 3).drop 2
  have hA : bounded A := hLow.following47_bounded
  have hB : bounded B := hLow.following49_bounded
  have hAZero : exitCarry A.reverse 1=0 := hbZero
  have hBZero : exitCarry B.reverse 0=0 := hrZero
  have hANonempty : A≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hAZero
    omega
  have hBNonempty : B≠[] := hLow.source43_one_following49_nonempty heOne
  have hAState : Terminal16State (A++[13]) 8 := by
    simpa only [heOne,hyZero,Nat.reduceMul,Nat.reduceAdd] using hLow.following47_state
  obtain ⟨x,C,hAWord⟩ := List.exists_cons_of_ne_nil hANonempty
  have hxLower : 7≤x := by
    have hh := (terminal16_head_bounds (A++[13]) 8 hAState).1
    have hBound : 8≤x+1 := by
      simpa only [hAWord,List.cons_append,List.headD_cons] using hh
    omega
  have hC : bounded C := fun n hn =>
    hA n (by rw [hAWord]; exact List.mem_cons_of_mem x hn)
  let t := exitCarry C.reverse 1
  have ht : t≤1 := exit_bound C.reverse 1 (by decide)
    (fun n hn => hC n (List.mem_reverse.mp hn))
  have hQuot : (x+t)/10=0 := by
    have hh := hAZero
    rw [hAWord,List.reverse_cons,exit_append] at hh
    exact hh
  have hxUpper : x≤9 := by omega
  have hModLeft : x%10=x := by omega
  have hModRight : (x+t)%10=x+t := by omega
  have hDiv : x/10=0 := by omega
  let g := 2*x+t
  let J := aligned C 0 1
  have hScalar : x+(x+t)=g := by dsimp only [g]; omega
  have hImage : aligned A 0 1=g::J := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hAWord).trans
      (aligned_cons x C 0 1)
    change aligned A 0 1=
      ((x+0)%10+(x+t)%10)::aligned C ((x+0)/10) 1 at hh
    simpa only [Nat.add_zero,hModLeft,hModRight,hDiv,hScalar] using hh
  have hgLower : 14≤g := by dsimp only [g]; omega
  have hgUpper : g≤18 := by dsimp only [g]; omega
  have hWhole48 : aligned ((Q 47).drop 3) 0 1=12::15::aligned A 0 1 := by
    simpa only [heOne,hyZero,hbZero,Nat.reduceMul,Nat.reduceAdd] using hLow.image48_word
  have hImageBound : bounded (aligned A 0 1) := by
    intro n hn
    apply hLow.original.image48_bounded n
    rw [hLow.original.image48,hWhole48]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem 15 hn)
  have hJ : bounded J := fun n hn =>
    hImageBound n (by rw [hImage]; exact List.mem_cons_of_mem g hn)
  let v := exitCarry J.reverse 0
  have hv : v≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hImageOne : exitCarry (aligned A 0 1).reverse 0=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (g+v)/10=1
    omega
  have hMap : paddedScan (aligned A 0 1) 1 0 6 2=B++[4] := by
    have hh := hLow.phase48_residual
    simpa only [heOne,hyZero,hbZero,hImageOne,Nat.reduceMul,Nat.reduceAdd] using hh
  obtain ⟨y,D,hBWord⟩ := List.exists_cons_of_ne_nil hBNonempty
  have hHead : (g+1)%10+6=y := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap
    rw [hImage,padded_scan_cons,hBWord] at hh
    simpa only [List.cons_append,List.headD_cons] using hh
  have hyLower : 11≤y := by omega
  have hBadQuot : (y+exitCarry D.reverse 0)/10=0 := by
    have hh := hBZero
    rw [hBWord,List.reverse_cons,exit_append] at hh
    exact hh
  omega

structure U9SevenDLowFollowingCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDLowElevenZeroLateCutData Q
  leading : SevenEightLeadingTrace Q
  following : TwelveElevenTwelveTrace Q
  sixty : ThreeSixtySourceTrace Q
  following49_reverse : exitCarry ((Q 49).drop 4).reverse 0=0
  following_sum_lt_ten :
    5+4*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      2*exitCarry (((Q 45).drop 4).drop 2).reverse 1+
      exitCarry (((Q 47).drop 3).drop 2).reverse 1+
      exitCarry (((Q 49).drop 3).drop 2).reverse 0<10
  source43_one_zero_ports :
    exitCarry (((Q 43).drop 4).drop 2).reverse 0=1 →
      exitCarry (((Q 45).drop 4).drop 2).reverse 1=0 ∧
      exitCarry (((Q 47).drop 3).drop 2).reverse 1=0 ∧
      exitCarry (((Q 49).drop 3).drop 2).reverse 0=0
  source43_zero : exitCarry (((Q 43).drop 4).drop 2).reverse 0=0

structure U9SevenDLowFollowingOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDLowElevenZeroLateOriginalData Q B
  original_d : U9SevenFourthElevenZeroOneOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 35).drop 6).tail.headD 0=11 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=0 →
      U9SevenDLowFollowingCutData Q

theorem closing_b581_row107_u9_seven_d_low_following_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDLowFollowingOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_low_eleven_zero_late_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hOriginal := closing_b581_row107_u9_seven_fourth_eleven_zero_one_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2, original_d := hOriginal.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hEleven hFollowingZero
  have hPrior := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
    hEleven hFollowingZero
  have hLow := hPrior.phase46_48
  have hD := hLow.original
  have hRemaining := hOriginal.2.2.earlier.earlier.remaining X hThree
  have hLeading : SevenEightLeadingTrace Q := hRemaining.1.1.1.2.1
  have hSixty : ThreeSixtySourceTrace Q := hRemaining.1.1.1.1.1.1.2.2.2
  let N := (Q 49).drop 3
  let E := ((Q 49).drop 3).drop 2
  let e := exitCarry (((Q 43).drop 4).drop 2).reverse 0
  let y := exitCarry (((Q 45).drop 4).drop 2).reverse 1
  let b := exitCarry (((Q 47).drop 3).drop 2).reverse 1
  let r := exitCarry E.reverse 0
  have he : e≤1 := hLow.source43_port_bit
  have hy : y≤1 := hLow.source45_port_bit
  have hb : b≤1 := hLow.source47_port_bit
  have hr : r≤1 := exit_bound E.reverse 0 (by decide)
    (fun n hn => hLow.following49_bounded n (List.mem_reverse.mp hn))
  have hNWord : N=12::(5+4*e+2*y+b)::E := hLow.word49
  have hTailWord : N.tail=(5+4*e+2*y+b)::E := by
    simpa only [List.tail_cons] using congrArg List.tail hNWord
  have hNHead : N.headD 0=12 := by
    simpa only [List.headD_cons] using
      congrArg (fun A : List Nat => A.headD 0) hNWord
  have hThird : (Q 49).tail.tail.headD 0=12 := by
    simpa only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] using
      congrArg (fun A : List Nat => A.tail.tail.headD 0) hD.word49
  have hFourthWord : (Q 49).tail.tail.tail=N := by
    simpa only [List.cons_append,List.nil_append,List.tail_cons] using
      congrArg (fun A : List Nat => A.tail.tail.tail) hD.word49
  have hDrop : (Q 49).drop 4=N.tail := by
    have hx := congrArg (fun A : List Nat => A.drop 4) hD.word49
    rw [hNWord] at hx
    simp only [List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] at hx
    exact hx.trans hTailWord.symm
  have hFollowing := seven_eight_twelve_eleven_twelve_following Q hLeading hThird
    (by have hh : 11≤N.headD 0 := by omega
        simpa only [hFourthWord] using hh)
    (by have hh : N.headD 0≤12 := by omega
        simpa only [hFourthWord] using hh)
  have hNTail : bounded N.tail := fun n hn =>
    hD.target49_bounded n (List.mem_of_mem_tail hn)
  have hNTailBit : exitCarry N.tail.reverse 0≤1 := exit_bound N.tail.reverse 0
    (by decide) (fun n hn => hNTail n (List.mem_reverse.mp hn))
  have hDropBit : exitCarry ((Q 49).drop 4).reverse 0≤1 := by
    simpa only [hDrop] using hNTailBit
  have hReverse : exitCarry ((Q 49).drop 4).reverse 0=0 := by
    by_cases hZero : exitCarry ((Q 49).drop 4).reverse 0=0
    · exact hZero
    · have hOne : exitCarry ((Q 49).drop 4).reverse 0=1 := by omega
      exact False.elim (twelve_twelve_positive_following_impossible
        Q hFollowing.2 hSixty hNHead hOne)
  have hTailReverse : exitCarry N.tail.reverse 0=0 :=
    (congrArg (fun A : List Nat => exitCarry A.reverse 0) hDrop).symm.trans hReverse
  have hQuot : (5+4*e+2*y+b+r)/10=0 := by
    have hx := hTailReverse
    rw [hTailWord,List.reverse_cons,exit_append] at hx
    exact hx
  have hSum : 5+4*e+2*y+b+r<10 := by omega
  have hOnePorts : e=1 → y=0 ∧ b=0 ∧ r=0 := by
    intro hOne
    exact ⟨by omega,by omega,by omega⟩
  have hSourceZero : e=0 := by
    by_cases hZero : e=0
    · exact hZero
    · have hOne : e=1 := by omega
      obtain ⟨hyZero,hbZero,hrZero⟩ := hOnePorts hOne
      exact False.elim (source_one_zero_ports_impossible Q
        ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
        (((Q 40).drop 4).headD 0) hLow hOne hyZero hbZero hrZero)
  exact {
    earlier := hPrior
    leading := hLeading
    following := hFollowing.2
    sixty := hSixty
    following49_reverse := hReverse
    following_sum_lt_ten := hSum
    source43_one_zero_ports := hOnePorts
    source43_zero := hSourceZero }

end B581Row107U9SevenDLowFollowingPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowFollowingPhysical.closing_b581_row107_u9_seven_d_low_following_physical
