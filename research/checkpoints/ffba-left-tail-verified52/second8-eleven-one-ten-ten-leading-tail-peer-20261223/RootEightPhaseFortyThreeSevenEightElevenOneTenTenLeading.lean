import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenTen

/-! Same-word leading restrictions for the actual t10/fourth10 boundary.
Complete source draft; no native acceptance or whole-branch exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneTen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages


open PhaseFortyThreeSevenEightElevenOneTenPreimages
open PhaseFortyThreeSevenEightElevenOneTenTen
namespace PhaseFortyThreeSevenEightElevenOneTenTenLeading

private theorem aligned_zero_one_leading_scalar
    (v u c w : Nat) (hv : v≤18) (hu : u≤1) (hw : w≤1)
    (hvr : (v+u)/10=0) (hc : c=(v+1)%10+(v+u)%10)
    (hcr : (c+w)/10=1) :
    4≤v ∧ v≤9 ∧ 9≤c ∧ c≤18 ∧
      (c=9 → (v=4 ∨ v=9) ∧ u=0 ∧ w=1) := by
  have hv9 : v≤9 := by omega
  have hclo : 9≤c := by omega
  have hmodu : (v+u)%10=v+u := Nat.mod_eq_of_lt (by omega)
  have hm1 : (v+1)%10<10 := Nat.mod_lt _ (by decide)
  have hm2 : (v+u)%10<10 := Nat.mod_lt _ (by decide)
  have hchi : c≤18 := by omega
  have hvlo : 4≤v := by
    by_cases hh : 4≤v
    · exact hh
    · have hmod1 : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1,hmodu] at hc
      omega
  refine ⟨hvlo,hv9,hclo,hchi,?_⟩
  intro hc9
  have hw1 : w=1 := by omega
  by_cases hvlt : v<9
  · have hmod1 : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1,hmodu] at hc
    exact ⟨Or.inl (by omega),by omega,hw1⟩
  · exact ⟨Or.inr (by omega),by omega,hw1⟩

abbrev TenTenLeadingSources (V C : List Nat) : Prop :=
  C=aligned V 1 1 ∧ exitCarry V.reverse 1=0 ∧ exitCarry C.reverse 1=1 ∧
    V≠[] ∧ C≠[] ∧ 4≤V.headD 0 ∧ V.headD 0≤9 ∧
    9≤C.headD 0 ∧ C.headD 0≤18 ∧
    (C.headD 0=9 →
      (V.headD 0=4 ∨ V.headD 0=9) ∧
      exitCarry V.tail.reverse 1=0 ∧ exitCarry C.tail.reverse 1=1)

/-- The actual low1/high1 alignment is coupled to both actual reflected exits. -/
theorem aligned_ten_ten_leading_sources
    (V C : List Nat) (hV : bounded V) (hC : bounded C)
    (hVne : V≠[]) (hCword : C=aligned V 1 1)
    (hVr : exitCarry V.reverse 1=0) (hCr : exitCarry C.reverse 1=1) :
    TenTenLeadingSources V C := by
  obtain ⟨v,W,hVcons⟩ := List.exists_cons_of_ne_nil hVne
  have hCcons : C=((v+1)%10+(v+exitCarry W.reverse 1)%10)::
      aligned W ((v+1)/10) 1 := by
    have hh : C=aligned (v::W) 1 1 := by simpa only [hVcons] using hCword
    exact hh.trans (aligned_cons v W 1 1)
  have hCne : C≠[] := by
    intro hn
    have hbad := hCcons.symm.trans hn
    cases hbad
  have hv : V.headD 0≤18 := by
    have hh : v≤18 := hV v (by rw [hVcons]; exact List.mem_cons_self)
    simpa only [hVcons,List.headD_cons] using hh
  have hu := ffba_seven_even_tail_bound V 1 hV (by decide)
  have hw := ffba_seven_even_tail_bound C 1 hC (by decide)
  have hrv := ffba_seven_even_reverse_head V 1 hVne
  have hrc := ffba_seven_even_reverse_head C 1 hCne
  have hc := ffba_seven_even_aligned_head V C 1 1 hVne hCword
  have rows := aligned_zero_one_leading_scalar (V.headD 0)
    (exitCarry V.tail.reverse 1) (C.headD 0) (exitCarry C.tail.reverse 1)
    hv hu hw (hrv.symm.trans hVr) hc (hrc.symm.trans hCr)
  exact ⟨hCword,hVr,hCr,hVne,hCne,rows⟩

/-- The reflected leading zero fixes J.head9 when C.head9.
Both whole residuals and the actual F alignment remain in the result. -/
theorem nine_head_phase48_following
    (C J F S : List Nat) (hJ : bounded J) (hF : bounded F) (hS : bounded S)
    (hCne : C≠[]) (hSne : S≠[]) (hC9 : C.headD 0=9)
    (hJword : J=ninePhase46Tail C) (hJr : exitCarry J.reverse 1=0)
    (hFword : F=aligned J 1 1) (hFmap : twoPhase48Tail F=S++[4]) :
    J=ninePhase46Tail C ∧ F=aligned J 1 1 ∧ twoPhase48Tail F=S++[4] ∧
      J.headD 0=9 ∧ exitCarry J.tail.reverse 1=0 ∧ F.headD 0=9 ∧
      (S.headD 0=11 ∨ S.headD 0=12) ∧ exitCarry S.reverse 0=1 := by
  obtain ⟨c,W,hCcons⟩ := List.exists_cons_of_ne_nil hCne
  have hc9 : c=9 := by simpa only [hCcons,List.headD_cons] using hC9
  have hJ9 : J.headD 0=9 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hJword
    simpa only [hCcons,hc9,ninePhase46Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,Nat.reduceMod] using hh
  have hJne : J≠[] := by
    intro hn
    have hbad : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hJ9
    exact (by decide : (0:Nat)≠9) hbad
  have hJtail := ffba_seven_even_tail_bound J 1 hJ (by decide)
  have hJreverse := ffba_seven_even_reverse_head J 1 hJne
  have hJtail0 : exitCarry J.tail.reverse 1=0 := by
    rw [hJr,hJ9] at hJreverse
    omega
  have hF9 : F.headD 0=9 := by
    have hh := ffba_seven_even_aligned_head J F 1 1 hJne hFword
    simpa only [hJ9,hJtail0,Nat.reduceAdd,Nat.reduceMod] using hh
  have hFne : F≠[] := by
    intro hn
    have hbad : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hF9
    exact (by decide : (0:Nat)≠9) hbad
  have hfr := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hHead := ffba_seven_even_padded_head F S 0 0
    (2+exitCarry F.reverse 0) (2+exitCarry F 0) 4 hFne hSne hFmap
  have hSheads : S.headD 0=11 ∨ S.headD 0=12 := by
    simp only [hF9,Nat.add_zero,Nat.reduceMod] at hHead
    omega
  have hStail := ffba_seven_even_tail_bound S 0 hS (by decide)
  have hSreverse := ffba_seven_even_reverse_head S 0 hSne
  have hSr : exitCarry S.reverse 0=1 := by
    rcases hSheads with h11 | h12 <;> omega
  exact ⟨hJword,hFword,hFmap,hJ9,hJtail0,hF9,hSheads,hSr⟩

abbrev TenTenLeadingFacts (Q : Nat → List Nat) : Prop :=
  4≤(Q 45).tail.tail.tail.tail.tail.headD 0 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0≤9 ∧
    9≤(Q 46).tail.tail.tail.tail.headD 0 ∧
    (Q 46).tail.tail.tail.tail.headD 0≤18 ∧
    ((Q 46).tail.tail.tail.tail.headD 0=9 →
      ((Q 45).tail.tail.tail.tail.tail.headD 0=4 ∨
        (Q 45).tail.tail.tail.tail.tail.headD 0=9) ∧
      ((Q 49).tail.tail.tail.tail.headD 0=11 ∨
        (Q 49).tail.tail.tail.tail.headD 0=12) ∧
      exitCarry (Q 49).tail.tail.tail.tail.reverse 0=1)

/-- All facts are attached to the identical actual Q and complete boundary. -/
theorem ten_ten_boundary_leading
    (Q : Nat → List Nat) (hKeep : TenTenBoundaryTrace Q) :
    TenTenBoundaryTrace Q ∧ TenTenLeadingFacts Q := by
  obtain ⟨V,C,J,F,S,h45,h46,h47,h48,h49,hV,hC,hJ,hF,hS,
    hVne,hSne,hCword,hFword,hVf,hVr,hCr,hJf,hJr,hSf,hJword,hFmap,hBoundary⟩ := hKeep
  have hLeading := aligned_ten_ten_leading_sources V C hV hC hVne hCword hVr hCr
  obtain ⟨hCword',hVr',hCr',hVne',hCne,hvlo,hvhi,hclo,hchi,hc9⟩ := hLeading
  obtain ⟨c,W,hCcons⟩ := List.exists_cons_of_ne_nil hCne
  have hCactual : (Q 46).tail.tail.tail.tail.headD 0=C.headD 0 := by
    simp only [h46,hCcons,List.cons_append,List.tail_cons,List.headD_cons]
  refine ⟨hKeep,?_,?_,?_,?_,?_⟩
  · simpa only [h45,List.tail_cons] using hvlo
  · simpa only [h45,List.tail_cons] using hvhi
  · simpa only [hCactual] using hclo
  · simpa only [hCactual] using hchi
  · intro h9
    have hc : C.headD 0=9 := hCactual.symm.trans h9
    have hVcases := (hc9 hc).1
    have hFollowing := nine_head_phase48_following C J F S hJ hF hS
      hCne hSne hc hJword hJr hFword hFmap
    have hSheads := hFollowing.2.2.2.2.2.2.1
    have hSr := hFollowing.2.2.2.2.2.2.2
    refine ⟨?_,?_,?_⟩
    · simpa only [h45,List.tail_cons] using hVcases
    · simpa only [h49,List.tail_cons] using hSheads
    · simpa only [h49,List.tail_cons] using hSr


theorem returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary_leading
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  ((  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 →
      (ElevenOneTenPhase46JoinedTrace Q ∧ TenTenBoundaryTrace Q) ∧
      TenTenActualTerminals Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 → TenTenLeadingFacts Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 ho10
  exact (ten_ten_boundary_leading Q (hKeep.2 h11 hc1 ht10 ho10).1.2).2

theorem returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary_leading
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  ((  ((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 →
      (ElevenOneTenPhase46JoinedTrace Q ∧ TenTenBoundaryTrace Q) ∧
      TenTenActualTerminals Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 → TenTenLeadingFacts Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 ho10
  exact (ten_ten_boundary_leading Q (hKeep.2 h11 hc1 ht10 ho10).1.2).2

#print axioms aligned_ten_ten_leading_sources
#print axioms nine_head_phase48_following
#print axioms ten_ten_boundary_leading
#print axioms returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary_leading
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary_leading
end PhaseFortyThreeSevenEightElevenOneTenTenLeading
end UniformCapLeftTailDynamics
