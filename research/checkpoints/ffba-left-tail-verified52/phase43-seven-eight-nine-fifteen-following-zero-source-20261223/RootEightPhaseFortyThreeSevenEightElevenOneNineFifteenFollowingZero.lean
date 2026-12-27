import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenLateZero

/-! Necessary same-word following ports. The complete terminal maps and
both physical parent returns remain explicit. Source only. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineFifteen
open PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
open PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion
open PhaseFiftyFourTrailingRaw PhaseFortyThreeThreeTrailingSources
open PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenSixZeroLateEleven
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts
open PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
namespace PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero


macro "ffba_t9_following_zero_seven_two_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero.phase54_seven_two_factor))

macro "ffba_t9_following_zero_small_aligned" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero.small_aligned_large_scalar))

macro "ffba_t9_following_zero_high_reverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero.high_reverse_nonzero))

/-- Head15 forces the reverse-one outlet0 of the same following suffix.
Both actual reverse-zero ports of the complete phase54 cut are retained. -/
theorem ten_late_zero_fifteen_following_reverse_zero
    (G V B Z : List Nat) (hSources : TenLateZeroSources G V B Z)
    (hG : bounded G) (hGhead : G.headD 0=15) :
    exitCarry G.tail.reverse 1=0 := by
  obtain ⟨N,D,X,K,hVword,hBword,hNdef,hXdef,hN,hD,hX,hK,
    hDr0,hXr0,h54,hZword,hKne,hKhead,h56⟩ := hSources
  have hGne : G≠[] := by
    intro hn
    have hbad : (0:Nat)=15 := by simpa only [hn,List.headD_nil] using hGhead
    exact (by decide : (0:Nat)≠15) hbad
  obtain ⟨g,A,hGword0⟩ := List.exists_cons_of_ne_nil hGne
  have hg15 : g=15 := by simpa only [hGword0,List.headD_cons] using hGhead
  have hGword : G=15::A := by simpa only [hg15] using hGword0
  have hA : bounded A := by
    intro x hx
    exact hG x (by rw [hGword]; exact List.mem_cons_of_mem 15 hx)
  have hAr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  rcases ffba_t9_zero_bit_cases _ hAr with hAr0 | hAr1
  · simpa only [hGword,List.tail_cons] using hAr0
  · have hNword : N=12::aligned A 1 1 := by
      simpa only [hGword,aligned_cons,hAr1,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hNdef
    have hNne : N≠[] := by intro hn; rw [hNword] at hn; cases hn
    have hNhead : N.headD 0=12 := by simp only [hNword,List.headD_cons]
    have hNr1 : exitCarry N.reverse 0=1 :=
      (ffba_seven_even_reverse_head N 0 hNne).trans
        (ffba_t9_late_large_reverse_scalar _ _
          (by simpa only [hNhead] using (by decide : (10:Nat)≤12))
          (by simpa only [hNhead] using (by decide : (12:Nat)≤18))
          (ffba_seven_even_tail_bound N 0 hN (by decide)))
    have hNr : exitCarry N.reverse 0≤1 := by simpa only [hNr1] using (by decide : (1:Nat)≤1)
    have hfactor := ffba_t9_following_zero_seven_two_factor N hNr
    have hCut : List.zipWith (·+·) (digits N 0++[2+exitCarry N 0])
        ((2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)=D :=
      (List.cons.inj (hfactor.symm.trans h54)).2
    have hDhead : D.headD 0=5 := by
      have hh := congrArg (fun P : List Nat => P.headD 0) hCut
      rw [hNr1] at hh
      simpa only [hNword,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hh.symm
    have hDne : D≠[] := by
      intro hn
      have hbad : (0:Nat)=5 := by simpa only [hn,List.headD_nil] using hDhead
      exact (by decide : (0:Nat)≠5) hbad
    have hDtail := ffba_seven_even_tail_bound D 0 hD (by decide)
    have hXhead := ffba_seven_even_aligned_head D X 1 0 hDne hXdef
    have hXlo : 10≤X.headD 0 := by
      have hh := ffba_t9_following_zero_small_aligned 5 (exitCarry D.tail.reverse 0)
        (by decide) (by decide) hDtail
      simpa only [hDhead,hXhead] using hh
    have hXne : X≠[] := by
      intro hn
      have hbad : (10:Nat)≤0 := by simpa only [hn,List.headD_nil] using hXlo
      exact (by decide : ¬((10:Nat)≤0)) hbad
    have hbad : (X.headD 0+exitCarry X.tail.reverse 0)/10=0 :=
      (ffba_seven_even_reverse_head X 0 hXne).symm.trans hXr0
    exact False.elim (ffba_t9_following_zero_high_reverse _ _ hXlo hbad)


/-- The actual phase48 inlet1 after head9 gives leading output11 and
retains its complete terminal4 tail, including the variable final pad. -/
theorem phase48_nine_one_tail_factor
    (X : List Nat) (hXr : exitCarry X.reverse 0=1) :
    onePhase48Tail (9::X)=11::
      List.zipWith (·+·) (digits X 0++[2+exitCarry X 0])
        (0::(digits X.reverse 0).reverse) := by
  have hFr : exitCarry (9::X).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hXr,
      Nat.reduceAdd,Nat.reduceDiv]
  unfold onePhase48Tail
  rw [hFr,ffba_seven_six_zero_reverse_digits_cons 9 X 0]
  simp only [digits,exitCarry,hXr,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

theorem phase48_nine_one_following_head_bound
    (X A : List Nat) (hXr : exitCarry X.reverse 0=1) (hAne : A≠[])
    (h48 : onePhase48Tail (9::X)=(11::A)++[4]) : A.headD 0≤9 := by
  have hXne : X≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hXr
    exact (by decide : (0:Nat)≠1) hbad
  have hfactor := phase48_nine_one_tail_factor X hXr
  have hcut : List.zipWith (·+·) (digits X 0++[2+exitCarry X 0])
      (0::(digits X.reverse 0).reverse)=A++[4] := by
    exact (List.cons.inj (hfactor.symm.trans
      (by simpa only [List.cons_append] using h48))).2
  have hh : X.headD 0%10=A.headD 0 := by
    simpa only [Nat.add_zero] using
      ffba_seven_even_padded_head X A 0 0 0 (2+exitCarry X 0) 4
        hXne hAne hcut
  have hm : X.headD 0%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : (0:Nat)<10))
  simpa only [hh] using hm

private theorem small_head_reverse_one_nine
    (a r : Nat) (ha : a≤9) (hr : r≤1) (hq : (a+r)/10=1) :
    a=9 ∧ r=1 := by
  omega

/-- The full phase50 factor after the actual two source coefficients4,0.
The reflected inlet remains0; the trailing pad is not replaced by a constant. -/
theorem phase50_four_zero_tail_factor
    (D : List Nat) (hDr : exitCarry D.reverse 0≤1) :
    ninePhase50Tail (4::0::D)=4::4::
      List.zipWith (·+·) (digits D 0++[8+exitCarry D 0])
        (exitCarry D.reverse 0::(digits D.reverse 0).reverse) := by
  have h0r : exitCarry (0::D).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      ffba_t9_late_small_reverse_scalar 0 _ (by decide) hDr
  have h4r : exitCarry (4::0::D).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,h0r,
      Nat.reduceAdd,Nat.reduceDiv]
  unfold ninePhase50Tail
  rw [h4r,ffba_seven_six_zero_reverse_digits_cons 4 (0::D) 0,
    ffba_seven_six_zero_reverse_digits_cons 0 D 0]
  rcases ffba_t9_zero_bit_cases _ hDr with hDr0 | hDr1
  · simp only [digits,exitCarry,h0r,hDr0,List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
  · simp only [digits,exitCarry,h0r,hDr1,List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]


/-- The same complete phase48,50,52 words route source head11 with
following reverse-zero outlet1 to late head15 and following head at least16. -/
theorem eleven_source_reverse_one_late_fifteen
    (E D C F H X : List Nat)
    (hE : bounded E) (hD : bounded D) (hC : bounded C) (hF : bounded F)
    (hEne : E≠[]) (hCne : C≠[]) (hHne : H≠[])
    (hEhead : E.headD 0=11) (hEtail : exitCarry E.tail.reverse 0=1)
    (hXr : exitCarry X.reverse 0=1)
    (h48 : onePhase48Tail (9::X)=E++[4])
    (hDdef : D=aligned E 1 0) (hFdef : F=aligned C 0 1)
    (hCD : C.length=D.length) (hHF : H.length=F.length)
    (h50 : ninePhase50Tail D=C++[16]) (h52 : ninePhase52Tail F=H++[10]) :
    H.headD 0=15 ∧ 16≤H.tail.headD 0 := by
  obtain ⟨e,A,hEword0⟩ := List.exists_cons_of_ne_nil hEne
  have he11 : e=11 := by simpa only [hEword0,List.headD_cons] using hEhead
  have hEword : E=11::A := by simpa only [he11] using hEword0
  have hAr1 : exitCarry A.reverse 0=1 := by
    simpa only [hEword,List.tail_cons] using hEtail
  have hAne : A≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hAr1
    exact (by decide : (0:Nat)≠1) hbad
  have hA : bounded A := by
    intro x hx
    exact hE x (by rw [hEword]; exact List.mem_cons_of_mem 11 hx)
  have hAhi : A.headD 0≤9 := phase48_nine_one_following_head_bound X A
    hXr hAne (by simpa only [hEword] using h48)
  obtain ⟨a,U,hAword0⟩ := List.exists_cons_of_ne_nil hAne
  have hU : bounded U := by
    intro x hx
    exact hA x (by rw [hAword0]; exact List.mem_cons_of_mem a hx)
  have hUr : exitCarry U.reverse 0≤1 := exit_bound U.reverse 0 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have haq : (a+exitCarry U.reverse 0)/10=1 := by
    simpa only [hAword0,List.reverse_cons,exit_append,exitCarry] using hAr1
  have haBound : a≤9 := by simpa only [hAword0,List.headD_cons] using hAhi
  obtain ⟨ha9,hUr1⟩ := small_head_reverse_one_nine a _ haBound hUr haq
  have hAword : A=9::U := by simpa only [ha9] using hAword0
  let D1 := aligned U 1 0
  have hDword : D=4::0::D1 := by
    simpa only [hEword,hAword,aligned_cons,hAr1,hUr1,D1,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hDdef
  have hD1 : bounded D1 := by
    intro x hx
    exact hD x (by rw [hDword]; exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem 0 hx))
  have hD1r : exitCarry D1.reverse 0≤1 := exit_bound D1.reverse 0 (by decide)
    (fun x hx => hD1 x (List.mem_reverse.mp hx))
  have h50factor := phase50_four_zero_tail_factor D1 hD1r
  have h50cut : 4::4::
      List.zipWith (·+·) (digits D1 0++[8+exitCarry D1 0])
        (exitCarry D1.reverse 0::(digits D1.reverse 0).reverse)=C++[16] := by
    exact h50factor.symm.trans (by simpa only [hDword] using h50)
  obtain ⟨c,C0,hCword0⟩ := List.exists_cons_of_ne_nil hCne
  have hC0ne : C0≠[] := by
    intro hn
    have hh := hCD
    simp only [hCword0,hn,hDword,List.length_cons,List.length_nil] at hh
    have hbad : (0:Nat)=D1.length+1 := Nat.succ.inj hh
    cases hbad
  obtain ⟨c0,C1,hC0word⟩ := List.exists_cons_of_ne_nil hC0ne
  have hc4 : c=4 := by
    have hh := congrArg (fun P : List Nat => P.headD 0) h50cut
    simpa only [hCword0,List.cons_append,List.headD_cons] using hh.symm
  have hc04 : c0=4 := by
    have hh := congrArg (fun P : List Nat => P.tail.headD 0) h50cut
    simpa only [hCword0,hC0word,List.cons_append,List.tail_cons,List.headD_cons] using hh.symm
  have hCword : C=4::4::C1 := by simpa only [hc4,hc04,hC0word] using hCword0
  have hC1 : bounded C1 := by
    intro x hx
    exact hC x (by rw [hCword]; exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem 4 hx))
  have hC1r : exitCarry C1.reverse 1≤1 := exit_bound C1.reverse 1 (by decide)
    (fun x hx => hC1 x (List.mem_reverse.mp hx))
  have h4C1r : exitCarry (4::C1).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      ffba_t9_late_small_reverse_scalar 4 _ (by decide) hC1r
  let f := 8+exitCarry C1.reverse 1
  let F1 := aligned C1 0 1
  have hFword : F=8::f::F1 := by
    have hAdd : 4+(4+exitCarry C1.reverse 1)=8+exitCarry C1.reverse 1 :=
      (Nat.add_assoc 4 4 (exitCarry C1.reverse 1)).symm
    have hsmall : (4+exitCarry C1.reverse 1)%10=4+exitCarry C1.reverse 1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left hC1r 4) (by decide : (4:Nat)+1<10))
    simpa only [hCword,aligned_cons,h4C1r,hsmall,f,F1,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hAdd] using hFdef
  have hflo : 8≤f := Nat.le_add_right 8 _
  have hfhi : f≤9 := Nat.add_le_add_left hC1r 8
  have hFne : F≠[] := by intro hn; rw [hFword] at hn; cases hn
  have hFhead : F.headD 0=8 := by simp only [hFword,List.headD_cons]
  have hFr : exitCarry F.reverse 1=0 :=
    (ffba_seven_even_reverse_head F 1 hFne).trans
      (ffba_t9_late_small_reverse_scalar _ _
        (by simpa only [hFhead] using (by decide : (8:Nat)≤8))
        (ffba_seven_even_tail_bound F 1 hF (by decide)))
  have hHhead : H.headD 0=15 := by
    have hh := ffba_seven_even_padded_head F H 0 1 (7+exitCarry F.reverse 1)
      (4+exitCarry F 0) 10 hFne hHne h52
    simpa only [hFhead,hFr,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hh.symm
  obtain ⟨h,H0,hHword⟩ := List.exists_cons_of_ne_nil hHne
  have hH0ne : H0≠[] := by
    intro hn
    have hh := hHF
    simp only [hHword,hn,hFword,List.length_cons,List.length_nil] at hh
    have hbad : (0:Nat)=F1.length+1 := Nat.succ.inj hh
    cases hbad
  obtain ⟨h0,H1,hH0word⟩ := List.exists_cons_of_ne_nil hH0ne
  have hFtail : bounded (f::F1) := by
    intro x hx
    exact hF x (by rw [hFword]; exact List.mem_cons_of_mem 8 hx)
  have hFtailr : exitCarry (f::F1).reverse 1≤1 := exit_bound (f::F1).reverse 1 (by decide)
    (fun x hx => hFtail x (List.mem_reverse.mp hx))
  have hSecond : f%10+(8+exitCarry (f::F1).reverse 1)%10=h0 := by
    have hh := congrArg (fun P : List Nat => P.tail.headD 0) h52
    unfold ninePhase52Tail at hh
    rw [hFword,ffba_seven_six_zero_reverse_digits_cons 8 (f::F1) 1] at hh
    simpa only [hHword,hH0word,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using hh
  have hfmod : f%10=f :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hfhi (by decide : (9:Nat)<10))
  have h8mod : (8+exitCarry (f::F1).reverse 1)%10=
      8+exitCarry (f::F1).reverse 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left hFtailr 8) (by decide : (8:Nat)+1<10))
  have hSecondLo : 16≤h0 := by
    have hh : 16≤f+(8+exitCarry (f::F1).reverse 1) :=
      Nat.add_le_add hflo (Nat.le_add_right 8 _)
    have hEq : f+(8+exitCarry (f::F1).reverse 1)=h0 := by
      simpa only [hfmod,h8mod] using hSecond
    simpa only [hEq] using hh
  exact ⟨hHhead,by simpa only [hHword,hH0word,List.tail_cons,List.headD_cons] using hSecondLo⟩

/-- The actual fifth11 arm has reverse-zero outlet0 after that coefficient.
The contradiction joins the phase48 upper bound to the same full late word. -/
theorem nine_fifteen_fifth_eleven_reverse_zero
    (Q : Nat → List Nat) (hFollowing : NineFifteenFollowingOneTrace Q)
    (hEleven : (Q 49).tail.tail.tail.tail.headD 0=11) :
    NineFifteenFollowingOneTrace Q ∧
      exitCarry (Q 49).tail.tail.tail.tail.tail.reverse 0=0 := by
  have hKeep := hFollowing
  obtain ⟨hLeading,hJoin,h45ne,h45r,h46head,h47head,h48head,hHeadEq⟩ := hFollowing
  have hLate := eleven_one_nine_late_zero_sources Q hJoin
  obtain ⟨E,D,C,F,H,h49,h50,h51,h52,h53,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hEf,hEr,hCf,hCr,hHf,hHr,
    hDE,hCD,hFC,hHF,h50full,h50cut,h52full,h52cut⟩ := hJoin.2.2
  have hEhead : E.headD 0=11 := by
    simpa only [h49,List.tail_cons] using hEleven
  have hEtail := ffba_seven_even_tail_bound E 0 hE (by decide)
  rcases ffba_t9_zero_bit_cases _ hEtail with h0 | h1
  · exact ⟨hKeep,by simpa only [h49,List.tail_cons] using h0⟩
  · obtain ⟨hEarlier,hOpening,hBoundary,M,T,C48,J48,F48,R48,
      he44,he45,he46,he47,he48,he49,
      hM,hT,hC48,hJ48,hF48,hR48,hM9,hMr,hTne,hR48ne,
      hC48def,hJ48def,hF48def,h48map,hTr,hJ48r,hR48r,hF48r,
      hRaw,hRows,hT12,h45sixth⟩ := hLeading
    have hRsame : R48=E := by
      have hh := congrArg (fun P : List Nat => P.tail.tail.tail.tail)
        (he49.symm.trans h49)
      simpa only [List.tail_cons] using hh
    have hF48head : F48.headD 0=9 := by
      simpa only [he48,List.tail_cons] using h48head
    have hsum : 10+exitCarry F48.reverse 0=10+1 := by
      have hh := hHeadEq.symm.trans hEleven
      simpa only [he48,List.tail_cons,Nat.reduceAdd] using hh
    have hF48r1 : exitCarry F48.reverse 0=1 := Nat.add_left_cancel hsum
    have hF48ne : F48≠[] := by
      intro hn
      have hbad : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hF48head
      exact (by decide : (0:Nat)≠9) hbad
    obtain ⟨f,X,hF48word0⟩ := List.exists_cons_of_ne_nil hF48ne
    have hf9 : f=9 := by simpa only [hF48word0,List.headD_cons] using hF48head
    have hF48word : F48=9::X := by simpa only [hf9] using hF48word0
    have hX : bounded X := by
      intro x hx
      exact hF48 x (by rw [hF48word]; exact List.mem_cons_of_mem 9 hx)
    have hXr : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
      (fun x hx => hX x (List.mem_reverse.mp hx))
    have hquot : (9+exitCarry X.reverse 0)/10=1 := by
      simpa only [hF48word,List.reverse_cons,exit_append,exitCarry] using hF48r1
    have hXr1 : exitCarry X.reverse 0=1 := ffba_t9_zero_nine_reverse_one _ hXr hquot
    have h48 : onePhase48Tail (9::X)=E++[4] := by
      simpa only [hF48word,hRsame] using h48map
    have hHeads := eleven_source_reverse_one_late_fifteen E D C F H X
      hE hD hC hF hEne hCne hHne hEhead h1 hXr1 h48
      hDdef hFdef hCD hHF h50cut h52cut
    obtain ⟨hJoinKeep,V,B,hFull,hZero⟩ := hLate
    have hZeroH : TenLateZeroSources H V B (Q 57) := by
      simpa only [h53,List.tail_cons] using hZero
    have hTailZero := ten_late_zero_fifteen_following_reverse_zero
      H V B (Q 57) hZeroH hH hHeads.1
    have hHtailne : H.tail≠[] := by
      intro hn
      have hbad : (16:Nat)≤0 := by
        simpa only [hn,List.headD_nil] using hHeads.2
      exact (by decide : ¬((16:Nat)≤0)) hbad
    have hBad : (H.tail.headD 0+exitCarry H.tail.tail.reverse 1)/10=0 :=
      (ffba_seven_even_reverse_head H.tail 1 hHtailne).symm.trans hTailZero
    exact False.elim (ffba_t9_following_zero_high_reverse _ _
      (Nat.le_trans (by decide : (10:Nat)≤16) hHeads.2) hBad)

abbrev NineFifteenFollowingZeroTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenFollowingOneTrace Q ∧
    exitCarry (Q 49).tail.tail.tail.tail.tail.reverse 0=0

/-- Both actual fifth coefficients10 and11 retain the complete parent.
Only the same following reverse-zero outlet is selected. -/
theorem nine_fifteen_following_zero
    (Q : Nat → List Nat) (hFollowing : NineFifteenFollowingOneTrace Q) :
    NineFifteenFollowingZeroTrace Q := by
  have hKeep := hFollowing
  obtain ⟨hLeading,hJoin,h45ne,h45r,h46head,h47head,h48head,hHeadEq⟩ := hFollowing
  obtain ⟨hEarlier,hOpening,hBoundary,M,T,C48,J48,F48,R48,
    he44,he45,he46,he47,he48,he49,
    hM,hT,hC48,hJ48,hF48,hR48,hM9,hMr,hTne,hR48ne,
    hC48def,hJ48def,hF48def,h48map,hTr,hJ48r,hR48r,hF48r,
    hRaw,hRows,hT12,h45sixth⟩ := hLeading
  have hHead : (Q 49).tail.tail.tail.tail.headD 0=10+exitCarry F48.reverse 0 := by
    simpa only [he48,List.tail_cons] using hHeadEq
  rcases ffba_t9_zero_bit_cases _ hF48r with h0 | h1
  · have hTen : (Q 49).tail.tail.tail.tail.headD 0=10 := by
      simpa only [h0,Nat.add_zero] using hHead
    exact ⟨hKeep,(eleven_one_nine_fifth_ten_reverse_zero Q hJoin hTen).2⟩
  · have hEleven : (Q 49).tail.tail.tail.tail.headD 0=11 := by
      simpa only [h1,Nat.reduceAdd] using hHead
    exact nine_fifteen_fifth_eleven_reverse_zero Q hKeep hEleven

theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_following_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  (
  (((  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_following_one Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_following_zero Q (hKeep.2 h11 hone ht9 h15)

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_following_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  (
  (((  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_following_one Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_following_zero Q (hKeep.2 h11 hone ht9 h15)

#print axioms ten_late_zero_fifteen_following_reverse_zero
#print axioms phase48_nine_one_tail_factor
#print axioms phase48_nine_one_following_head_bound
#print axioms phase50_four_zero_tail_factor
#print axioms eleven_source_reverse_one_late_fifteen
#print axioms nine_fifteen_fifth_eleven_reverse_zero
#print axioms nine_fifteen_following_zero
#print axioms returning_phase43_seven_eight_eleven_one_nine_fifteen_following_zero
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_following_zero
end PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero
end UniformCapLeftTailDynamics
