import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight

/-! Refine the same remaining X-prefix4,8 using the complete phase40 cut,
its terminal10 boundary, the actual aligned source, and the phase38 scan.
Every old whole-word and physical producer remains a literal conjunct.
This source is uncompiled. -/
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
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages
open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightFollowing

private theorem low_one_four_small_source
    (f c z : Nat) (hf : f≤18) (hc : c≤1) (hz : z≤5)
    (hcell : (f+1)%10+4+(f+c)/10=z) :
    (f=0 ∧ z=5) ∨ (f=9 ∧ z=4+c) := by
  have hset : f=0 ∨ f=9 := by omega
  rcases hset with rfl | rfl
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,by omega⟩

private theorem low_zero_high_zero_nine
    (u c f : Nat) (hu : u≤18) (hc : c≤1)
    (hquot : (u+c)/10=1)
    (hhead : u%10+(u+c)%10=f) (hf : f=0 ∨ f=9) :
    (u=10 ∧ c=0 ∧ f=0) ∨
      (u=9 ∧ c=1 ∧ f=9) ∨ (u=14 ∧ c=1 ∧ f=9) := by
  rcases hf with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · by_cases h9 : u=9
    · exact Or.inr (Or.inl ⟨h9,by omega,rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,rfl⟩)

private theorem fourteen_not_le_twelve : ¬(14:Nat)≤12 := by decide

private theorem four_remainder_ne_nil (B : List Nat) (i p : Nat) :
    phase40FourRemainder B i p≠[] := by
  cases B with
  | nil =>
    intro h
    have hh : ([4+i+p] : List Nat)=[] := h
    cases hh
  | cons b A =>
    rw [phase40_four_remainder_cons]
    exact List.cons_ne_nil _ _

/-- The actual low1/high1 phase40 word has source head0 or9. Its singleton
source gives [5,5], so the complete terminal10 equation requires both
remaining source and remaining target to be nonempty. -/
theorem phase40_four_low_one_following
    (F Z : List Nat) (hF : bounded F) (hZ : bounded Z)
    (hFne : F≠[]) (hZne : Z≠[]) (hZupper : Z.headD 0≤5)
    (hcut : phase40FourRemainder F 1 (4+exitCarry F.reverse 1)=Z++[10]) :
    ∃ (f z : Nat) (G W : List Nat),
      F=f::G ∧ Z=z::W ∧ bounded G ∧ bounded W ∧ G≠[] ∧ W≠[] ∧
      ((f=0 ∧ z=5) ∨ (f=9 ∧ z=4+exitCarry G.reverse 1)) ∧
      phase40FourRemainder G ((f+1)/10)
        ((f+exitCarry G.reverse 1)%10)=W++[10] := by
  obtain ⟨f,G,hFshape⟩ := List.exists_cons_of_ne_nil hFne
  obtain ⟨z,W,hZshape⟩ := List.exists_cons_of_ne_nil hZne
  have hf : f≤18 := hF f (by rw [hFshape]; exact List.mem_cons_self)
  have hG : bounded G := fun x hx =>
    hF x (by rw [hFshape]; exact List.mem_cons_of_mem f hx)
  have hW : bounded W := fun x hx =>
    hZ x (by rw [hZshape]; exact List.mem_cons_of_mem z hx)
  have hc : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hz : z≤5 := by simpa only [hZshape,List.headD_cons] using hZupper
  have hmap : phase40FourRemainder (f::G) 1
      (4+exitCarry (f::G).reverse 1)=(z::W)++[10] := by
    simpa only [hFshape,hZshape] using hcut
  have he := List.cons.inj
    ((phase40_four_remainder_cons f G 1
      (4+exitCarry (f::G).reverse 1)).symm.trans hmap)
  have hcell : (f+1)%10+4+(f+exitCarry G.reverse 1)/10=z := by
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using he.1
  have hrows := low_one_four_small_source f (exitCarry G.reverse 1) z
    hf hc hz hcell
  have hfset : f=0 ∨ f=9 := hrows.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hGne : G≠[] := by
    intro hn
    have hsingle : phase40FourRemainder [f] 1
        (4+exitCarry ([f] : List Nat).reverse 1)=[5,5] := by
      rcases hfset with rfl | rfl <;> rfl
    have hbad : ([5,5] : List Nat)=Z++[10] := hsingle.symm.trans
      (by simpa only [hFshape,hn] using hcut)
    have hlast : some (5:Nat)=some 10 := by
      simpa only [List.getLast?_cons_cons,List.getLast?_singleton,List.getLast?_concat]
        using congrArg (fun A : List Nat => A.getLast?) hbad
    have hnat : (5:Nat)=10 := congrArg (fun a : Option Nat => a.getD 0) hlast
    exact (by decide : (5:Nat)≠10) hnat
  have hWne : W≠[] := by
    intro hn
    obtain ⟨g,A,hGshape⟩ := List.exists_cons_of_ne_nil hGne
    have hbad : phase40FourRemainder A ((g+(f+1)/10)/10)
        ((g+exitCarry A.reverse 1)%10)=[] := by
      simpa only [hGshape,phase40_four_remainder_cons,hn,List.nil_append,
        List.tail_cons,List.tail_nil] using congrArg List.tail he.2
    exact four_remainder_ne_nil A ((g+(f+1)/10)/10)
      ((g+exitCarry A.reverse 1)%10) hbad
  exact ⟨f,z,G,W,hFshape,hZshape,hG,hW,hGne,hWne,hrows,he.2⟩

/-- Five calls to the existing normal scan preserve the same complete
phase38 word. The last state has base2, hence the actual following head
is at most12 even when the remaining source is empty. -/
theorem phase38_prefix_ten_eleven_six_upper
    (R U : List Nat) (hR : bounded R) (hUne : U≠[])
    (hmap : PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::11::6::U) :
    PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::11::6::U ∧
      U.headD 0≤12 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    ffba_middle_four_three_scan_start (exitCarry R.reverse 0)
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::10::11::6::U := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    ffba_middle_four_three_scan_step R (6::10::11::6::U)
      1 (7+exitCarry R.reverse 0) 8 11 hR (by decide)
      (by intro hn; cases hn) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    ffba_middle_four_three_scan_step A0 (10::11::6::U)
      i1 p1 3 6 hA0 hi1 (by intro hn; cases hn) hs1
      (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    ffba_middle_four_three_scan_step A1 (11::6::U)
      i2 p2 3 10 hA1 hi2 (by intro hn; cases hn) hs2
      (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=7+exitCarry A2.reverse 0 := hstate3
  obtain ⟨a3,A3,hR3,hA3,hi4,hcut4,hstate4⟩ :=
    ffba_middle_four_three_scan_step A2 (6::U)
      i3 p3 7 11 hA2 hi3 (by intro hn; cases hn) hs3
      (by decide) (by decide) hcut3.symm
  let i4 := (a3+i3)/10
  let p4 := (a3+exitCarry A3.reverse 0)%10
  have hs4 : p4+i4=4+exitCarry A3.reverse 0 := hstate4
  obtain ⟨a4,A4,hR4,hA4,hi5,hcut5,hstate5⟩ :=
    ffba_middle_four_three_scan_step A3 U
      i4 p4 4 6 hA3 hi4 hUne hs4
      (by decide) (by decide) hcut4.symm
  let i5 := (a4+i4)/10
  let p5 := (a4+exitCarry A4.reverse 0)%10
  have hs5 : p5+i5=2+exitCarry A4.reverse 0 := hstate5
  have hu := ffba_middle_four_three_scan_upper A4 i5 p5 2 hA4 hs5
  exact ⟨hmap,by simpa only [←hcut5] using hu⟩

private theorem aligned_source_nonempty
    (A G : List Nat) (i : Nat) (hGne : G≠[]) (hword : G=aligned A i 1) :
    A≠[] := by
  intro hn
  have hh : G=[] := by
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left] using hword
  exact hGne hh

/-- These are correlated prefixes of the identical U and G. The two
different alignment inlets are retained in the corresponding rows. -/
def FourEightFollowingRows (U G A : List Nat) (d f : Nat) : Prop :=
  (d=3 ∧ f=0 ∧ U=10::A ∧ exitCarry A.reverse 1=0 ∧ G=aligned A 1 1) ∨
  (d=3 ∧ f=9 ∧ U=9::A ∧ exitCarry A.reverse 1=1 ∧ G=aligned A 0 1) ∨
  (d=12 ∧ f=0 ∧ U=9::A ∧ exitCarry A.reverse 1=1 ∧ G=aligned A 1 1) ∨
  (d=12 ∧ f=9 ∧ U=14::A ∧ exitCarry A.reverse 1=0 ∧ G=aligned A 1 1)

/-- Pull the actual phase40 source head back through its actual U alignment.
The low0/head14 alternative is excluded by the same phase38 word, using
the existing generic scan transitions. -/
theorem phase38_four_eight_aligned_following
    (R38 P U F G : List Nat) (d f : Nat)
    (h38 : bounded R38) (hU : bounded U) (hUne : U≠[])
    (hUr : exitCarry U.reverse 1=1) (hGne : G≠[])
    (hFshape : F=f::G) (hf : f=0 ∨ f=9)
    (hRows : (d=3 ∧ P=11::6::U ∧ F=aligned U 0 1) ∨
      (d=12 ∧ P=15::16::U ∧ F=aligned U 1 1))
    (hMap38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P) :
    ∃ A, bounded A ∧ A≠[] ∧ FourEightFollowingRows U G A d f := by
  rcases hRows with h3 | h12
  · have hMap : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::11::6::U := by
      simpa only [h3.2.1] using hMap38
    have hUpper := (phase38_prefix_ten_eleven_six_upper R38 U h38 hUne hMap).2
    obtain ⟨u,A,hUshape⟩ := List.exists_cons_of_ne_nil hUne
    have hu : u≤18 := hU u (by rw [hUshape]; exact List.mem_cons_self)
    have hA : bounded A := fun x hx =>
      hU x (by rw [hUshape]; exact List.mem_cons_of_mem u hx)
    have hc : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hquot : (u+exitCarry A.reverse 1)/10=1 := by
      simpa only [hUshape,List.reverse_cons,exit_append,exitCarry] using hUr
    have hAligned : aligned (u::A) 0 1=f::G := by
      simpa only [hUshape] using h3.2.2.symm.trans hFshape
    have he := List.cons.inj ((aligned_cons u A 0 1).symm.trans hAligned)
    have hhead : u%10+(u+exitCarry A.reverse 1)%10=f := by
      simpa only [Nat.add_zero] using he.1
    have hChoices := low_zero_high_zero_nine u (exitCarry A.reverse 1) f
      hu hc hquot hhead hf
    rcases hChoices with h10 | h9 | h14
    · have hGword : G=aligned A 1 1 := by
        simpa only [h10.1,Nat.add_zero,Nat.reduceDiv] using he.2.symm
      have hAne := aligned_source_nonempty A G 1 hGne hGword
      exact ⟨A,hA,hAne,Or.inl ⟨h3.1,h10.2.2,
        by simpa only [h10.1] using hUshape,h10.2.1,hGword⟩⟩
    · have hGword : G=aligned A 0 1 := by
        simpa only [h9.1,Nat.add_zero,Nat.reduceDiv] using he.2.symm
      have hAne := aligned_source_nonempty A G 0 hGne hGword
      exact ⟨A,hA,hAne,Or.inr (Or.inl ⟨h3.1,h9.2.2,
        by simpa only [h9.1] using hUshape,h9.2.1,hGword⟩)⟩
    · have hbad : (14:Nat)≤12 := by
        simpa only [hUshape,h14.1,List.headD_cons] using hUpper
      exact False.elim (fourteen_not_le_twelve hbad)
  · rcases hf with hf0 | hf9
    · obtain ⟨u,A,hUshape⟩ := List.exists_cons_of_ne_nil hUne
      have hu : u≤18 := hU u (by rw [hUshape]; exact List.mem_cons_self)
      have hA : bounded A := fun x hx =>
        hU x (by rw [hUshape]; exact List.mem_cons_of_mem u hx)
      have hc : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hAligned : aligned (u::A) 1 1=0::G := by
        simpa only [hUshape,hf0] using h12.2.2.symm.trans hFshape
      have he := List.cons.inj ((aligned_cons u A 1 1).symm.trans hAligned)
      have hChoice := ffba_middle_four_eight_aligned_zero u (exitCarry A.reverse 1)
        hu hc he.1
      have hGword : G=aligned A 1 1 := by
        simpa only [hChoice.1,Nat.reduceAdd,Nat.reduceDiv] using he.2.symm
      have hAne := aligned_source_nonempty A G 1 hGne hGword
      exact ⟨A,hA,hAne,Or.inr (Or.inr (Or.inl ⟨h12.1,hf0,
        by simpa only [hChoice.1] using hUshape,hChoice.2,hGword⟩))⟩
    · have hAligned : 9::G=aligned U 1 1 := by
        simpa only [hf9] using hFshape.symm.trans h12.2.2
      obtain ⟨A,hUshape,hA,hAne,hAr,hGword,hGnonempty⟩ :=
        aligned_nine_high_preimage U G hU hUr hAligned
      exact ⟨A,hA,hAne,Or.inr (Or.inr (Or.inr
        ⟨h12.1,hf9,hUshape,hAr,hGword⟩))⟩

def FourEightFollowingTrace (P D X N R38 R : List Nat) : Prop :=
  ∃ (d : Nat) (U F Z H : List Nat),
    D=d::14::F ∧ X=4::8::Z ∧ N=12::8::16::H ∧
    bounded U ∧ bounded F ∧ bounded Z ∧ bounded H ∧
    U≠[] ∧ F≠[] ∧ Z≠[] ∧
    exitCarry U.reverse 1=1 ∧ exitCarry Z.reverse 1=0 ∧
    H=aligned Z 0 1 ∧ 4≤Z.headD 0 ∧ Z.headD 0≤5 ∧
    ((d=3 ∧ P=11::6::U ∧ F=aligned U 0 1) ∨
     (d=12 ∧ P=15::16::U ∧ F=aligned U 1 1)) ∧
    phase40FourRemainder F 1 (4+exitCarry F.reverse 1)=Z++[10] ∧
    phase42FourEightRemainder H=R++[4] ∧
    PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P ∧
    ∃ (f z : Nat) (A G W : List Nat),
      F=f::G ∧ Z=z::W ∧ bounded A ∧ bounded G ∧ bounded W ∧
      A≠[] ∧ G≠[] ∧ W≠[] ∧
      ((f=0 ∧ z=5) ∨ (f=9 ∧ z=4+exitCarry G.reverse 1)) ∧
      FourEightFollowingRows U G A d f ∧
      phase40FourRemainder G ((f+1)/10)
        ((f+exitCarry G.reverse 1)%10)=W++[10]

/-- Retain the complete old record and refine its identical witnesses. -/
theorem phase38_phase40_four_eight_following_sources
    (P D X N R38 R : List Nat) (h38 : bounded R38)
    (hTrace : FourEightSourceTrace P D X N R38 R) :
    FourEightSourceTrace P D X N R38 R ∧
      FourEightFollowingTrace P D X N R38 R := by
  have hKeep := hTrace
  obtain ⟨d,U,F,Z,H,hDshape,hXshape,hNshape,hU,hF,hZ,hH,hUne,hFne,hZne,
    hUr,hZr,hHword,hZlower,hZupper,hRows,hCut40,hCut42,hMap38⟩ := hTrace
  obtain ⟨f,z,G,W,hFshape,hZshape,hG,hW,hGne,hWne,hSourceRows,hCutG⟩ :=
    phase40_four_low_one_following F Z hF hZ hFne hZne hZupper hCut40
  have hf : f=0 ∨ f=9 :=
    hSourceRows.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨A,hA,hAne,hFollowingRows⟩ :=
    phase38_four_eight_aligned_following R38 P U F G d f h38 hU hUne hUr
      hGne hFshape hf hRows hMap38
  exact ⟨hKeep,⟨d,U,F,Z,H,hDshape,hXshape,hNshape,hU,hF,hZ,hH,hUne,hFne,hZne,
    hUr,hZr,hHword,hZlower,hZupper,hRows,hCut40,hCut42,hMap38,
    f,z,A,G,W,hFshape,hZshape,hA,hG,hW,hAne,hGne,hWne,hSourceRows,
    hFollowingRows,hCutG⟩⟩

abbrev MiddleThirteenTenFourEightFollowingFacts (Q : Nat → List Nat) : Prop :=
  (Q 41).tail.tail.tail.headD 0=4 →
    ∃ (P D X N R38 R : List Nat),
      Q 38=R38++[8] ∧ Q 39=11::6::10::P ∧ Q 40=2::14::1::D ∧
      Q 41=10::7::6::X ∧ Q 42=1::15::N ∧ Q 43=6::7::9::11::15::R ∧
      bounded R38 ∧ bounded P ∧ bounded D ∧ bounded X ∧ bounded N ∧ bounded R ∧
      R≠[] ∧ exitCarry R.reverse 0=0 ∧ exitCarry P.reverse 1=1 ∧ D=aligned P 1 1 ∧
      phase40FourteenTail 1 D=X++[10] ∧ N=aligned (6::X) 0 1 ∧
      phase42AfterFifteen N=(9::11::15::R)++[4] ∧
      FourEightFollowingTrace P D X N R38 R

/-- Every prior whole-word producer remains first. The refinement uses
the same actual Q38 through Q43 suffixes supplied by that producer. -/
theorem middle_thirteen_ten_four_eight_following_sources
    (Q : Nat → List Nat)
    (hKeep : ((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) :
    (((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q := by
  refine ⟨hKeep,?_⟩
  intro hFour
  obtain ⟨P,D,X,N,R38,R,hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,
    hR38,hP,hD,hX,hN,hR,hRne,hRzero,hPr,hDword,h40,hNword,h42,hTrace⟩ :=
      hKeep.2 hFour
  have hNew := phase38_phase40_four_eight_following_sources
    P D X N R38 R hR38 hTrace
  exact ⟨P,D,X,N,R38,R,hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,
    hR38,hP,hD,hX,hN,hR,hRne,hRzero,hPr,hDword,h40,hNword,h42,hNew.2⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
(
(
(
(
(
(
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
        MiddleThirteenTenFourThreeFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      ((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
        MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_following_sources Q
    (old.2 h11 hr hMid h13 hTen)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
(
(
(
(
(
(
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
        MiddleThirteenTenFourThreeFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      ((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
        MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_following_sources Q
    (old.2 h11 hr hMid h13 hTen)

#print axioms phase40_four_low_one_following
#print axioms phase38_prefix_ten_eleven_six_upper
#print axioms phase38_four_eight_aligned_following
#print axioms phase38_phase40_four_eight_following_sources
#print axioms middle_thirteen_ten_four_eight_following_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_following
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_following

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightFollowing
end UniformCapLeftTailDynamics
