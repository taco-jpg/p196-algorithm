import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources
import Lean.PrivateName

/-! The actual t9/coefficient15 right boundary. The complete phase48
map has low0/high0, while its aligned source has low1/high1.
Existing generic terminal scalars are reused without a physical K3 premise. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFiftyFourTrailingRaw PhaseFortyThreeThreeTrailingSources
open PhaseFortyThreeSevenEightElevenOneNineFifteen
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
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal

macro "ffba_nine_fifteen_terminal_snoc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
    `UniformCapLeftTailDynamics.PhaseFiftyFourTrailingRaw.nonempty_snoc))

macro "ffba_nine_fifteen_terminal_aligned_snoc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
    `UniformCapLeftTailDynamics.PhaseFiftyFourTrailingRaw.aligned_snoc))

macro "ffba_nine_fifteen_terminal_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
    `UniformCapLeftTailDynamics.PhaseFiftyFourTrailingRaw.residual_last_cell))

macro "ffba_nine_fifteen_terminal_scalar54" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
    `UniformCapLeftTailDynamics.PhaseFiftyFourTrailingRaw.phase54_trailing_scalar))

macro "ffba_nine_fifteen_terminal_scalar52" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources.phase52_trailing_scalar))

private theorem phase46_last_padding_upper (f c j : Nat)
    (hf : f≤1) (h : 4+f+(c+1)%10=j) : j≤14 := by
  have hm : (c+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem terminal_four_below_fifteen
    (s c v f : Nat) (hs : s≤14)
    (h : FiftyFourTrailingRows s c v f 4) :
    s=10 ∧ c=1 ∧ v=2 ∧ f=0 := by
  rcases h with h10 | h12 | h15
  · exact ⟨h10.1,h10.2.1,h10.2.2.1,h10.2.2.2.1⟩
  · exact False.elim ((by decide : (4:Nat)≠8) h12.2.2.2.2)
  · have hbad : (15:Nat)≤14 := by simpa only [h15.1] using hs
    exact False.elim ((by decide : ¬((15:Nat)≤14)) hbad)

/-- The complete empty source produces [14]; the nonempty case reuses
the generic last-cell identity with the real reflected inlet1. -/
theorem eighteen_phase46_last_upper
    (C J P : List Nat) (j : Nat) (hC : bounded C)
    (hmap : J=eighteenPhase46Tail C) (hJshape : J=P++[j]) : j≤14 := by
  by_cases hn : C=[]
  · have hj14 : j=14 := by
      have hh := congrArg (fun W : List Nat => W.reverse.headD 0) hmap
      simpa only [hJshape,hn,eighteenPhase46Tail,digits,exitCarry,
        List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    simpa only [hj14] using (by decide : (14:Nat)≤14)
  · obtain ⟨B,c,hCshape⟩ := ffba_nine_fifteen_terminal_snoc C hn
    have hf : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
    have hlast : 4+exitCarry C 1+(c+1)%10=j :=
      ffba_nine_fifteen_terminal_last B P c 1 1 (4+exitCarry C 1)
        (8+exitCarry C.reverse 1) j
        (by simpa only [eighteenPhase46Tail,hCshape] using hmap.symm.trans hJshape)
    exact phase46_last_padding_upper (exitCarry C 1) c j hf hlast

/-- The target terminal4 excludes empty F before extracting a last cell.
The actual phase48 low inlet is0, distinct from the source alignment's1. -/
theorem nine_fifteen_phase48_terminal_sources
    (C J F R : List Nat) (hC : bounded C) (hJ : bounded J) (hF : bounded F)
    (hJword : J=eighteenPhase46Tail C) (hJf : exitCarry J 1=1)
    (hFword : F=aligned J 1 1) (h48 : onePhase48Tail F=R++[4]) :
    J=eighteenPhase46Tail C ∧ F=aligned J 1 1 ∧ onePhase48Tail F=R++[4] ∧
      ∃ P A : List Nat, J=P++[10] ∧ F=A++[2] ∧
        A=aligned P 1 1 ∧ exitCarry P 1=1 ∧ exitCarry F 0=0 := by
  have hFne : F≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.reverse.headD 0) h48
    have hbad : (3:Nat)=4 := by
      simpa only [hn,onePhase48Tail,digits,exitCarry,List.reverse_append,
        List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    exact (by decide : (3:Nat)≠4) hbad
  have hJne : J≠[] := by
    intro hn
    apply hFne
    simpa only [hn,aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hFword
  obtain ⟨P,s,hJshape⟩ := ffba_nine_fifteen_terminal_snoc J hJne
  have hs14 : s≤14 := eighteen_phase46_last_upper C J P s hC hJword hJshape
  have hP : bounded P := by
    intro x hx
    apply hJ x
    rw [hJshape]
    exact List.mem_append_left _ hx
  let A := aligned P 1 ((s+1)/10)
  let v := (s+exitCarry P 1)%10+(s+1)%10
  have hFshape : F=A++[v] := by
    have hh := hFword
    rw [hJshape] at hh
    exact hh.trans (by simpa only [A,v] using
      (ffba_nine_fifteen_terminal_aligned_snoc P s 1 1))
  have hA : bounded A := by
    intro x hx
    apply hF x
    rw [hFshape]
    exact List.mem_append_left _ hx
  have hv : v≤18 := by
    apply hF v
    rw [hFshape]
    exact List.mem_append_right A List.mem_cons_self
  have hc : exitCarry P 1≤1 := exit_bound P 1 (by decide) hP
  have he : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hsource : (s+exitCarry P 1)/10=1 := by
    simpa only [hJshape,exit_append,exitCarry] using hJf
  have hf : exitCarry F 0=(v+exitCarry A 0)/10 := by
    simp only [hFshape,exit_append,exitCarry]
  have hterminal : 2+exitCarry F 0+v%10=4 := by
    have hh := ffba_nine_fifteen_terminal_last A R v 0 0
      (2+exitCarry F 0) (1+exitCarry F.reverse 0) 4
      (by simpa only [onePhase48Tail,hFshape] using h48)
    simpa only [Nat.add_zero] using hh
  have hrows := ffba_nine_fifteen_terminal_scalar54 s (exitCarry P 1) v
    (exitCarry A 0) (exitCarry F 0) 4
    (Nat.le_trans hs14 (by decide : (14:Nat)≤15)) hc hv he hsource rfl hf
    hterminal.symm (Or.inl rfl)
  obtain ⟨hs10,hc1,hv2,hf0⟩ := terminal_four_below_fifteen s (exitCarry P 1) v
    (exitCarry F 0) hs14 hrows
  refine ⟨hJword,hFword,h48,P,A,?_,?_,?_,hc1,hf0⟩
  · simpa only [hs10] using hJshape
  · simpa only [hv2] using hFshape
  · simp only [A,hs10,Nat.reduceAdd,Nat.reduceDiv]

/-- The accepted terminal10 scalar depends on the true final cells,
not on the different leading pad8 of this complete phase46 residual. -/
theorem eighteen_phase46_terminal_ten_sources
    (T C P : List Nat) (hT : bounded T) (hC : bounded C)
    (hTf : exitCarry T 0=1) (hCword : C=aligned T 0 1)
    (hmap : eighteenPhase46Tail C=P++[10]) :
    C=aligned T 0 1 ∧ eighteenPhase46Tail C=P++[10] ∧
      exitCarry T 0=1 ∧ Phase52TrailingSources T C := by
  have hTne : T≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hTf
    exact Nat.zero_ne_one hbad
  obtain ⟨H,t,hTshape⟩ := ffba_nine_fifteen_terminal_snoc T hTne
  have hH : bounded H := by
    intro x hx
    apply hT x
    rw [hTshape]
    exact List.mem_append_left _ hx
  have ht : t≤18 := by
    apply hT t
    rw [hTshape]
    exact List.mem_append_right H List.mem_cons_self
  let A := aligned H 0 ((t+1)/10)
  let c := (t+exitCarry H 0)%10+(t+1)%10
  have hCshape : C=A++[c] := by
    have hh := hCword
    rw [hTshape] at hh
    exact hh.trans (by simpa only [A,c] using
      (ffba_nine_fifteen_terminal_aligned_snoc H t 0 1))
  have hA : bounded A := by
    intro x hx
    apply hC x
    rw [hCshape]
    exact List.mem_append_left _ hx
  have hc : c≤18 := by
    apply hC c
    rw [hCshape]
    exact List.mem_append_right A List.mem_cons_self
  have hu : exitCarry H 0≤1 := exit_bound H 0 (by decide) hH
  have he : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hsource : (t+exitCarry H 0)/10=1 := by
    simpa only [hTshape,exit_append,exitCarry] using hTf
  have hf : exitCarry C 1=(c+exitCarry A 1)/10 := by
    simp only [hCshape,exit_append,exitCarry]
  have hterminal : 4+exitCarry C 1+(c+1)%10=10 :=
    ffba_nine_fifteen_terminal_last A P c 1 1 (4+exitCarry C 1)
      (8+exitCarry C.reverse 1) 10
      (by simpa only [eighteenPhase46Tail,hCshape] using hmap)
  have hrows := ffba_nine_fifteen_terminal_scalar52 t (exitCarry H 0) c
    (exitCarry A 1) (exitCarry C 1) ht hu hc he hsource rfl hf hterminal
  exact ⟨hCword,hmap,hTf,H,A,t,c,hTshape,hCshape,rfl,hrows⟩

abbrev NineFifteenTrailingSources (T C J F R : List Nat) : Prop :=
  C=aligned T 0 1 ∧ J=eighteenPhase46Tail C ∧ F=aligned J 1 1 ∧
    onePhase48Tail F=R++[4] ∧ exitCarry T 0=1 ∧ exitCarry J 1=1 ∧
    Phase52TrailingSources T C ∧
    ∃ P A : List Nat, J=P++[10] ∧ F=A++[2] ∧
      A=aligned P 1 1 ∧ exitCarry P 1=1 ∧ exitCarry F 0=0

/-- Both whole maps and actual source ports remain. This is a right-end
condition on the same words, not an exclusion of the coefficient15 arm. -/
theorem nine_fifteen_complete_trailing_sources
    (T C J F R : List Nat) (hT : bounded T) (hC : bounded C)
    (hJ : bounded J) (hF : bounded F) (hTf : exitCarry T 0=1)
    (hCword : C=aligned T 0 1) (hJword : J=eighteenPhase46Tail C)
    (hJf : exitCarry J 1=1) (hFword : F=aligned J 1 1)
    (h48 : onePhase48Tail F=R++[4]) :
    NineFifteenTrailingSources T C J F R := by
  have h48last := nine_fifteen_phase48_terminal_sources C J F R hC hJ hF
    hJword hJf hFword h48
  obtain ⟨P,A,hJshape,hFshape,hAword,hPf,hFf⟩ := h48last.2.2.2
  have h46last := eighteen_phase46_terminal_ten_sources T C P hT hC hTf
    hCword (hJword.symm.trans hJshape)
  exact ⟨hCword,hJword,hFword,h48,hTf,hJf,h46last.2.2.2,
    P,A,hJshape,hFshape,hAword,hPf,hFf⟩

abbrev NineFifteenTerminalTrace (Q : Nat → List Nat) : Prop :=
  ∃ T C J F R : List Nat,
    Q 45=8::9::5::15::8::T ∧ Q 46=(18::11::10::18::C)++[14] ∧
    Q 47=16::11::3::10::J ∧ Q 48=14::3::8::1::F ∧ Q 49=7::8::11::9::R ∧
    NineFifteenTrailingSources T C J F R ∧
    ((Q 45).getLastD 0=12 ∨ (Q 45).getLastD 0=16) ∧
    (Q 47).getLastD 0=10 ∧ (Q 48).getLastD 0=2

/-- The last cells belong to the identical physical Q45/Q47/Q48 words.
The complete boundary trace remains the first conjunct. -/
theorem nine_fifteen_boundary_trailing
    (Q : Nat → List Nat) (hBoundary : NineFifteenBoundaryTrace Q) :
    NineFifteenBoundaryTrace Q ∧ NineFifteenTerminalTrace Q := by
  refine ⟨hBoundary,?_⟩
  obtain ⟨T,C,J,F,R,h45,h46,h47,h48,h49,hT,hC,hJ,hF,hR,hTne,hRne,
    hCword,hFword,hTf,hTr,hJf,hJr,hRf,hRr,hJword,hFmap,hBoundaryRaw⟩ := hBoundary
  have hRaw := nine_fifteen_complete_trailing_sources T C J F R hT hC hJ hF
    hTf hCword hJword hJf hFword hFmap
  obtain ⟨P0,A0,t,c,hTshape,hCshape,hA0word,hRows⟩ := hRaw.2.2.2.2.2.2.1
  obtain ⟨P,A,hJshape,hFshape,hAword,hPf,hFf⟩ := hRaw.2.2.2.2.2.2.2
  have h45last : (Q 45).getLastD 0=t := by
    rw [h45,hTshape]
    change ((8::9::5::15::8::P0)++[t]).getLastD 0=t
    simp only [List.getLastD_concat]
  have h45set : (Q 45).getLastD 0=12 ∨ (Q 45).getLastD 0=16 := by
    rcases hRows with h12 | h16
    · exact Or.inl (h45last.trans h12.1)
    · exact Or.inr (h45last.trans h16.1)
  have h47last : (Q 47).getLastD 0=10 := by
    rw [h47,hJshape]
    change ((16::11::3::10::P)++[10]).getLastD 0=10
    simp only [List.getLastD_concat]
  have h48last : (Q 48).getLastD 0=2 := by
    rw [h48,hFshape]
    change ((14::3::8::1::A)++[2]).getLastD 0=2
    simp only [List.getLastD_concat]
  exact ⟨T,C,J,F,R,h45,h46,h47,h48,h49,hRaw,h45set,h47last,h48last⟩

theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_terminal
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  (  (  (  ((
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
      NineFifteenTerminalTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_phase46_two_rows_fifteen_boundary Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact (nine_fifteen_boundary_trailing Q (hKeep.2 h11 hone ht9 h15).2).2


theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_terminal
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  (  (  (  ((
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
      NineFifteenTerminalTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46_two_rows_fifteen_boundary Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact (nine_fifteen_boundary_trailing Q (hKeep.2 h11 hone ht9 h15).2).2

end PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal.eighteen_phase46_last_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal.nine_fifteen_phase48_terminal_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal.eighteen_phase46_terminal_ten_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal.nine_fifteen_complete_trailing_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal.nine_fifteen_boundary_trailing

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal.returning_phase43_seven_eight_eleven_one_nine_fifteen_terminal

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal.returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_terminal
