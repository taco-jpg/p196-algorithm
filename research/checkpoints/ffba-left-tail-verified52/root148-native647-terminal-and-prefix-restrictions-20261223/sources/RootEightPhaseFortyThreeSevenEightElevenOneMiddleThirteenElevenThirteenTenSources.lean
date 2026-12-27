import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion

/-! Correlated actual u10 sources after the complete phase39 prefix exclusion.
The complete phase38 residual and phase40 terminal10 are joined on the same
word. Both prior physical producers and the phase42 terminal4 remain intact.
Source-only; independent source review and native verification are pending. -/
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

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources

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
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseEightSixteenPrefix

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase44ZeroHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase42HeadResidues

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
open ShiftedNinePadTwo

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources
open PhaseEighteenPrefix

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion

def ThirteenTenSourceRows (a r g q w t : Nat) : Prop :=
  (a=13 ∧ r=0 ∧ g=7 ∧ w=9 ∧ t=1) ∨
  (a=13 ∧ r=1 ∧ g=8 ∧ w=10) ∨
  (a=14 ∧ r=0 ∧ g=9 ∧ w=11+q)

private theorem thirteen_ten_source_rows_scalar
    (a r g q w t : Nat) (ha : a≤15)
    (hr : r≤1) (hq : q≤1) (ht : t≤1)
    (hAr : (a+r)/10=1)
    (hg : g=(a+1)%10+(a+r)%10)
    (hw : w=g%10+(2+(g+q)/10)%10)
    (hWr : (w+t)/10=1) :
    ThirteenTenSourceRows a r g q w t ∧
      (a+1)/10=1 ∧ (r=1 → g=8) := by
  have ha9 : 9≤a := by omega
  have haSet : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 := by omega
  have hrSet : r=0 ∨ r=1 := by omega
  have hqSet : q=0 ∨ q=1 := by omega
  have htSet : t=0 ∨ t=1 := by omega
  rcases haSet with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrSet with rfl | rfl <;>
    rcases hqSet with rfl | rfl <;>
    rcases htSet with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hg
  all_goals rcases hg with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hw
  all_goals rcases hw with rfl
  all_goals (simp [ThirteenTenSourceRows] at hAr hWr ⊢ <;>
    (first | decide | omega))

private theorem two_carry_quotient (r : Nat) (hr : r≤1) :
    (2+r)/10=0 := by
  omega

theorem thirteen_ten_phase40_length (d : Nat) (G : List Nat) :
    (elevenFollowingPhase40 d G).length=G.length+1 := by
  simp only [elevenFollowingPhase40,List.length_zipWith,List.length_append,
    List.length_cons,List.length_nil,digits_length,List.length_reverse,
    Nat.reduceAdd,Nat.min_self]

/-- The first actual phase40 cell is removed without dropping its final pad. -/
theorem thirteen_ten_phase40_two_factor (G : List Nat) (hG : bounded G) :
    elevenFollowingPhase40 8 (2::G)=10::elevenFollowingPhase40 2 G := by
  have hr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hdiv := two_carry_quotient (exitCarry G.reverse 1) hr
  unfold elevenFollowingPhase40
  rw [ffba_seven_eight_reverse_digits_cons 2 G 1] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,hdiv,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero]

/-- The next residual has low inlet g/10 and the same reflected inlet1. -/
theorem thirteen_ten_phase40_cons_factor (g : Nat) (H : List Nat) :
    elevenFollowingPhase40 2 (g::H)=
      (g%10+(2+(g+exitCarry H.reverse 1)/10)%10)::
        elevenFollowingPhase40 g H := by
  unfold elevenFollowingPhase40
  rw [ffba_seven_eight_reverse_digits_cons g H 1] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero]

/-- The empty A case gives final coefficient7, while the full target ends10. -/
theorem thirteen_ten_source_ne_nil
    (A G W : List Nat)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h40 : elevenFollowingPhase40 8 (2::G)=(10::W)++[10]) : A≠[] := by
  intro hnil
  have hGnil : G=[] := hGword.trans (by rw [hnil] <;> rfl)
  have hsmall : elevenFollowingPhase40 8 (2::G)=[10,7] := by
    rw [hGnil] <;> rfl
  have hlast := congrArg (fun X : List Nat => X.reverse.headD 0)
    (hsmall.symm.trans h40)
  have hbad : (7:Nat)=10 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.headD_cons] using hlast
  exact (by decide : (7:Nat)≠10) hbad

/-- Two more genuine phase38 cells leave base5, on the exact remaining A.
The complete residual is retained even when its remaining source is empty. -/
theorem phase38_thirteen_ten_complete_remainder
    (S A : List Nat) (hS : bounded S) (hAne : A≠[])
    (h38 : phase8Prefix S 8=11::6::11::13::10::A) :
    ∃ D i p, bounded D ∧ i≤1 ∧ A=phase38Scan D i p ∧
      p+i=5+exitCarry D.reverse 0 ∧ A.headD 0≤15 := by
  obtain ⟨D0,i0,p0,hD0,hi0,hcut0,hstate0⟩ :=
    phase38_eleven_six_eleven_state S (13::10::A) hS
      (by intro hn; cases hn) h38
  obtain ⟨a0,D1,hD0word,hD1,hi1,hcut1,hstate1⟩ :=
    o17_scan_normal_step D0 (10::A) i0 p0 8 13 hD0 hi0
      (by intro hn; cases hn) hstate0 (by decide) (by decide) hcut0.symm
  obtain ⟨a1,D2,hD1word,hD2,hi2,hcut2,hstate2⟩ :=
    o17_scan_normal_step D1 A ((a0+i0)/10)
      ((a0+exitCarry D1.reverse 0)%10) 5 10 hD1 hi1 hAne
      hstate1 (by decide) (by decide) hcut1.symm
  have hu := t16_phase38_head_upper D2 ((a1+(a0+i0)/10)/10)
    ((a1+exitCarry D2.reverse 0)%10) 5 hD2 hstate2
  refine ⟨D2,((a1+(a0+i0)/10)/10),
    ((a1+exitCarry D2.reverse 0)%10),hD2,hi2,hcut2,hstate2,?_⟩
  simpa only [←hcut2,Nat.reduceAdd] using hu

/-- The actual phase38 upper bound and complete phase40 terminal10 force
correlated heads13/14. Both new suffixes are nonempty; the singleton
A=[13] border would instead give the forbidden terminal13. -/
theorem thirteen_ten_same_word_sources
    (A G W : List Nat) (hA : bounded A) (hG : bounded G) (hW : bounded W)
    (hAr : exitCarry A.reverse 1=1) (hWr : exitCarry W.reverse 1=1)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hUpper : A.headD 0≤15)
    (h40 : elevenFollowingPhase40 8 (2::G)=(10::W)++[10]) :
    ∃ (a : Nat) (B : List Nat) (g : Nat) (H : List Nat)
      (w : Nat) (C : List Nat),
      A=a::B ∧ G=g::H ∧ W=w::C ∧
      bounded B ∧ bounded H ∧ bounded C ∧ B≠[] ∧ C≠[] ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
      ThirteenTenSourceRows a (exitCarry B.reverse 1) g
        (exitCarry H.reverse 1) w (exitCarry C.reverse 1) ∧
      (a+1)/10=1 ∧
      elevenFollowingPhase40 2 (g::H)=(w::C)++[10] ∧
      elevenFollowingPhase40 g H=C++[10] := by
  have hAne := thirteen_ten_source_ne_nil A G W hGword h40
  obtain ⟨a,B,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := fun z hz =>
    hA z (by rw [hAword]; exact List.mem_cons_of_mem a hz)
  have ha : a≤15 := by simpa only [hAword,List.headD_cons] using hUpper
  have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hArith : (a+exitCarry B.reverse 1)/10=1 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry] using hAr
  let g := (a+1)%10+(a+exitCarry B.reverse 1)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 1
  have hGshape : G=g::H := by
    simpa only [hAword,aligned_cons,g,H] using hGword
  have hH : bounded H := fun z hz =>
    hG z (by rw [hGshape]; exact List.mem_cons_of_mem g hz)
  have hq : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hcut : elevenFollowingPhase40 2 G=W++[10] := by
    have hc := (thirteen_ten_phase40_two_factor G hG).symm.trans h40
    simpa only [List.cons_append,List.cons.injEq] using hc
  have hlength : G.length=W.length := by
    apply Nat.add_right_cancel
    simpa only [thirteen_ten_phase40_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] using congrArg List.length hcut
  have hWne : W≠[] := by
    intro hn
    have hGzero : G.length=0 := by simpa only [hn,List.length_nil] using hlength
    have hGnil : G=[] := List.length_eq_zero.mp hGzero
    have hbad : g::H=[] := hGshape.symm.trans hGnil
    cases hbad
  obtain ⟨w,C,hWword⟩ := List.exists_cons_of_ne_nil hWne
  have hC : bounded C := fun z hz =>
    hW z (by rw [hWword]; exact List.mem_cons_of_mem w hz)
  have ht : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  have hWArith : (w+exitCarry C.reverse 1)/10=1 := by
    simpa only [hWword,List.reverse_cons,exit_append,exitCarry] using hWr
  have hcutCons : elevenFollowingPhase40 2 (g::H)=(w::C)++[10] := by
    simpa only [hGshape,hWword] using hcut
  have hpair :
      g%10+(2+(g+exitCarry H.reverse 1)/10)%10=w ∧
      elevenFollowingPhase40 g H=C++[10] := by
    have hc := (thirteen_ten_phase40_cons_factor g H).symm.trans hcutCons
    simpa only [List.cons_append,List.cons.injEq] using hc
  have hSelected := thirteen_ten_source_rows_scalar a (exitCarry B.reverse 1)
    g (exitCarry H.reverse 1) w (exitCarry C.reverse 1)
    ha hr hq ht hArith rfl hpair.1.symm hWArith
  have hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 := by
    dsimp only [H]
    rw [hSelected.2.1]
  have hBne : B≠[] := by
    intro hn
    have hr1 : exitCarry B.reverse 1=1 := by rw [hn] <;> rfl
    have hg8 : g=8 := hSelected.2.2 hr1
    have hHnil : H=[] := hHword.trans (by rw [hn] <;> rfl)
    have hsmall : elevenFollowingPhase40 g H=[13] := by
      rw [hg8,hHnil] <;> rfl
    have hlast := congrArg (fun X : List Nat => X.reverse.headD 0)
      (hsmall.symm.trans hpair.2)
    have hbad : (13:Nat)=10 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.headD_cons] using hlast
    exact (by decide : (13:Nat)≠10) hbad
  have hHlength : H.length=B.length := by
    simp only [hHword,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,digits_length,List.length_reverse,Nat.min_self]
  have hHClength : H.length=C.length := by
    apply Nat.add_right_cancel
    simpa only [thirteen_ten_phase40_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] using congrArg List.length hpair.2
  have hCne : C≠[] := by
    intro hn
    have hBzero : B.length=0 :=
      hHlength.symm.trans (hHClength.trans (by rw [hn] <;> rfl))
    exact hBne (List.length_eq_zero.mp hBzero)
  exact ⟨a,B,g,H,w,C,hAword,hGshape,hWword,hB,hH,hC,hBne,hCne,
    hHword,hSelected.1,hSelected.2.1,hcutCons,hpair.2⟩

private theorem thirteen_ten_opening_row_select
    (p u r f x w y : Nat) (hRows : ElevenOpeningRows p u r f x w y)
    (hu : u=10) :
    p=13 ∧ r=1 ∧ f=2 ∧ x=10 ∧ w=1 ∧ y=2 := by
  rcases hRows with ⟨hp,hu0,hr,hf,hx,hw,hy⟩ |
    ⟨hp,hu0,hr,hf,hx,hw,hy⟩ | ⟨hp,hu0,hr,hf,hx,hw,hy⟩ |
    ⟨hp,hu0,hr,hf,hx,hw,hy⟩ | ⟨hp,hu0,hr,hf,hx,hw,hy⟩ |
    ⟨hp,hu0,hr,hf,hx,hw,hy⟩ | ⟨hp,hu0,hr,hf,hx,hw,hy⟩
  all_goals omega

/-- Every witness is tied to the same actual Q. The two reflected inlets
remain1 in phase40, while the complete phase42 residual keeps inlet0. -/
def ThirteenTenActualSources (Q : Nat → List Nat) : Prop :=
  ∃ (a g w i p : Nat) (B H C D Z R : List Nat),
    Q 39=11::6::11::13::10::a::B ∧
    Q 40=2::14::3::8::2::g::H ∧
    Q 41=10::7::8::11::10::w::C ∧
    Q 42=1::15::17::3::2::Z ∧
    Q 43=6::7::14::11::5::R ∧
    bounded B ∧ bounded H ∧ bounded C ∧ bounded D ∧ bounded Z ∧ bounded R ∧
    B≠[] ∧ C≠[] ∧ R≠[] ∧ i≤1 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
    Z=N152CarrySeparation.NeutralRunInverse.aligned (w::C) 1 1 ∧
    (a::B)=phase38Scan D i p ∧ p+i=5+exitCarry D.reverse 0 ∧
    ThirteenTenSourceRows a (exitCarry B.reverse 1) g
      (exitCarry H.reverse 1) w (exitCarry C.reverse 1) ∧
    (a+1)/10=1 ∧ exitCarry (a::B) 1=1 ∧
    exitCarry (a::B).reverse 1=1 ∧ exitCarry (w::C).reverse 1=1 ∧
    elevenFollowingPhase40 8 (2::g::H)=(10::w::C)++[10] ∧
    elevenFollowingPhase40 2 (g::H)=(w::C)++[10] ∧
    elevenFollowingPhase40 g H=C++[10] ∧
    elevenFollowingPhase42 (2::Z)=(5::R)++[4]

theorem middle_thirteen_eleven_ten_actual_sources
    (Q : Nat → List Nat)
    (hKeep : MiddleThirteenElevenEighteenThreeExcludedTrace Q)
    (hTen : (Q 39).tail.tail.tail.tail.headD 0=10) :
    ThirteenTenActualSources Q ∧
      ((Q 39).tail.tail.tail.tail.tail.headD 0=13 ∨
        (Q 39).tail.tail.tail.tail.tail.headD 0=14) := by
  have hForward : MiddleThirteenElevenEighteenThreeForwardTrace Q :=
    hKeep.1.1.1.1.1
  have hResidue : MiddleThirteenElevenPhase42ResidueTrace Q := hForward.1.1
  have hOpening : MiddleThirteenElevenOpeningTrace Q := hResidue.1.1.1
  obtain ⟨hJoined,h37,p0,d,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpeningRows,hupper,h40,h42⟩ :=
    hOpening
  have hu : u=10 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hTen
  have hSelected := thirteen_ten_opening_row_select p0 u (exitCarry A.reverse 1)
    f x (exitCarry W.reverse 1) y hOpeningRows hu
  have hp13 : p0=13 := hSelected.1
  have hAr : exitCarry A.reverse 1=1 := hSelected.2.1
  have hf2 : f=2 := hSelected.2.2.1
  have hx10 : x=10 := hSelected.2.2.2.1
  have hWr : exitCarry W.reverse 1=1 := hSelected.2.2.2.2.1
  have hy2 : y=2 := hSelected.2.2.2.2.2
  have hd8 : d=8 := by
    rcases hRows with h13 | h18
    · exact h13.2.2.1
    · exact False.elim ((by decide : (13:Nat)≠18)
        (hp13.symm.trans h18.1))
  have hGactual : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
    simpa only [hu,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have h40actual : elevenFollowingPhase40 8 (2::G)=(10::W)++[10] := by
    simpa only [hd8,hf2,hx10] using h40
  have hAne := thirteen_ten_source_ne_nil A G W hGactual h40actual
  have hQ39actual : Q 39=11::6::11::13::10::A := by
    simpa only [hp13,hu] using hQ39
  obtain ⟨T37,S38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hS38word,
    hS38,hQ38,hL39word,hL39,hQ39L,hL39f,hRest37⟩ := h37
  have h38 : phase8Prefix S38 8=11::6::11::13::10::A :=
    hL39word.symm.trans (hQ39L.symm.trans hQ39actual)
  obtain ⟨D,i,p,hD,hi,hAcut,hstate,hAupper⟩ :=
    phase38_thirteen_ten_complete_remainder S38 A hS38 hAne h38
  obtain ⟨a,B,g,H,w,C,hAshape,hGshape,hWshape,hB,hH,hC,hBne,hCne,
    hHword,hNewRows,hainlet,hCut2,hCutG⟩ :=
    thirteen_ten_same_word_sources A G W hA hG hW hAr hWr hGactual
      hAupper h40actual
  have hQ39new : Q 39=11::6::11::13::10::a::B := by
    simpa only [hAshape] using hQ39actual
  have hQforward : exitCarry (Q 39) 0=1 := by
    simpa only [hQ39L] using hL39f
  have hAf : exitCarry (a::B) 1=1 := by
    simpa only [hQ39new,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hQforward
  have hAset : a=13 ∨ a=14 := by
    rcases hNewRows with h13zero | h13one | h14
    · exact Or.inl h13zero.1
    · exact Or.inl h13one.1
    · exact Or.inr h14.1
  refine ⟨?_,?_⟩
  · refine ⟨a,g,w,i,p,B,H,C,D,Z,R,hQ39new,?_,?_,?_,hQ43,
      hB,hH,hC,hD,hZ,hR,hBne,hCne,hRne,hi,hHword,?_,?_,hstate,
      hNewRows,hainlet,hAf,?_,?_,?_,hCut2,hCutG,?_⟩
    · simpa only [hd8,hf2,hGshape] using hQ40
    · simpa only [hx10,hWshape] using hQ41
    · simpa only [hy2] using hQ42
    · simpa only [hWshape] using hZword
    · simpa only [hAshape] using hAcut
    · simpa only [hAshape] using hAr
    · simpa only [hWshape] using hWr
    · simpa only [hGshape,hWshape] using h40actual
    · simpa only [hy2] using h42
  · simpa only [hQ39new,List.tail_cons,List.headD_cons] using hAset

abbrev MiddleThirteenElevenThirteenTenTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenEighteenThreeExcludedTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=10 →
    ThirteenTenActualSources Q ∧
      ((Q 39).tail.tail.tail.tail.tail.headD 0=13 ∨
        (Q 39).tail.tail.tail.tail.tail.headD 0=14))

theorem middle_thirteen_eleven_thirteen_ten_sources
    (Q : Nat → List Nat)
    (hKeep : MiddleThirteenElevenEighteenThreeExcludedTrace Q) :
    MiddleThirteenElevenThirteenTenTrace Q := by
  exact ⟨hKeep,fun hTen => middle_thirteen_eleven_ten_actual_sources Q hKeep hTen⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((((((((((((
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
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_excluded_sources Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_eleven_thirteen_ten_sources Q
    (hKeep.2 hThird hTail hTargets hThirteen hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((((((((((((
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
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_excluded_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_eleven_thirteen_ten_sources Q
    (hKeep.2 hThird hTail hTargets hThirteen hEleven)

#print axioms thirteen_ten_phase40_length
#print axioms thirteen_ten_phase40_two_factor
#print axioms thirteen_ten_phase40_cons_factor
#print axioms thirteen_ten_source_ne_nil
#print axioms phase38_thirteen_ten_complete_remainder
#print axioms thirteen_ten_same_word_sources
#print axioms middle_thirteen_eleven_ten_actual_sources
#print axioms middle_thirteen_eleven_thirteen_ten_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_sources
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_sources
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
end UniformCapLeftTailDynamics
