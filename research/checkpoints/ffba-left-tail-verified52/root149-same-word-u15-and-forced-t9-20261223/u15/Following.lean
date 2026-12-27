import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources

/-! Necessary restrictions for the remaining actual phase39 prefix
11,6,11,13,15. Source review and native compilation are pending. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing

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
open PhaseThirtySixPrefixBounds

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources



def ThirteenFifteenSourceRows (a r g w t : Nat) : Prop :=
  (a=3 ∧ r=0 ∧ g=7 ∧ w=9 ∧ t=1) ∨
  (a=3 ∧ r=1 ∧ g=8 ∧ w=10) ∨
  (a=7 ∧ r=1 ∧ g=16 ∧ w=9 ∧ t=1) ∨
  (a=8 ∧ r=0 ∧ g=17 ∧ w=10) ∨
  (a=8 ∧ r=1 ∧ g=18 ∧ w=11)

private theorem thirteen_fifteen_source_rows_scalar
    (a r g q w t : Nat) (hr : r≤1) (hq : q≤1) (ht : t≤1)
    (hAr : (a+r)/10=0)
    (hg : g=(a+1)%10+(a+r)%10)
    (hw : w=(g+1)%10+(11+(g+q)/10)%10)
    (hWr : (w+t)/10=1) :
    ThirteenFifteenSourceRows a r g w t ∧
      (a+1)/10=0 ∧ (g+1)/10=g/10 ∧ (r=1 → g=8 ∨ g=16 ∨ g=18) := by
  have haSet : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  have hrSet : r=0 ∨ r=1 := by omega
  have hqSet : q=0 ∨ q=1 := by omega
  have htSet : t=0 ∨ t=1 := by omega
  rcases haSet with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrSet with rfl | rfl <;>
    rcases hqSet with rfl | rfl <;>
    rcases htSet with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hg
  all_goals rcases hg with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hw
  all_goals rcases hw with rfl
  all_goals (simp [ThirteenFifteenSourceRows] at hAr hWr ⊢ <;>
    (first | decide | omega))

private theorem eleven_carry_quotient (r : Nat) (hr : r≤1) :
    (11+r)/10=1 := by omega

theorem thirteen_fifteen_phase40_eleven_factor (G : List Nat) (hG : bounded G) :
    elevenFollowingPhase40 8 (11::G)=10::elevenFollowingPhase40 11 G := by
  have hr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hdiv := eleven_carry_quotient (exitCarry G.reverse 1) hr
  unfold elevenFollowingPhase40
  rw [ffba_seven_eight_reverse_digits_cons 11 G 1] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,hdiv,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero]

theorem thirteen_fifteen_phase40_cons_factor (g : Nat) (H : List Nat)
    (hInlet : (g+1)/10=g/10) :
    elevenFollowingPhase40 11 (g::H)=
      ((g+1)%10+(11+(g+exitCarry H.reverse 1)/10)%10)::
        elevenFollowingPhase40 g H := by
  unfold elevenFollowingPhase40
  rw [ffba_seven_eight_reverse_digits_cons g H 1] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,hInlet]

private theorem thirteen_fifteen_empty_residual_impossible
    (g : Nat) (hg : g=8 ∨ g=16 ∨ g=18) :
    (elevenFollowingPhase40 g []).reverse.headD 0≠10 := by
  rcases hg with rfl | rfl | rfl <;> decide


theorem thirteen_fifteen_same_word_sources
    (A G W : List Nat) (hA : bounded A) (hG : bounded G) (hW : bounded W)
    (hAr : exitCarry A.reverse 1=0) (hWr : exitCarry W.reverse 1=1)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h40 : elevenFollowingPhase40 8 (11::G)=(10::W)++[10]) :
    ∃ (a : Nat) (B : List Nat) (g : Nat) (H : List Nat)
      (w : Nat) (C : List Nat),
      A=a::B ∧ G=g::H ∧ W=w::C ∧
      bounded B ∧ bounded H ∧ bounded C ∧ B≠[] ∧ C≠[] ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      ThirteenFifteenSourceRows a (exitCarry B.reverse 1) g
        w (exitCarry C.reverse 1) ∧
      (a+1)/10=0 ∧
      elevenFollowingPhase40 11 (g::H)=(w::C)++[10] ∧
      elevenFollowingPhase40 g H=C++[10] := by
  have hAne : A≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hAr
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨a,B,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := fun z hz =>
    hA z (by rw [hAword]; exact List.mem_cons_of_mem a hz)
  have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hArith : (a+exitCarry B.reverse 1)/10=0 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry] using hAr
  let g := (a+1)%10+(a+exitCarry B.reverse 1)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 1
  have hGshape : G=g::H := by
    simpa only [hAword,aligned_cons,g,H] using hGword
  have hH : bounded H := fun z hz =>
    hG z (by rw [hGshape]; exact List.mem_cons_of_mem g hz)
  have hq : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hcut : elevenFollowingPhase40 11 G=W++[10] := by
    have hc := (thirteen_fifteen_phase40_eleven_factor G hG).symm.trans h40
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
  have hcutCons : elevenFollowingPhase40 11 (g::H)=(w::C)++[10] := by
    simpa only [hGshape,hWword] using hcut
  have hhead :
      (g+1)%10+(11+(g+exitCarry H.reverse 1)/10)%10=w := by
    simpa only [elevenFollowingPhase40,digits,exitCarry,List.reverse_cons,
      exit_append,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      Nat.reduceDiv] using congrArg (fun X : List Nat => X.headD 0) hcutCons
  have hSelected := thirteen_fifteen_source_rows_scalar a (exitCarry B.reverse 1)
    g (exitCarry H.reverse 1) w (exitCarry C.reverse 1)
    hr hq ht hArith rfl hhead.symm hWArith
  have hpair :
      (g+1)%10+(11+(g+exitCarry H.reverse 1)/10)%10=w ∧
      elevenFollowingPhase40 g H=C++[10] := by
    have hc := (thirteen_fifteen_phase40_cons_factor g H hSelected.2.2.1).symm.trans hcutCons
    simpa only [List.cons_append,List.cons.injEq] using hc
  have hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
    dsimp only [H]
    rw [hSelected.2.1]
  have hBne : B≠[] := by
    intro hn
    have hr1 : exitCarry B.reverse 1=1 := by rw [hn] <;> rfl
    have hgSet : g=8 ∨ g=16 ∨ g=18 := hSelected.2.2.2 hr1
    have hHnil : H=[] := hHword.trans (by rw [hn] <;> rfl)
    have hlast := congrArg (fun X : List Nat => X.reverse.headD 0) hpair.2
    have hbad : (elevenFollowingPhase40 g []).reverse.headD 0=10 := by
      simpa only [hHnil,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.headD_cons] using hlast
    exact thirteen_fifteen_empty_residual_impossible g hgSet hbad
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


def ThirteenFifteenEarlierRows (a c d s : Nat) : Prop :=
  (a=3 ∧ c=13 ∧ d=6 ∧ s=0) ∨
  (a=7 ∧ c=17 ∧ d=8 ∧ s=0) ∨
  (a=8 ∧ c=18 ∧ d=8 ∧ s=1)

private theorem thirteen_fifteen_earlier_head_arithmetic
    (a c u d s : Nat) (ha : a=3 ∨ a=7 ∨ a=8)
    (hc : c≤18) (hu : u≤1) (hs : s≤1)
    (hCr : (c+u)/10=1) (hA : a=c%10)
    (hDr : (d+s)/10=0) (hC : c=(d+1)%10+(d+s)%10) :
    ThirteenFifteenEarlierRows a c d s ∧ c/10=1 ∧ (d+1)/10=0 := by
  rcases ha with h3 | h7 | h8
  · have hc13 : c=13 := by omega
    have hd6 : d=6 := by omega
    have hs0 : s=0 := by omega
    exact ⟨Or.inl ⟨h3,hc13,hd6,hs0⟩,by omega,by omega⟩
  · have hc17 : c=17 := by omega
    have hd8 : d=8 := by omega
    have hs0 : s=0 := by omega
    exact ⟨Or.inr (Or.inl ⟨h7,hc17,hd8,hs0⟩),by omega,by omega⟩
  · have hc18 : c=18 := by omega
    have hd8 : d=8 := by omega
    have hs1 : s=1 := by omega
    exact ⟨Or.inr (Or.inr ⟨h8,hc18,hd8,hs1⟩),by omega,by omega⟩

theorem thirteen_fifteen_same_earlier_suffix
    (a : Nat) (B C D : List Nat) (ha : a=3 ∨ a=7 ∨ a=8)
    (hC : bounded C) (hD : bounded D)
    (hCr : exitCarry C.reverse 0=1) (hDr : exitCarry D.reverse 0=0)
    (hCword : C=N152CarrySeparation.NeutralRunInverse.aligned D 1 0)
    (hAword : a::B=phase38Scan C 0 0) :
    ∃ (c d : Nat) (E F : List Nat),
      C=c::E ∧ D=d::F ∧ bounded E ∧ bounded F ∧
      ThirteenFifteenEarlierRows a c d (exitCarry F.reverse 0) ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 0 0 ∧
      B=phase38Scan E 1 ((c+exitCarry E.reverse 0)%10) ∧
      c/10=1 ∧ (d+1)/10=0 := by
  have hCne : C≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hCr
    exact (by decide : (0:Nat)≠1) hbad
  obtain ⟨c,E,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  have hc : c≤18 := hC c (by rw [hCshape]; exact List.mem_cons_self)
  have hE : bounded E := fun x hx =>
    hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
  have hu : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hCquot : (c+exitCarry E.reverse 0)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have hscan : a::B=phase38Scan (c::E) 0 0 := by
    simpa only [hCshape] using hAword
  have hA : a=c%10 := by
    simpa only [phase38_scan_cons,List.headD_cons,Nat.add_zero,
      Nat.zero_add] using
      congrArg (fun X : List Nat => X.headD 0) hscan
  have hDne : D≠[] := by
    intro hn
    apply hCne
    exact hCword.trans (by rw [hn] <;> rfl)
  obtain ⟨d,F,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hF : bounded F := fun x hx =>
    hD x (by rw [hDshape]; exact List.mem_cons_of_mem d hx)
  have hs : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hDquot : (d+exitCarry F.reverse 0)/10=0 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry] using hDr
  have hAligned : c::E=N152CarrySeparation.NeutralRunInverse.aligned (d::F) 1 0 := by
    simpa only [hCshape,hDshape] using hCword
  have hChead : c=(d+1)%10+(d+exitCarry F.reverse 0)%10 := by
    simpa only [aligned_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hAligned
  have hRows := thirteen_fifteen_earlier_head_arithmetic a c
    (exitCarry E.reverse 0) d (exitCarry F.reverse 0)
    ha hc hu hs hCquot hA hDquot hChead
  have hEtail : E=N152CarrySeparation.NeutralRunInverse.aligned F 0 0 := by
    simpa only [aligned_cons,List.tail_cons,hRows.2.2] using
      congrArg List.tail hAligned
  have hBtail : B=phase38Scan E 1 ((c+exitCarry E.reverse 0)%10) := by
    simpa only [phase38_scan_cons,List.tail_cons,Nat.add_zero,hRows.2.1] using
      congrArg List.tail hscan
  exact ⟨c,d,E,F,hCshape,hDshape,hE,hF,hRows.1,hEtail,hBtail,hRows.2.1,hRows.2.2⟩


private theorem thirteen_fifteen_opening_row_select
    (p u r f x w y : Nat) (hRows : ElevenOpeningRows p u r f x w y)
    (hu : u=15) :
    p=13 ∧ r=0 ∧ f=11 ∧ x=10 ∧ w=1 ∧ y=2 := by
  rcases hRows with ⟨hp,hu0,hr,hf,hx,hw,hy⟩ |
    ⟨hp,hu0,hr,hf,hx,hw,hy⟩ | ⟨hp,hu0,hr,hf,hx,hw,hy⟩ |
    ⟨hp,hu0,hr,hf,hx,hw,hy⟩ | ⟨hp,hu0,hr,hf,hx,hw,hy⟩ |
    ⟨hp,hu0,hr,hf,hx,hw,hy⟩ | ⟨hp,hu0,hr,hf,hx,hw,hy⟩
  all_goals omega



def ThirteenFifteenActualSources (Q : Nat → List Nat) : Prop :=
  ∃ (a c d g w : Nat) (B H X E F Z R : List Nat),
    Q 37=8::6::6::8::12::14::d::F ∧
    Q 38=(12::12::17::5::9::c::E)++[8] ∧
    Q 39=11::6::11::13::15::a::B ∧
    Q 40=2::14::3::8::11::g::H ∧
    Q 41=10::7::8::11::10::w::X ∧
    Q 42=1::15::17::3::2::Z ∧ Q 43=6::7::14::11::5::R ∧
    bounded B ∧ bounded H ∧ bounded X ∧ bounded E ∧ bounded F ∧
    bounded Z ∧ bounded R ∧ B≠[] ∧ X≠[] ∧ R≠[] ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned F 0 0 ∧
    Z=N152CarrySeparation.NeutralRunInverse.aligned (w::X) 1 1 ∧
    (a::B)=phase38Scan (c::E) 0 0 ∧
    B=phase38Scan E 1 ((c+exitCarry E.reverse 0)%10) ∧
    ThirteenFifteenSourceRows a (exitCarry B.reverse 1) g w
      (exitCarry X.reverse 1) ∧
    ThirteenFifteenEarlierRows a c d (exitCarry F.reverse 0) ∧
    (a+1)/10=0 ∧ c/10=1 ∧ (d+1)/10=0 ∧
    exitCarry (c::E).reverse 0=1 ∧ exitCarry (d::F).reverse 0=0 ∧
    exitCarry (a::B) 1=1 ∧ exitCarry (a::B).reverse 1=0 ∧
    exitCarry (w::X).reverse 1=1 ∧
    elevenFollowingPhase40 8 (11::g::H)=(10::w::X)++[10] ∧
    elevenFollowingPhase40 11 (g::H)=(w::X)++[10] ∧
    elevenFollowingPhase40 g H=X++[10] ∧
    elevenFollowingPhase42 (2::Z)=(5::R)++[4]


theorem middle_thirteen_eleven_fifteen_actual_sources
    (Q : Nat → List Nat) (hEarly : PhaseThirtyOneThirtyEightTrace Q)
    (hKeep : MiddleThirteenElevenEighteenThreeExcludedTrace Q)
    (hFifteen : (Q 39).tail.tail.tail.tail.headD 0=15) :
    ThirteenFifteenActualSources Q ∧
      ((Q 39).tail.tail.tail.tail.tail.headD 0=3 ∨
        (Q 39).tail.tail.tail.tail.tail.headD 0=7 ∨
        (Q 39).tail.tail.tail.tail.tail.headD 0=8) := by
  have hForward : MiddleThirteenElevenEighteenThreeForwardTrace Q :=
    hKeep.1.1.1.1.1
  have hResidue : MiddleThirteenElevenPhase42ResidueTrace Q := hForward.1.1
  have hOpening : MiddleThirteenElevenOpeningTrace Q := hResidue.1.1.1
  obtain ⟨hJoined,h37,p0,d0,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpeningRows,hupper,h40,h42⟩ :=
    hOpening
  have hu : u=15 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hFifteen
  have hSelected := thirteen_fifteen_opening_row_select p0 u (exitCarry A.reverse 1)
    f x (exitCarry W.reverse 1) y hOpeningRows hu
  have hp13 : p0=13 := hSelected.1
  have hAr : exitCarry A.reverse 1=0 := hSelected.2.1
  have hf11 : f=11 := hSelected.2.2.1
  have hx10 : x=10 := hSelected.2.2.2.1
  have hWr : exitCarry W.reverse 1=1 := hSelected.2.2.2.2.1
  have hy2 : y=2 := hSelected.2.2.2.2.2
  have hd8 : d0=8 := by
    rcases hRows with h13 | h18
    · exact h13.2.2.1
    · exact False.elim ((by decide : (13:Nat)≠18)
        (hp13.symm.trans h18.1))
  have hGactual : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
    simpa only [hu,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have h40actual : elevenFollowingPhase40 8 (11::G)=(10::W)++[10] := by
    simpa only [hd8,hf11,hx10] using h40
  have hQ39actual : Q 39=11::6::11::13::15::A := by
    simpa only [hp13,hu] using hQ39

  obtain ⟨a,B,g,H,w,X,hAshape,hGshape,hWshape,hB,hH,hX,hBne,hXne,
    hHword,hNewRows,hainlet,hCut11,hCutG⟩ :=
    thirteen_fifteen_same_word_sources A G W hA hG hW hAr hWr hGactual h40actual
  have hAset : a=3 ∨ a=7 ∨ a=8 := by
    rcases hNewRows with h30 | h31 | h71 | h80 | h81
    · exact Or.inl h30.1
    · exact Or.inl h31.1
    · exact Or.inr (Or.inl h71.1)
    · exact Or.inr (Or.inr h80.1)
    · exact Or.inr (Or.inr h81.1)
  obtain ⟨C,D,hQ37,hQ38,hC,hD,hCne,hCr,hDr,hCword,hAscan⟩ :=
    actual_phase39_thirteen_fifteen_earlier_sources Q hEarly h37 A hQ39actual
  have hAscanShape : a::B=phase38Scan C 0 0 := by
    simpa only [hAshape] using hAscan
  obtain ⟨c,d,E,F,hCshape,hDshape,hE,hF,hEarlier,hEword,hBscan,hcInlet,hdInlet⟩ :=
    thirteen_fifteen_same_earlier_suffix a B C D hAset hC hD hCr hDr hCword hAscanShape
  have hQ39new : Q 39=11::6::11::13::15::a::B := by
    simpa only [hAshape] using hQ39actual
  obtain ⟨T37,S38,L39,hQ37old,hT37,hT37ne,hT37f,hT37r,hS38word,
    hS38,hQ38old,hL39word,hL39,hQ39L,hL39f,hRest37⟩ := h37
  have hQforward : exitCarry (Q 39) 0=1 := by
    simpa only [hQ39L] using hL39f
  have hAf : exitCarry (a::B) 1=1 := by
    simpa only [hQ39new,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hQforward
  refine ⟨?_,?_⟩
  · refine ⟨a,c,d,g,w,B,H,X,E,F,Z,R,?_,?_,hQ39new,?_,?_,?_,hQ43,
      hB,hH,hX,hE,hF,hZ,hR,hBne,hXne,hRne,hHword,hEword,?_,?_,hBscan,
      hNewRows,hEarlier,hainlet,hcInlet,hdInlet,?_,?_,hAf,?_,?_,?_,hCut11,hCutG,?_⟩
    · simpa only [hDshape] using hQ37
    · simpa only [hCshape] using hQ38
    · simpa only [hd8,hf11,hGshape] using hQ40
    · simpa only [hx10,hWshape] using hQ41
    · simpa only [hy2] using hQ42
    · simpa only [hWshape] using hZword
    · simpa only [hCshape] using hAscanShape
    · simpa only [hCshape] using hCr
    · simpa only [hDshape] using hDr
    · simpa only [hAshape] using hAr
    · simpa only [hWshape] using hWr
    · simpa only [hGshape,hWshape] using h40actual
    · simpa only [hy2] using h42
  · simpa only [hQ39new,List.tail_cons,List.headD_cons] using hAset

abbrev MiddleThirteenElevenThirteenFifteenTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenThirteenTenTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=15 →
    ThirteenFifteenActualSources Q ∧
      ((Q 39).tail.tail.tail.tail.tail.headD 0=3 ∨
        (Q 39).tail.tail.tail.tail.tail.headD 0=7 ∨
        (Q 39).tail.tail.tail.tail.tail.headD 0=8))

theorem middle_thirteen_eleven_thirteen_fifteen_sources
    (Q : Nat → List Nat) (hEarly : PhaseThirtyOneThirtyEightTrace Q)
    (hKeep : MiddleThirteenElevenThirteenTenTrace Q) :
    MiddleThirteenElevenThirteenFifteenTrace Q := by
  exact ⟨hKeep,fun hFifteen =>
    middle_thirteen_eleven_fifteen_actual_sources Q hEarly hKeep.1 hFifteen⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((((((((((((((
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
      MiddleThirteenElevenThirteenTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenFifteenTrace Q) := by
  have hPrior := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_sources Q h hsix hp hk7 h8
  refine ⟨hPrior,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_eleven_thirteen_fifteen_sources Q
    (returning_phase37_forty_terminal_trace Q h).1
    (hPrior.2 hThird hTail hTargets hThirteen hEleven)


theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((((((((((((((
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
      MiddleThirteenElevenThirteenTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenFifteenTrace Q) := by
  have hPrior := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hPrior,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_eleven_thirteen_fifteen_sources Q
    (returning_phase37_forty_terminal_trace Q h).1
    (hPrior.2 hThird hTail hTargets hThirteen hEleven)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.thirteen_fifteen_phase40_eleven_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.thirteen_fifteen_phase40_cons_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.thirteen_fifteen_same_word_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.thirteen_fifteen_same_earlier_suffix
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.middle_thirteen_eleven_fifteen_actual_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.middle_thirteen_eleven_thirteen_fifteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_following

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing
end UniformCapLeftTailDynamics
