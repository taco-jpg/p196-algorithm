import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightNextRows

/-! Necessary same-word refinements of the d=3, U=10::A branch.
The complete phase38, phase40, phase42 and phase44 cuts are retained.
This source is uncompiled and does not assert a physical realization. -/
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

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightFollowing


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightLinked

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightNextRows

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightLowZero

private theorem eight_state_pad_lower (i p r : Nat)
    (hi : i≤1) (hstate : p+i=8+r) : 7≤p := by
  omega

private theorem low_zero_following_scalar
    (a q e r g w c : Nat) (hlo : 7≤a) (ha : a≤18)
    (hq : q≤1) (he : e≤1) (hc : c≤1)
    (hA : (a+q)/10=0)
    (hG : g=(a+1)%10+(a+q)%10)
    (hR : r=(g+e)/10) (hW : w=g%10+r)
    (hOut : (w+c)/10=1) :
    (a=8 ∧ q=1 ∧ g=18 ∧ r=1 ∧ w=9 ∧ c=1) ∨
    (a=9 ∧ q=0 ∧ g=9 ∧ r=e ∧ w=9+e ∧ (e=0 → c=1)) := by
  have haSet : a=7 ∨ a=8 ∨ a=9 := by omega
  have hqSet : q=0 ∨ q=1 := by omega
  have heSet : e=0 ∨ e=1 := by omega
  have hcSet : c=0 ∨ c=1 := by omega
  rcases haSet with rfl | rfl | rfl
  all_goals rcases hqSet with rfl | rfl
  all_goals rcases heSet with rfl | rfl
  all_goals rcases hcSet with rfl | rfl
  all_goals rcases hG with rfl
  all_goals rcases hR with rfl
  all_goals rcases hW with rfl
  all_goals (simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at hA hOut ⊢ <;> (first | decide | omega))

def LowZeroFollowingRows (A G W : List Nat) : Prop :=
  (A.headD 0=8 ∧ exitCarry A.tail.reverse 1=1 ∧
    G.headD 0=18 ∧ exitCarry G.reverse 1=1 ∧
    W.headD 0=9 ∧ exitCarry W.tail.reverse 1=1) ∨
  (A.headD 0=9 ∧ exitCarry A.tail.reverse 1=0 ∧
    G.headD 0=9 ∧ exitCarry G.reverse 1=exitCarry G.tail.reverse 1 ∧
    W.headD 0=9+exitCarry G.tail.reverse 1 ∧
    (exitCarry G.tail.reverse 1=0 → exitCarry W.tail.reverse 1=1))

theorem phase40_low_zero_following_rows
    (A G W : List Nat) (hA : bounded A) (hG : bounded G) (hW : bounded W)
    (hAne : A≠[]) (hGne : G≠[]) (hWne : W≠[])
    (hAr : exitCarry A.reverse 1=0) (hGword : G=aligned A 1 1)
    (hAhead : 7≤A.headD 0) (hWr : exitCarry W.reverse 1=1)
    (hCut : phase40FourRemainder G 0 (exitCarry G.reverse 1)=W++[10]) :
    LowZeroFollowingRows A G W := by
  obtain ⟨a,C,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨g,B,hGshape⟩ := List.exists_cons_of_ne_nil hGne
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hlo : 7≤a := by simpa only [hAshape,List.headD_cons] using hAhead
  have hC : bounded C := fun x hx =>
    hA x (by rw [hAshape]; exact List.mem_cons_of_mem a hx)
  have hB : bounded B := fun x hx =>
    hG x (by rw [hGshape]; exact List.mem_cons_of_mem g hx)
  have hT : bounded T := fun x hx =>
    hW x (by rw [hWshape]; exact List.mem_cons_of_mem w hx)
  let q := exitCarry C.reverse 1
  let e := exitCarry B.reverse 1
  let r := exitCarry G.reverse 1
  let c := exitCarry T.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have he : e≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hc : c≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hquot : (a+q)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,q] using hAr
  have hGhead : g=(a+1)%10+(a+q)%10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hGword
    simpa only [hGshape,hAshape,aligned_cons,List.headD_cons,q] using hh
  have hR : r=(g+e)/10 := by
    simp only [r,e,hGshape,List.reverse_cons,exit_append,exitCarry]
  have hWhead : w=g%10+r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [hGshape,hWshape,phase40_four_remainder_cons,
      List.cons_append,List.headD_cons,r,Nat.add_zero] using hh.symm
  have hOut : (w+c)/10=1 := by
    simpa only [hWshape,List.reverse_cons,exit_append,exitCarry,c] using hWr
  have hRows := low_zero_following_scalar a q e r g w c
    hlo ha hq he hc hquot hGhead hR hWhead hOut
  rcases hRows with h8 | h9
  · exact Or.inl ⟨by simpa only [hAshape,List.headD_cons] using h8.1,
      by simpa only [hAshape,List.tail_cons,q] using h8.2.1,
      by simpa only [hGshape,List.headD_cons] using h8.2.2.1,
      h8.2.2.2.1,
      by simpa only [hWshape,List.headD_cons] using h8.2.2.2.2.1,
      by simpa only [hWshape,List.tail_cons,c] using h8.2.2.2.2.2⟩
  · exact Or.inr ⟨by simpa only [hAshape,List.headD_cons] using h9.1,
      by simpa only [hAshape,List.tail_cons,q] using h9.2.1,
      by simpa only [hGshape,List.headD_cons] using h9.2.2.1,
      by simpa only [hGshape,List.tail_cons,e,r] using h9.2.2.2.1,
      by simpa only [hWshape,hGshape,List.tail_cons,List.headD_cons,e]
        using h9.2.2.2.2.1,
      by simpa only [hGshape,hWshape,List.tail_cons,e,c]
        using h9.2.2.2.2.2⟩

theorem phase38_prefix_ten_eleven_six_ten_lower
    (R A : List Nat) (hR : bounded R) (hAne : A≠[])
    (hmap : PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::11::6::10::A) :
    PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::11::6::10::A ∧
      7≤A.headD 0 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    ffba_middle_four_three_scan_start (exitCarry R.reverse 0)
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::10::11::6::10::A := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    ffba_middle_four_three_scan_step R (6::10::11::6::10::A)
      1 (7+exitCarry R.reverse 0) 8 11 hR (by decide)
      (by intro hn; cases hn) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    ffba_middle_four_three_scan_step A0 (10::11::6::10::A)
      i1 p1 3 6 hA0 hi1
      (by intro hn; cases hn) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    ffba_middle_four_three_scan_step A1 (11::6::10::A)
      i2 p2 3 10 hA1 hi2
      (by intro hn; cases hn) hs2 (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=7+exitCarry A2.reverse 0 := hstate3
  obtain ⟨a3,A3,hR3,hA3,hi4,hcut4,hstate4⟩ :=
    ffba_middle_four_three_scan_step A2 (6::10::A)
      i3 p3 7 11 hA2 hi3
      (by intro hn; cases hn) hs3 (by decide) (by decide) hcut3.symm
  let i4 := (a3+i3)/10
  let p4 := (a3+exitCarry A3.reverse 0)%10
  have hs4 : p4+i4=4+exitCarry A3.reverse 0 := hstate4
  obtain ⟨a4,A4,hR4,hA4,hi5,hcut5,hstate5⟩ :=
    ffba_middle_four_three_scan_step A3 (10::A)
      i4 p4 4 6 hA3 hi4
      (by intro hn; cases hn) hs4 (by decide) (by decide) hcut4.symm
  let i5 := (a4+i4)/10
  let p5 := (a4+exitCarry A4.reverse 0)%10
  have hs5 : p5+i5=2+exitCarry A4.reverse 0 := hstate5
  obtain ⟨a5,A5,hR5,hA5,hi6,hcut6,hstate6⟩ :=
    ffba_middle_four_three_scan_step A4 A
      i5 p5 2 10 hA4 hi5
      hAne hs5 (by decide) (by decide) hcut5.symm
  let i6 := (a5+i5)/10
  let p6 := (a5+exitCarry A5.reverse 0)%10
  have hs6 : p6+i6=8+exitCarry A5.reverse 0 := hstate6
  have hpad : 7≤p6 := eight_state_pad_lower i6 p6
    (exitCarry A5.reverse 0) hi6 hs6
  have hlower := Nat.le_trans hpad (ffba_middle_four_eight_scan_lower A5 i6 p6)
  exact ⟨hmap,by simpa only [←hcut6] using hlower⟩

private theorem eleven_pad_arithmetic (e : Nat) (he : e≤1) :
    (11+e)/10=1 ∧ (11+e)%10=1+e := by
  constructor <;> omega

private theorem nine_zero_tail (e : Nat) (he : e≤1)
    (h : (9+e)/10=0) : e=0 := by
  omega

private theorem four_not_le_three : ¬(4:Nat)≤3 := by decide

private theorem phase42_low_zero_following_scalar
    (w c e : Nat) (hw : w=9 ∨ w=10) (hc : c≤1) (he : e≤1)
    (hOut : (w+c)/10=1) :
    1≤((w%10+(w+c)%10+1)%10+
      (1+(w%10+(w+c)%10+e)/10)) ∧
    ((w%10+(w+c)%10+1)%10+
      (1+(w%10+(w+c)%10+e)/10))≤3 := by
  have hcSet : c=0 ∨ c=1 := by omega
  have heSet : e=0 ∨ e=1 := by omega
  rcases hw with rfl | rfl
  all_goals rcases hcSet with rfl | rfl
  all_goals rcases heSet with rfl | rfl
  all_goals (simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at hOut ⊢ <;> (first | decide | omega))

def lowZeroPhase42Tail (I : List Nat) : List Nat :=
  List.zipWith (·+·) (digits I 1++[2+exitCarry I 1])
    ((1+exitCarry I.reverse 0)::(digits I.reverse 0).reverse)

theorem phase42_eleven_complete_factor (I : List Nat) (hI : bounded I) :
    phase42FourEightRemainder (11::I)=9::lowZeroPhase42Tail I := by
  have he : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun a ha => hI a (List.mem_reverse.mp ha))
  have hp := eleven_pad_arithmetic (exitCarry I.reverse 0) he
  simp only [phase42FourEightRemainder,lowZeroPhase42Tail,digits,exitCarry,
    phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
    List.reverse_cons,exit_append,hp.1,hp.2,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod]

theorem phase42_low_zero_following_sources
    (W H R : List Nat) (hW : bounded W) (hH : bounded H) (hR : bounded R)
    (hWne : W≠[]) (hRne : R≠[])
    (hWh : W.headD 0=9 ∨ W.headD 0=10)
    (hWr : exitCarry W.reverse 1=1)
    (hHword : H=aligned (5::W) 0 1)
    (h42 : phase42FourEightRemainder H=R++[4])
    (hRr : exitCarry R.reverse 0=0) :
    ∃ I B, H=11::I ∧ I=aligned W 0 1 ∧ bounded I ∧
      R=9::B ∧ bounded B ∧ B≠[] ∧ exitCarry B.reverse 0=0 ∧
      1≤B.headD 0 ∧ B.headD 0≤3 ∧ lowZeroPhase42Tail I=B++[4] := by
  let I := aligned W 0 1
  have hHshape : H=11::I := by
    simpa only [aligned_cons,hWr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,I] using hHword
  have hI : bounded I := fun a ha =>
    hH a (by rw [hHshape]; exact List.mem_cons_of_mem 11 ha)
  obtain ⟨r,B,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hFull : phase42FourEightRemainder (11::I)=(r::B)++[4] := by
    simpa only [hHshape,hRshape] using h42
  have hr : r=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0)
      ((phase42_eleven_complete_factor I hI).symm.trans hFull)
    simpa only [List.cons_append,List.headD_cons] using hh.symm
  have hRfull : R=9::B := by simpa only [hr] using hRshape
  have hB : bounded B := fun a ha =>
    hR a (by rw [hRfull]; exact List.mem_cons_of_mem 9 ha)
  have hCut : lowZeroPhase42Tail I=B++[4] := by
    have hh := congrArg List.tail
      ((phase42_eleven_complete_factor I hI).symm.trans hFull)
    simpa only [List.cons_append,List.tail_cons] using hh
  have hBrBound : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hBr : exitCarry B.reverse 0=0 := nine_zero_tail
    (exitCarry B.reverse 0) hBrBound
    (by simpa only [hRfull,List.reverse_cons,exit_append,exitCarry] using hRr)
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hw : w=9 ∨ w=10 := by
    simpa only [hWshape,List.headD_cons] using hWh
  have hT : bounded T := fun a ha =>
    hW a (by rw [hWshape]; exact List.mem_cons_of_mem w ha)
  let c := exitCarry T.reverse 1
  have hc : c≤1 := exit_bound T.reverse 1 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hOut : (w+c)/10=1 := by
    simpa only [hWshape,List.reverse_cons,exit_append,exitCarry,c] using hWr
  let j := w%10+(w+c)%10
  let J := aligned T (w/10) 1
  have hIshape : I=j::J := by
    simp only [I,hWshape,aligned_cons,Nat.add_zero,j,J,c]
  have hJ : bounded J := fun a ha =>
    hI a (by rw [hIshape]; exact List.mem_cons_of_mem j ha)
  let e := exitCarry J.reverse 0
  have he : e≤1 := exit_bound J.reverse 0 (by decide)
    (fun a ha => hJ a (List.mem_reverse.mp ha))
  have hHead : (B++[4]).headD 0=(j+1)%10+(1+(j+e)/10) := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [lowZeroPhase42Tail,hIshape,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,e] using hh.symm
  have hRange := phase42_low_zero_following_scalar w c e hw hc he hOut
  have hLo : 1≤(B++[4]).headD 0 := by
    rw [hHead]
    exact hRange.1
  have hHi : (B++[4]).headD 0≤3 := by
    rw [hHead]
    exact hRange.2
  have hBne : B≠[] := by
    intro hn
    have hbad : (4:Nat)≤3 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hHi
    exact four_not_le_three hbad
  obtain ⟨b,B0,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  exact ⟨I,B,hHshape,rfl,hI,hRfull,hB,hBne,hBr,
    by simpa only [hBshape,List.cons_append,List.headD_cons] using hLo,
    by simpa only [hBshape,List.cons_append,List.headD_cons] using hHi,hCut⟩

private theorem small_following_alignment_scalar
    (b q e : Nat) (hb1 : 1≤b) (hb3 : b≤3) (hq : q≤1) (he : e≤1) :
    3≤(b+1)%10+(b+q)%10 ∧
    (b+1)%10+(b+q)%10≤8 ∧
    (((b+1)%10+(b+q)%10)+e)/10=0 ∧
    13≤(((b+1)%10+(b+q)%10+1)%10+9) ∧
    (((b+1)%10+(b+q)%10+1)%10+9)≤18 := by
  have hm1 : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
  have hmq : (b+q)%10=b+q := Nat.mod_eq_of_lt (by omega)
  simp only [hm1,hmq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem high_head_reverse_one
    (t e : Nat) (ht1 : 13≤t) (ht2 : t≤18) (he : e≤1) :
    (t+e)/10=1 := by
  omega

def lowZeroPhase44Tail (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 1++[8+exitCarry F 1])
    (9::(digits F.reverse 0).reverse)

private theorem low_zero_phase44_rest_ne_nil (K : List Nat) (i p : Nat) :
    List.zipWith (·+·) (digits K i++[8+exitCarry K i])
      (p::(digits K.reverse 0).reverse)≠[] := by
  intro hn
  cases K with
  | nil =>
    simp only [digits,exitCarry,List.nil_append,List.reverse_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left] at hn
    <;> cases hn
  | cons k C =>
    simp only [digits,List.cons_append,phase39_prefix_reverse_digits,
      List.zipWith_cons_cons] at hn
    <;> cases hn

theorem phase44_nine_low_one_complete_factor (F : List Nat)
    (hFr : exitCarry F.reverse 0=0) :
    thirteenElevenPhase44Tail (9::F)=1::lowZeroPhase44Tail F := by
  simp only [thirteenElevenPhase44Tail,lowZeroPhase44Tail,digits,exitCarry,
    phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
    List.reverse_cons,exit_append,hFr,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod]

theorem phase44_nine_small_following_sources
    (B E S : List Nat) (hB : bounded B) (hE : bounded E) (hS : bounded S)
    (hBne : B≠[]) (hSne : S≠[])
    (hBr : exitCarry B.reverse 0=0)
    (hBlo : 1≤B.headD 0) (hBhi : B.headD 0≤3)
    (hEword : E=aligned (9::B) 1 0)
    (h44 : thirteenPhase44Tail (11::E)=(5::S)++[16]) :
    ∃ F T, E=9::F ∧ F=aligned B 1 0 ∧ bounded F ∧ F≠[] ∧
      3≤F.headD 0 ∧ F.headD 0≤8 ∧ exitCarry F.reverse 0=0 ∧
      exitCarry E.reverse 0=0 ∧
      S=1::T ∧ bounded T ∧ T≠[] ∧
      13≤T.headD 0 ∧ T.headD 0≤18 ∧ exitCarry T.reverse 1=1 ∧
      lowZeroPhase44Tail F=T++[16] := by
  let F := aligned B 1 0
  have hEshape : E=9::F := by
    simpa only [aligned_cons,hBr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,F]
      using hEword
  have hF : bounded F := fun a ha =>
    hE a (by rw [hEshape]; exact List.mem_cons_of_mem 9 ha)
  obtain ⟨b,C,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb1 : 1≤b := by simpa only [hBshape,List.headD_cons] using hBlo
  have hb3 : b≤3 := by simpa only [hBshape,List.headD_cons] using hBhi
  have hC : bounded C := fun a ha =>
    hB a (by rw [hBshape]; exact List.mem_cons_of_mem b ha)
  let q := exitCarry C.reverse 0
  have hq : q≤1 := exit_bound C.reverse 0 (by decide)
    (fun a ha => hC a (List.mem_reverse.mp ha))
  let f := (b+1)%10+(b+q)%10
  let J := aligned C ((b+1)/10) 0
  have hFshape : F=f::J := by
    simp only [F,hBshape,aligned_cons,f,J,q]
  have hFne : F≠[] := by
    rw [hFshape]
    intro hn
    cases hn
  have hJ : bounded J := fun a ha =>
    hF a (by rw [hFshape]; exact List.mem_cons_of_mem f ha)
  let e := exitCarry J.reverse 0
  have he : e≤1 := exit_bound J.reverse 0 (by decide)
    (fun a ha => hJ a (List.mem_reverse.mp ha))
  have hScalar := small_following_alignment_scalar b q e hb1 hb3 hq he
  have hFr : exitCarry F.reverse 0=0 := by
    simpa only [hFshape,List.reverse_cons,exit_append,exitCarry,f,e]
      using hScalar.2.2.1
  have hEr : exitCarry E.reverse 0=0 := by
    simp only [hEshape,List.reverse_cons,exit_append,exitCarry,hFr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hCut : thirteenElevenPhase44Tail E=S++[16] := by
    have hh := congrArg List.tail
      ((thirteen_phase44_eleven_complete_factor E hE).symm.trans h44)
    simpa only [List.cons_append,List.tail_cons] using hh
  obtain ⟨s,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hFull : thirteenElevenPhase44Tail (9::F)=(s::T)++[16] := by
    simpa only [hEshape,hSshape] using hCut
  have hs : s=1 := by
    have hh := congrArg (fun L : List Nat => L.headD 0)
      ((phase44_nine_low_one_complete_factor F hFr).symm.trans hFull)
    simpa only [List.cons_append,List.headD_cons] using hh.symm
  have hSfull : S=1::T := by simpa only [hs] using hSshape
  have hT : bounded T := fun a ha =>
    hS a (by rw [hSfull]; exact List.mem_cons_of_mem 1 ha)
  have hTail : lowZeroPhase44Tail F=T++[16] := by
    have hh := congrArg List.tail
      ((phase44_nine_low_one_complete_factor F hFr).symm.trans hFull)
    simpa only [List.cons_append,List.tail_cons] using hh
  have hTne : T≠[] := by
    intro hn
    have hh := congrArg List.tail hTail
    have hRest : List.zipWith (·+·)
        (digits J ((f+1)/10)++[8+exitCarry J ((f+1)/10)])
        (((f+exitCarry J.reverse 0)%10)::(digits J.reverse 0).reverse)=[] := by
      simpa only [lowZeroPhase44Tail,hFshape,digits,exitCarry,
        phase39_prefix_reverse_digits,List.cons_append,List.zipWith_cons_cons,
        hn,List.nil_append,List.tail_cons] using hh
    exact low_zero_phase44_rest_ne_nil J ((f+1)/10)
      ((f+exitCarry J.reverse 0)%10) hRest
  obtain ⟨t,V,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t=(f+1)%10+9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hTail
    simpa only [lowZeroPhase44Tail,hFshape,hTshape,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh.symm
  have htlo : 13≤t := by
    rw [ht]
    exact hScalar.2.2.2.1
  have hthi : t≤18 := by
    rw [ht]
    exact hScalar.2.2.2.2
  have hV : bounded V := fun a ha =>
    hT a (by rw [hTshape]; exact List.mem_cons_of_mem t ha)
  have hv : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hTr : exitCarry T.reverse 1=1 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry]
      using high_head_reverse_one t (exitCarry V.reverse 1) htlo hthi hv
  exact ⟨F,T,hEshape,rfl,hF,hFne,
    by simpa only [hFshape,List.headD_cons,f] using hScalar.1,
    by simpa only [hFshape,List.headD_cons,f] using hScalar.2.1,
    hFr,hEr,hSfull,hT,hTne,
    by simpa only [hTshape,List.headD_cons] using htlo,
    by simpa only [hTshape,List.headD_cons] using hthi,hTr,hTail⟩

private theorem nine_plus_bit (e : Nat) (he : e≤1) :
    9+e=9 ∨ 9+e=10 := by
  omega

def FourEightLowZeroTrace (P D X N R38 R E S : List Nat) : Prop :=
  ∃ (A G W I B F T : List Nat),
    P=11::6::10::A ∧ D=3::14::0::G ∧ X=4::8::5::W ∧
    N=12::8::16::11::I ∧ R=9::B ∧ E=9::F ∧ S=1::T ∧
    bounded A ∧ bounded G ∧ bounded W ∧ bounded I ∧
    bounded B ∧ bounded F ∧ bounded T ∧
    A≠[] ∧ G≠[] ∧ W≠[] ∧ B≠[] ∧ F≠[] ∧ T≠[] ∧
    exitCarry A.reverse 1=0 ∧ G=aligned A 1 1 ∧ I=aligned W 0 1 ∧
    F=aligned B 1 0 ∧ exitCarry W.reverse 1=1 ∧
    exitCarry B.reverse 0=0 ∧ exitCarry F.reverse 0=0 ∧
    exitCarry E.reverse 0=0 ∧ exitCarry T.reverse 1=1 ∧
    LowZeroFollowingRows A G W ∧
    1≤B.headD 0 ∧ B.headD 0≤3 ∧
    3≤F.headD 0 ∧ F.headD 0≤8 ∧
    13≤T.headD 0 ∧ T.headD 0≤18 ∧
    PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::11::6::10::A ∧
    phase40FourRemainder G 0 (exitCarry G.reverse 1)=W++[10] ∧
    lowZeroPhase42Tail I=B++[4] ∧ lowZeroPhase44Tail F=T++[16]

theorem phase38_phase40_phase42_phase44_low_zero_sources
    (P D X N R38 R E S : List Nat)
    (h38 : bounded R38) (hR : bounded R) (hE : bounded E) (hS : bounded S)
    (hRne : R≠[]) (hSne : S≠[]) (hRr : exitCarry R.reverse 0=0)
    (hEword : E=aligned R 1 0)
    (h44 : thirteenPhase44Tail (11::E)=(5::S)++[16])
    (hTrace : FourEightNextTrace P D X N R38 R)
    (hTen : P.tail.tail.headD 0=10) :
    FourEightNextTrace P D X N R38 R ∧
      FourEightLowZeroTrace P D X N R38 R E S := by
  have hKeep := hTrace
  obtain ⟨d,U,F0,Z,H,hDshape,hXshape,hNshape,hU,hF0,hZ,hH,hUne,hF0ne,hZne,
    hUr,hZr,hHword,hZlower,hZupper,hRows,hCut40,hCut42,hMap38,
    f,z,A,G,W,hFshape,hZshape,hA,hG,hW,hAne,hGne,hWne,hSourceRows,
    hFollowingRows,hCutG,hWone,hNext⟩ := hTrace
  have hSelected : d=3 ∧ f=0 ∧ U=10::A ∧ exitCarry A.reverse 1=0 ∧
      G=aligned A 1 1 ∧ z=5 := by
    rcases hNext with h30 | h39 | h12
    · exact h30
    · rcases hRows with h3 | hbad
      · have hh : (9:Nat)=10 := by
          simpa only [h3.2.1,h39.2.2.1,List.tail_cons,List.headD_cons] using hTen
        exact False.elim ((by decide : (9:Nat)≠10) hh)
      · exact False.elim ((by decide : (3:Nat)≠12) (h39.1.symm.trans hbad.1))
    · rcases hRows with hbad | h12old
      · exact False.elim ((by decide : (12:Nat)≠3) (h12.1.symm.trans hbad.1))
      · have hh : (14:Nat)=10 := by
          simpa only [h12old.2.1,h12.2.2.1,List.tail_cons,List.headD_cons] using hTen
        exact False.elim ((by decide : (14:Nat)≠10) hh)
  have hPfull : P=11::6::10::A := by
    rcases hRows with h3 | hbad
    · simpa only [hSelected.2.2.1] using h3.2.1
    · exact False.elim ((by decide : (3:Nat)≠12) (hSelected.1.symm.trans hbad.1))
  have hDfull : D=3::14::0::G := by
    simpa only [hSelected.1,hFshape,hSelected.2.1] using hDshape
  have hXfull : X=4::8::5::W := by
    simpa only [hZshape,hSelected.2.2.2.2.2] using hXshape
  have hMap : PhaseEightSixteenPrefix.phase8Prefix R38 8=
      11::6::10::11::6::10::A := by
    simpa only [hPfull] using hMap38
  have hLower := (phase38_prefix_ten_eleven_six_ten_lower R38 A h38 hAne hMap).2
  have hr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hmod : exitCarry G.reverse 1%10=exitCarry G.reverse 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hr (by decide : (1:Nat)<10))
  have hCut : phase40FourRemainder G 0 (exitCarry G.reverse 1)=W++[10] := by
    simpa only [hSelected.2.1,Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,hmod] using hCutG
  have hLow := phase40_low_zero_following_rows A G W hA hG hW hAne hGne hWne
    hSelected.2.2.2.1 hSelected.2.2.2.2.1 hLower hWone hCut
  have hWh : W.headD 0=9 ∨ W.headD 0=10 := by
    rcases hLow with h8 | h9
    · exact Or.inl h8.2.2.2.2.1
    · have he : exitCarry G.tail.reverse 1≤1 := by
        rw [←h9.2.2.2.1]
        exact hr
      rcases nine_plus_bit (exitCarry G.tail.reverse 1) he with h0 | h1
      · exact Or.inl (h9.2.2.2.2.1.trans h0)
      · exact Or.inr (h9.2.2.2.2.1.trans h1)
  have hHactual : H=aligned (5::W) 0 1 := by
    simpa only [hZshape,hSelected.2.2.2.2.2] using hHword
  obtain ⟨I,B,hHfull,hIword,hI,hRfull,hB,hBne,hBr,hBlo,hBhi,hCutB⟩ :=
    phase42_low_zero_following_sources W H R hW hH hR hWne hRne hWh hWone
      hHactual hCut42 hRr
  have hEactual : E=aligned (9::B) 1 0 := by
    simpa only [hRfull] using hEword
  obtain ⟨F,T,hEfull,hFword,hF,hFne,hFlo,hFhi,hFr,hEr,
    hSfull,hT,hTne,hTlo,hThi,hTr,hCutT⟩ :=
    phase44_nine_small_following_sources B E S hB hE hS hBne hSne
      hBr hBlo hBhi hEactual h44
  have hNfull : N=12::8::16::11::I := by
    simpa only [hHfull] using hNshape
  exact ⟨hKeep,⟨A,G,W,I,B,F,T,hPfull,hDfull,hXfull,hNfull,hRfull,hEfull,hSfull,
    hA,hG,hW,hI,hB,hF,hT,hAne,hGne,hWne,hBne,hFne,hTne,
    hSelected.2.2.2.1,hSelected.2.2.2.2.1,hIword,hFword,hWone,
    hBr,hFr,hEr,hTr,hLow,hBlo,hBhi,hFlo,hFhi,hTlo,hThi,hMap,hCut,hCutB,hCutT⟩⟩

abbrev MiddleThirteenTenFourEightLowZeroFacts (Q : Nat → List Nat) : Prop :=
  (Q 41).tail.tail.tail.headD 0=4 →
  (Q 39).tail.tail.tail.tail.tail.headD 0=10 →
    ∃ (P D X N R38 R E S : List Nat),
      Q 38=R38++[8] ∧ Q 39=11::6::10::P ∧ Q 40=2::14::1::D ∧
      Q 41=10::7::6::X ∧ Q 42=1::15::N ∧ Q 43=6::7::9::11::15::R ∧
      Q 44=12::15::9::3::11::E ∧ Q 45=8::9::5::13::5::S ∧
      FourEightNextTrace P D X N R38 R ∧ FourEightLowZeroTrace P D X N R38 R E S

theorem middle_thirteen_ten_four_eight_low_zero_sources
    (Q : Nat → List Nat) (hKeep : (((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q) :
    ((((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q) ∧ MiddleThirteenTenFourEightLowZeroFacts Q := by
  refine ⟨hKeep,?_⟩
  intro hFour hTen
  have hBase : MiddleThirteenTenJoinedTrace Q := hKeep.1.1.1.1.1.1
  obtain ⟨P,D,X,N,R38,R,hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,
    hR38,hP,hD,hX,hN,hR,hRne,hRzero,hPr,hDword,h40,hNword,h42,hTrace⟩ :=
      hKeep.2 hFour
  have hPten : P.tail.tail.headD 0=10 := by
    simpa only [hQ39,List.tail_cons] using hTen
  obtain ⟨P0,D0,X0,N0,K0,A0,S,R0,E,k,a,hQ39old,hQ40old,hQ41old,
    hQ42old,hQ43old,hQ44old,hQ45old,hKshape,hAshape,
    hP0,hD0,hX0,hN0,hK0,hA0,hS,hR0,hE,hDword0,hPr0,h40old,
    hNword0,hXr0,h42old,hKf,hKr,hAword,hEword,hRne0,hRf,
    hSf,hSr,hSne,hRows,h44⟩ := hBase.2.2.2.2.2.1
  have hk : k=15 := by
    have hh := congrArg (fun V : List Nat => V.tail.tail.tail.tail.headD 0)
      (hQ43old.symm.trans hQ43)
    simpa only [hKshape,List.tail_cons,List.headD_cons] using hh
  have hRsame : R0=R := by
    have hh := congrArg (fun V : List Nat => V.tail.tail.tail.tail.tail)
      (hQ43old.symm.trans hQ43)
    simpa only [hKshape,List.tail_cons] using hh
  have ha : a=11 := by
    rcases hRows with h10 | h15
    · exact False.elim ((by decide : (15:Nat)≠10) (hk.symm.trans h10.1))
    · exact h15.2.2
  have hEactual : E=aligned R 1 0 := by
    simpa only [hRsame] using hEword
  have h44actual : thirteenPhase44Tail (11::E)=(5::S)++[16] := by
    simpa only [ha] using h44
  have hQ44actual : Q 44=12::15::9::3::11::E := by
    simpa only [hAshape,ha] using hQ44old
  have hNew := phase38_phase40_phase42_phase44_low_zero_sources
    P D X N R38 R E S hR38 hR hE hS hRne hSne hRzero
      hEactual h44actual hTrace hPten
  exact ⟨P,D,X,N,R38,R,E,S,hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,
    hQ44actual,hQ45old,hNew.1,hNew.2⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_low_zero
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
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      ((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      ((((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q) ∧ MiddleThirteenTenFourEightLowZeroFacts Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_next Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_low_zero_sources Q
    (old.2 h11 hr hMid h13 hTen)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_low_zero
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
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      ((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      ((((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q) ∧ MiddleThirteenTenFourEightLowZeroFacts Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_next Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_low_zero_sources Q
    (old.2 h11 hr hMid h13 hTen)

#print axioms phase40_low_zero_following_rows
#print axioms phase38_prefix_ten_eleven_six_ten_lower
#print axioms phase42_eleven_complete_factor
#print axioms phase42_low_zero_following_sources
#print axioms phase44_nine_low_one_complete_factor
#print axioms phase44_nine_small_following_sources
#print axioms phase38_phase40_phase42_phase44_low_zero_sources
#print axioms middle_thirteen_ten_four_eight_low_zero_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_low_zero
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_low_zero

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightLowZero
end UniformCapLeftTailDynamics
