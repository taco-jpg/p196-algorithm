import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion
import Lean.PrivateName

/-! The guarded actual sixth6 row keeps its complete same-Q producers.
The new phase38 suffix is identified inside the original source word.
All residual terminal cuts and reflected inlet distinctions are retained.
Source-only; independent peer and native verification are pending. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources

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

macro "sixth6_scan_excess_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.excess_ten_cell))

macro "sixth6_scan_three_source" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.scan_three_source))

private theorem six_forward_ports (s q r e p : Nat)
    (hs : s≤1) (hq : q≤1) (hr : r=1+s)
    (he : e=2*r+q) (hp : p=e+2) (hsix : p=6) :
    s=1 ∧ q=0 ∧ r=2 ∧ e=4 := by
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem eleven_small_source (b t a d z k : Nat)
    (hb : b≤11) (ht : t≤1) (ha : a≤1) (hz : z≤1) (hk : k≤1)
    (hbq : (b+t)/10=1)
    (hd : d=((b%10+(b+t)%10)+1)%10+
      (11+((b%10+(b+t)%10)+a)/10)%10)
    (hdq : (d+z)/10=0)
    (hcq : ((d+1)%10+(d+z)%10+k)/10=1) :
    b=11 := by
  have hrows : b=9 ∨ b=10 ∨ b=11 := by omega
  rcases hrows with rfl | rfl | h11
  · have ht1 : t=1 := by omega
    have hd2 : d≤2 := by omega
    have hc6 : (d+1)%10+(d+z)%10≤6 := by omega
    omega
  · have hd3 : d≤3 := by omega
    have hc8 : (d+1)%10+(d+z)%10≤8 := by omega
    omega
  · exact h11

private theorem excess_empty_impossible (b i p : Nat)
    (hs : p+i=b) (hh : 8+i+p=b+10) : False := by
  omega

private theorem five_low_zero_source (d s : Nat)
    (hs : s≤1) (hlow : (d+1)/10=0)
    (hh : 5=(d+1)%10+(3+(d+s)/10)) : d=1 := by
  omega

private theorem bit_not_one_zero (t : Nat) (ht : t≤1) (hne : t≠1) :
    t=0 := by
  omega

private theorem fixed_four_alignment (z : Nat) (hz : z≤1) :
    (4+z)/10=0 ∧ (4+z)%10=4+z ∧
      (4+1)%10+(4+z)%10=9+z := by
  constructor
  · omega
  constructor <;> omega

private theorem nine_small_remainder (z : Nat) (hz : z≤1) :
    (9+z+1)%10=z := by
  omega

private theorem small_ne_four (z : Nat) (hz : z≤1) : z≠4 := by
  omega

/-- The excess-cell supplier is reused with the full source identity.
The empty source is excluded by its actual final pad, without a target
nonemptiness assumption. -/
theorem phase38_excess_ten_exact_source
    (R Z : List Nat) (i p b : Nat) (hR : bounded R) (hi : i≤1)
    (hstate : p+i=b+exitCarry R.reverse 0)
    (hmap : phase38Scan R i p=(b+10)::Z) :
    ∃ A, R=9::A ∧ bounded A ∧ i=0 ∧
      exitCarry A.reverse 0=1 ∧ A≠[] ∧ Z=phase38Scan A 0 0 := by
  cases R with
  | nil =>
    have hs : p+i=b := by simpa only [List.reverse_nil,exitCarry,Nat.add_zero] using hstate
    have hh : 8+i+p=b+10 := by
      simpa only [phase38Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hmap
    exact False.elim (excess_empty_impossible b i p hs hh)
  | cons a A =>
    have ha : a≤18 := hR a List.mem_cons_self
    have hA : bounded A := fun x hx => hR x (List.mem_cons_of_mem a hx)
    have hs : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hstate' : p+i=b+(a+exitCarry A.reverse 0)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hstate
    have hc := List.cons.inj ((phase38_scan_cons a A i p).symm.trans hmap)
    have he := sixth6_scan_excess_cell a i (exitCarry A.reverse 0) p b
      ha hi hs hstate' hc.1
    have hAne : A≠[] := by
      intro hn
      have hbad : (0:Nat)=1 := by
        simpa only [hn,List.reverse_nil,exitCarry] using he.2.2
      exact (by decide : (0:Nat)≠1) hbad
    refine ⟨A,?_,hA,he.2.1,he.2.2,hAne,?_⟩
    · exact congrArg (fun n : Nat => n::A) he.1
    · simpa only [he.1,he.2.1,he.2.2,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using hc.2.symm

/-- The suffix V belongs to the original phase38 source. The first three
source cells are retained explicitly, so no unrelated preimage is chosen. -/
theorem phase38_eighteen_three_five_eleven_exact_suffix
    (S E : List Nat) (hS : bounded S) (hE : bounded E)
    (h38 : phase8Prefix S 8=11::6::11::18::3::5::11::E) :
    ∃ (a0 a1 a2 : Nat) (V : List Nat),
      S=a0::a1::a2::9::13::1::9::V ∧
      bounded V ∧ V≠[] ∧ exitCarry V.reverse 0=1 ∧
      E=phase38Scan V 0 0 ∧ E≠[] ∧ exitCarry E.reverse 1=0 := by
  have hstart : (7+exitCarry S.reverse 0)+1=8+exitCarry S.reverse 0 := by
    exact (Nat.add_right_comm 7 (exitCarry S.reverse 0) 1).trans rfl
  have hmap0 : phase38Scan S 1 (7+exitCarry S.reverse 0)=
      11::6::11::18::3::5::11::E := h38
  obtain ⟨a0,A0,hS0,hA0,hi1,hcut1,hstate1⟩ :=
    o17_scan_normal_step S (6::11::18::3::5::11::E)
      1 (7+exitCarry S.reverse 0) 8 11 hS (by decide)
      (by intro hn; cases hn) hstart (by decide) (by decide) hmap0
  obtain ⟨a1,A1,hS1,hA1,hi2,hcut2,hstate2⟩ :=
    o17_scan_normal_step A0 (11::18::3::5::11::E)
      ((a0+1)/10) ((a0+exitCarry A0.reverse 0)%10) 3 6
      hA0 hi1 (by intro hn; cases hn) hstate1
      (by decide) (by decide) hcut1.symm
  obtain ⟨a2,A2,hS2,hA2,hi3,hcut3,hstate3⟩ :=
    o17_scan_normal_step A1 (18::3::5::11::E)
      ((a1+(a0+1)/10)/10) ((a1+exitCarry A1.reverse 0)%10) 3 11
      hA1 hi2 (by intro hn; cases hn) hstate2
      (by decide) (by decide) hcut2.symm
  obtain ⟨C,hA2shape,hC,hi0,hCr,hCne,hCcut⟩ :=
    phase38_excess_ten_exact_source A2 (3::5::11::E)
      ((a2+(a1+(a0+1)/10)/10)/10) ((a2+exitCarry A2.reverse 0)%10)
      8 hA2 hi3 hstate3 hcut3.symm
  obtain ⟨c,D,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  have hc : c≤18 := hC c (by rw [hCshape]; exact List.mem_cons_self)
  have hD : bounded D := by
    intro x hx
    exact hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
  have hs : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hquot : (c+exitCarry D.reverse 0)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have hmapC : phase38Scan (c::D) 0 0=3::5::11::E := by
    simpa only [hCshape] using hCcut.symm
  have heC := List.cons.inj ((phase38_scan_cons c D 0 0).symm.trans hmapC)
  have hmod : c%10=3 := by simpa only [Nat.add_zero] using heC.1
  have hc13 := sixth6_scan_three_source c (exitCarry D.reverse 0) hc hs hquot hmod
  have hDcut : 5::11::E=phase38Scan D 1 (3+exitCarry D.reverse 0) := by
    simpa only [hc13.1,Nat.add_zero,Nat.reduceDiv,hc13.2] using heC.2.symm
  have hDstate : (3+exitCarry D.reverse 0)+1=4+exitCarry D.reverse 0 :=
    (Nat.add_right_comm 3 (exitCarry D.reverse 0) 1).trans rfl
  obtain ⟨d,F,hDshape,hF,hiF,hFcut,hFstate⟩ :=
    o17_scan_normal_step D (11::E) 1 (3+exitCarry D.reverse 0) 4 5
      hD (by decide) (by intro hn; cases hn) hDstate
      (by decide) (by decide) hDcut.symm
  obtain ⟨V,hFshape,hV,hdlow,hVr,hVne,hEword⟩ :=
    phase38_excess_ten_exact_source F E ((d+1)/10)
      ((d+exitCarry F.reverse 0)%10) 1 hF hiF hFstate hFcut.symm
  have ht : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hdhead : 5=(d+1)%10+(3+(d+exitCarry F.reverse 0)/10) := by
    simpa only [hDshape,phase38_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry] using congrArg (fun X : List Nat => X.headD 0) hDcut
  have hd1 := five_low_zero_source d (exitCarry F.reverse 0) ht hdlow hdhead
  have hSshape : S=a0::a1::a2::9::13::1::9::V := by
    rw [hS0,hS1,hS2,hA2shape,hCshape,hc13.1,hDshape,hd1,hFshape]
  have hEne : E≠[] := by
    obtain ⟨v,V0,hVshape⟩ := List.exists_cons_of_ne_nil hVne
    intro hn
    have hbad : ([] : List Nat)=phase38Scan (v::V0) 0 0 := by
      simpa only [hn,hVshape] using hEword
    rw [phase38_scan_cons] at hbad
    cases hbad
  have hEbit : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hEnot : exitCarry E.reverse 1≠1 := by
    intro hone
    have hImage : bounded (phase38Scan V 0 0) := by simpa only [←hEword] using hE
    exact phase38_zero_scan_reverse_one_impossible V hV hImage hVr
      (by simpa only [←hEword] using hone)
  exact ⟨a0,a1,a2,V,hSshape,hV,hVne,hVr,hEword,hEne,
    bit_not_one_zero (exitCarry E.reverse 1) hEbit hEnot⟩

private theorem two_quotient_zero (t : Nat) (ht : t≤1) :
    (2+t)/10=0 := by
  omega

/-- Head selection uses the complete phase40 terminal10 cut. In particular,
the empty B case cannot be replaced by a head-only argument. -/
theorem phase40_six_eleven_source_head
    (B H D C : List Nat)
    (hB : bounded B) (hH : bounded H) (hD : bounded D) (hC : bounded C)
    (hBupper : B.headD 0≤11) (hBr : exitCarry B.reverse 1=1)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hDr : exitCarry D.reverse 1=0)
    (hCword : C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hCr : exitCarry C.reverse 0=1)
    (h40 : elevenFollowingPhase40 11 H=D++[10]) :
    B≠[] ∧ B.headD 0=11 := by
  have hDne : D≠[] := by
    intro hn
    have he : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hDr
    exact (by decide : (1:Nat)≠0) he
  obtain ⟨d,D0,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hD0 : bounded D0 := by
    intro x hx
    exact hD x (by rw [hDshape]; exact List.mem_cons_of_mem d hx)
  have hz : exitCarry D0.reverse 1≤1 := exit_bound D0.reverse 1 (by decide)
    (fun x hx => hD0 x (List.mem_reverse.mp hx))
  have hdq : (d+exitCarry D0.reverse 1)/10=0 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry] using hDr
  have hBne : B≠[] := by
    intro hn
    have hHnil : H=[] := hHword.trans (by rw [hn] <;> rfl)
    have hh : ([7] : List Nat)=(d::D0)++[10] := by
      simpa only [hHnil,hDshape,elevenFollowingPhase40,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h40
    have ht : ([] : List Nat)=D0++[10] := by
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
    have hr : 10::D0.reverse=([] : List Nat) := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append] using congrArg List.reverse ht.symm
    cases hr
  obtain ⟨b,B0,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤11 := by simpa only [hBshape,List.headD_cons] using hBupper
  have hB0 : bounded B0 := by
    intro x hx
    exact hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have ht : exitCarry B0.reverse 1≤1 := exit_bound B0.reverse 1 (by decide)
    (fun x hx => hB0 x (List.mem_reverse.mp hx))
  have hbq : (b+exitCarry B0.reverse 1)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using hBr
  let g := b%10+(b+exitCarry B0.reverse 1)%10
  let H0 := N152CarrySeparation.NeutralRunInverse.aligned B0 (b/10) 1
  have hHshape : H=g::H0 := by
    simpa only [hBshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      Nat.add_zero,g,H0] using hHword
  have hH0 : bounded H0 := by
    intro x hx
    exact hH x (by rw [hHshape]; exact List.mem_cons_of_mem g hx)
  have ha : exitCarry H0.reverse 1≤1 := exit_bound H0.reverse 1 (by decide)
    (fun x hx => hH0 x (List.mem_reverse.mp hx))
  let c := (d+1)%10+(d+exitCarry D0.reverse 1)%10
  let C0 := N152CarrySeparation.NeutralRunInverse.aligned D0 ((d+1)/10) 1
  have hCshape : C=c::C0 := by
    simpa only [hDshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,c,C0] using hCword
  have hC0 : bounded C0 := by
    intro x hx
    exact hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
  have hk : exitCarry C0.reverse 0≤1 := exit_bound C0.reverse 0 (by decide)
    (fun x hx => hC0 x (List.mem_reverse.mp hx))
  have hcq : (c+exitCarry C0.reverse 0)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have hdhead : d=(g+1)%10+(11+(g+exitCarry H0.reverse 1)/10)%10 := by
    simpa only [hDshape,hHshape,elevenFollowingPhase40,digits,
      List.reverse_cons,exit_append,exitCarry,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => X.headD 0) h40).symm
  have hb11 := eleven_small_source b (exitCarry B0.reverse 1)
    (exitCarry H0.reverse 1) d (exitCarry D0.reverse 1)
    (exitCarry C0.reverse 0) hb ht ha hz hk hbq hdhead hdq hcq
  exact ⟨hBne,by simpa only [hBshape,List.headD_cons] using hb11⟩

/-- The selected predecessor belongs to the same complete phase38/40
sources and to the same aligned phase42 word. -/
theorem phase38_phase40_six_complete_sources
    (S B G W Z : List Nat)
    (hS : bounded S) (hB : bounded B) (hG : bounded G)
    (hW : bounded W) (hZ : bounded Z)
    (hBr : exitCarry B.reverse 1=1)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned (5::B) 0 1)
    (hW9 : W.headD 0=9) (hWtr : exitCarry W.tail.reverse 1=0)
    (hZword : Z=N152CarrySeparation.NeutralRunInverse.aligned W 1 1)
    (h38 : phase8Prefix S 8=11::6::11::18::3::5::B)
    (h40 : elevenFollowingPhase40 17 (7::G)=(15::W)++[10])
    (hZtr : exitCarry Z.tail.reverse 0=1) :
    ∃ (a0 a1 a2 : Nat) (V E H D C : List Nat) (z : Nat),
      S=a0::a1::a2::9::13::1::9::V ∧
      B=11::E ∧ G=11::2::H ∧ W=9::4::D ∧ Z=9::(9+z)::C ∧
      bounded V ∧ bounded E ∧ bounded H ∧ bounded D ∧ bounded C ∧
      V≠[] ∧ E≠[] ∧ exitCarry V.reverse 0=1 ∧ exitCarry E.reverse 1=0 ∧
      E=phase38Scan V 0 0 ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned E 1 1 ∧
      z=exitCarry D.reverse 1 ∧ z≤1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 ∧
      exitCarry ((9+z)::C).reverse 0=1 ∧
      elevenFollowingPhase40 11 (2::H)=(4::D)++[10] := by
  let H0 := N152CarrySeparation.NeutralRunInverse.aligned B 0 1
  have hGshape : G=11::H0 := by
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,hBr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,H0] using hGword
  have hH0 : bounded H0 := by
    intro x hx
    exact hG x (by rw [hGshape]; exact List.mem_cons_of_mem 11 hx)
  have hWne : W≠[] := by
    intro hn
    have he : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hW9
    exact (by decide : (0:Nat)≠9) he
  obtain ⟨w,D0,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hw9 : w=9 := by simpa only [hWcons,List.headD_cons] using hW9
  have hWshape : W=9::D0 := hWcons.trans (congrArg (fun n : Nat => n::D0) hw9)
  have hD0 : bounded D0 := by
    intro x hx
    exact hW x (by rw [hWshape]; exact List.mem_cons_of_mem 9 hx)
  have hD0r : exitCarry D0.reverse 1=0 := by
    simpa only [hWshape,List.tail_cons] using hWtr
  let C0 := N152CarrySeparation.NeutralRunInverse.aligned D0 1 1
  have hZshape : Z=9::C0 := by
    simpa only [hWshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,hD0r,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,C0] using hZword
  have hC0 : bounded C0 := by
    intro x hx
    exact hZ x (by rw [hZshape]; exact List.mem_cons_of_mem 9 hx)
  have hC0r : exitCarry C0.reverse 0=1 := by
    simpa only [hZshape,List.tail_cons] using hZtr
  have hfirst := (List.cons.inj
    ((eleven_phase40_seventeen_seven_factor G hG).symm.trans h40)).2
  have hsecond : elevenOpeningSevenTail (11::H0)=(9::D0)++[10] := by
    simpa only [hGshape,hWshape] using hfirst
  have hcut40 : elevenFollowingPhase40 11 H0=D0++[10] :=
    (List.cons.inj ((phase40_eleven_complete_factor H0 hH0).symm.trans hsecond)).2
  have hb := phase40_six_eleven_source_head B H0 D0 C0 hB hH0 hD0 hC0
    (phase38_eighteen_three_five_following_upper S B hS h38)
    hBr rfl hD0r rfl hC0r hcut40
  obtain ⟨b,E,hBcons⟩ := List.exists_cons_of_ne_nil hb.1
  have hb11 : b=11 := by simpa only [hBcons,List.headD_cons] using hb.2
  have hBshape : B=11::E := hBcons.trans (congrArg (fun n : Nat => n::E) hb11)
  have hE : bounded E := by
    intro x hx
    exact hB x (by rw [hBshape]; exact List.mem_cons_of_mem 11 hx)
  have h38E : phase8Prefix S 8=11::6::11::18::3::5::11::E := by
    simpa only [hBshape] using h38
  obtain ⟨a0,a1,a2,V,hSshape,hV,hVne,hVr,hEword,hEne,hEr⟩ :=
    phase38_eighteen_three_five_eleven_exact_suffix S E hS hE h38E
  let H := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  have hHshape : H0=2::H := by
    simp only [H0,hBshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,hEr,
      Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,H]
  have hH : bounded H := by
    intro x hx
    exact hH0 x (by rw [hHshape]; exact List.mem_cons_of_mem 2 hx)
  have hHr : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have h2q := two_quotient_zero (exitCarry H.reverse 1) hHr
  have hD0ne : D0≠[] := by
    intro hn
    have he : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hD0r
    exact (by decide : (1:Nat)≠0) he
  obtain ⟨d,D,hDcons⟩ := List.exists_cons_of_ne_nil hD0ne
  have hd4 : d=4 := by
    simpa only [hHshape,hDcons,elevenFollowingPhase40,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,h2q,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd] using
      (congrArg (fun X : List Nat => X.headD 0) hcut40).symm
  have hDshape : D0=4::D := hDcons.trans (congrArg (fun n : Nat => n::D) hd4)
  have hD : bounded D := by
    intro x hx
    exact hD0 x (by rw [hDshape]; exact List.mem_cons_of_mem 4 hx)
  let z := exitCarry D.reverse 1
  have hz : z≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let C := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hfixed := fixed_four_alignment z hz
  have hCshape : C0=(9+z)::C := by
    change N152CarrySeparation.NeutralRunInverse.aligned D0 1 1=(9+z)::C
    rw [hDshape,N152CarrySeparation.NeutralRunInverse.aligned_cons]
    change ((4+1)%10+(4+z)%10)::C=(9+z)::C
    exact congrArg (fun n : Nat => n::C) hfixed.2.2
  refine ⟨a0,a1,a2,V,E,H,D,C,z,hSshape,hBshape,?_,?_,?_,
    hV,hE,hH,hD,?_,hVne,hEne,hVr,hEr,hEword,rfl,rfl,hz,rfl,?_,?_⟩
  · simpa only [hHshape] using hGshape
  · simpa only [hDshape] using hWshape
  · simpa only [hCshape] using hZshape
  · intro x hx
    exact hC0 x (by rw [hCshape]; exact List.mem_cons_of_mem (9+z) hx)
  · simpa only [hCshape] using hC0r
  · simpa only [hHshape,hDshape] using hcut40

private theorem small_aligned_arithmetic (z r v : Nat)
    (hz : z≤1) (hr : r≤1) (hv : v≤1) :
    z/10=0 ∧ z%10=z ∧ (z+r)%10=z+r ∧
      z+(z+r)=2*z+r ∧ 2*z+r≤3 ∧ (2*z+r+v)/10=0 := by
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem four_next_bounds (z r : Nat) (hz : z≤1) (hr : r≤1) :
    4≤(2*z+r)+4 ∧ (2*z+r)+4≤7 ∧ (2*z+r)+4≠16 := by
  constructor
  · omega
  constructor <;> omega

/-- The singleton target border is tested against the true terminal4. -/
theorem phase42_nine_small_following
    (C R : List Nat) (z : Nat) (hz : z≤1)
    (hCr : exitCarry ((9+z)::C).reverse 0=1)
    (h42 : elevenFollowingPhase42 (11::9::(9+z)::C)=(5::2::R)++[4]) :
    R≠[] ∧ R.headD 0=z ∧
      nineOnePhase42Tail ((9+z)::C)=R++[4] := by
  have hf := phase42_nine_one_complete_factor ((9+z)::C) hCr
  have hc : nineOnePhase42Tail ((9+z)::C)=R++[4] :=
    (List.cons.inj (List.cons.inj (hf.symm.trans h42)).2).2
  have hm := nine_small_remainder z hz
  have hh : z=(R++[4]).headD 0 := by
    simpa only [nineOnePhase42Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,hm] using
      congrArg (fun X : List Nat => X.headD 0) hc
  have hRne : R≠[] := by
    intro hn
    have hb : z=4 := by simpa only [hn,List.nil_append,List.headD_cons] using hh
    exact small_ne_four z hz hb
  obtain ⟨r,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hrz : r=z := by
    simpa only [hRshape,List.cons_append,List.headD_cons] using hh.symm
  exact ⟨hRne,by simpa only [hRshape,List.headD_cons] using hrz,hc⟩

def fourPhase44Tail (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E 0++[8+exitCarry E 0])
    (4::(digits E.reverse 0).reverse)

/-- The zero reverse port is attached to the same full E. -/
theorem phase44_four_complete_factor (E : List Nat)
    (hEr : exitCarry E.reverse 0=0) :
    thirteenElevenPhase44Tail (4::E)=6::fourPhase44Tail E := by
  unfold thirteenElevenPhase44Tail fourPhase44Tail
  rw [ffba_seven_eight_reverse_digits_cons 4 E 0] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,hEr,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- The second true phase44 coefficient, including the target-singleton
border. No nonemptiness of the remaining source X is assumed. -/
theorem phase44_six_next_source
    (X E P : List Nat) (z : Nat)
    (hz : z≤1) (hX : bounded X) (hE : bounded E)
    (hEword : E=N152CarrySeparation.NeutralRunInverse.aligned (z::X) 0 0)
    (h44 : thirteenElevenPhase44Tail (4::E)=(6::P)++[16]) :
    P≠[] ∧ P.headD 0=2*z+exitCarry X.reverse 0+4 ∧
      4≤P.headD 0 ∧ P.headD 0≤7 ∧
      fourPhase44Tail E=P++[16] ∧ exitCarry E.reverse 0=0 := by
  have hr : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  let F := N152CarrySeparation.NeutralRunInverse.aligned X 0 0
  have hs0 := small_aligned_arithmetic z (exitCarry X.reverse 0) 0 hz hr (by decide)
  have hEshape : E=(2*z+exitCarry X.reverse 0)::F := by
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,
      Nat.add_zero,hs0.1,hs0.2.1,hs0.2.2.1,hs0.2.2.2.1,F] using hEword
  have hF : bounded F := by
    intro x hx
    exact hE x (by rw [hEshape]; exact List.mem_cons_of_mem _ hx)
  have hv : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hs := small_aligned_arithmetic z (exitCarry X.reverse 0)
    (exitCarry F.reverse 0) hz hr hv
  have hEr : exitCarry E.reverse 0=0 := by
    simpa only [hEshape,List.reverse_cons,exit_append,exitCarry] using hs.2.2.2.2.2
  have hc : fourPhase44Tail E=P++[16] :=
    (List.cons.inj ((phase44_four_complete_factor E hEr).symm.trans h44)).2
  have hemod : (2*z+exitCarry X.reverse 0)%10=2*z+exitCarry X.reverse 0 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hs.2.2.2.2.1 (by decide : (3:Nat)<10))
  have hh : (2*z+exitCarry X.reverse 0)+4=(P++[16]).headD 0 := by
    simpa only [hEshape,fourPhase44Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,hemod] using
      congrArg (fun X : List Nat => X.headD 0) hc
  have hbounds := four_next_bounds z (exitCarry X.reverse 0) hz hr
  have hPne : P≠[] := by
    intro hn
    have he : (2*z+exitCarry X.reverse 0)+4=16 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hh
    exact hbounds.2.2 he
  obtain ⟨p,P0,hPshape⟩ := List.exists_cons_of_ne_nil hPne
  have hhead : P.headD 0=2*z+exitCarry X.reverse 0+4 := by
    simpa only [hPshape,List.cons_append,List.headD_cons] using hh.symm
  exact ⟨hPne,hhead,by simpa only [hhead] using hbounds.1,
    by simpa only [hhead] using hbounds.2.1,hc,hEr⟩

/-- Every source and suffix is attached to the original Q and to both
complete terminal cuts. V is the seventh tail of the actual S38. -/
def EighteenThreeSixSources (Q : Nat → List Nat) : Prop :=
  ∃ (T37 S38 V E H D C X F P : List Nat) (a0 a1 a2 z : Nat),
    Q 37=8::T37 ∧ Q 38=S38++[8] ∧
    S38=N152CarrySeparation.NeutralRunInverse.aligned T37 0 0 ∧
    S38=a0::a1::a2::9::13::1::9::V ∧
    Q 39=11::6::11::18::3::5::11::E ∧
    Q 40=2::14::3::17::7::11::2::H ∧
    Q 41=10::7::8::11::15::9::4::D ∧
    Q 42=1::15::17::3::11::9::(9+z)::C ∧
    Q 43=6::7::14::11::5::2::z::X ∧
    Q 44=12::15::9::3::11::4::F ∧
    Q 45=8::9::5::13::5::6::P ∧
    bounded T37 ∧ bounded S38 ∧ bounded V ∧ bounded E ∧ bounded H ∧
    bounded D ∧ bounded C ∧ bounded X ∧ bounded F ∧ bounded P ∧
    T37≠[] ∧ V≠[] ∧ E≠[] ∧ P≠[] ∧
    exitCarry T37 0=0 ∧ exitCarry T37.reverse 0=0 ∧
    exitCarry V.reverse 0=1 ∧ exitCarry E.reverse 1=0 ∧
    E=phase38Scan V 0 0 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned E 1 1 ∧
    z=exitCarry D.reverse 1 ∧ z≤1 ∧
    C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 ∧
    F=N152CarrySeparation.NeutralRunInverse.aligned (z::X) 0 0 ∧
    exitCarry ((9+z)::C).reverse 0=1 ∧
    exitCarry (z::X).reverse 0=0 ∧ exitCarry F.reverse 0=0 ∧
    exitCarry (2::z::X) 0=0 ∧
    exitCarry (6::P) 0=1 ∧ exitCarry (6::P).reverse 1=0 ∧
    phase8Prefix S38 8=11::6::11::18::3::5::11::E ∧
    elevenFollowingPhase40 17 (7::11::2::H)=(15::9::4::D)++[10] ∧
    elevenFollowingPhase40 11 (2::H)=(4::D)++[10] ∧
    elevenFollowingPhase42 (11::9::(9+z)::C)=(5::2::z::X)++[4] ∧
    nineOnePhase42Tail ((9+z)::C)=(z::X)++[4] ∧
    thirteenElevenPhase44Tail (4::F)=(6::P)++[16] ∧
    fourPhase44Tail F=P++[16] ∧
    P.headD 0=2*z+exitCarry X.reverse 0+4 ∧ 4≤P.headD 0 ∧ P.headD 0≤7

abbrev MiddleThirteenElevenEighteenThreeSixTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=3 →
    (Q 45).tail.tail.tail.tail.tail.headD 0=6 →
      EighteenThreeSixSources Q)

/-- The entire previous producer is retained before selecting sixth6. -/
theorem middle_thirteen_eleven_eighteen_three_six_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q) :
    MiddleThirteenElevenEighteenThreeSixTrace Q := by
  refine ⟨hKeep,?_⟩
  intro hThree hSix
  have hForward := hKeep.1.1
  obtain ⟨hZActual,hRhead,hEhead,hPhead,hsBound,hqBound,hp4,hp7⟩ :=
    hForward.2 hThree
  have hports := six_forward_ports
    (exitCarry (Q 42).tail.tail.tail.tail.tail.tail.reverse 0)
    (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0)
    ((Q 43).tail.tail.tail.tail.tail.headD 0)
    ((Q 44).tail.tail.tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.tail.tail.headD 0)
    hsBound hqBound hRhead hEhead hPhead hSix
  obtain ⟨hAne,hAfive,hAt,hGeleven,hWnine,hWtail⟩ := hForward.1.2 hThree
  have hResidue : MiddleThirteenElevenPhase42ResidueTrace Q := hForward.1.1
  have hOpening : MiddleThirteenElevenOpeningTrace Q := hResidue.1.1.1
  obtain ⟨hJoined,h37,p,d,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpeningRows,hupper,h40,h42⟩ := hOpening
  have hu : u=3 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hThree
  have selected := eighteen_three_opening_row_select p u (exitCarry A.reverse 1)
    f x (exitCarry W.reverse 1) y hOpeningRows hu
  have hd : d=17 := by
    rcases hRows with h13 | h18
    · exact False.elim ((by decide : (13:Nat)≠18) (h13.1.symm.trans selected.1))
    · exact h18.2.2.1
  have hA5 : A.headD 0=5 := by
    simpa only [hQ39,List.tail_cons] using hAfive
  have hAne' : A≠[] := by simpa only [hQ39,List.tail_cons] using hAne
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne'
  have ha5 : a=5 := by simpa only [hAcons,List.headD_cons] using hA5
  have hAshape : A=5::B := hAcons.trans (congrArg (fun n : Nat => n::B) ha5)
  have hB : bounded B := by
    intro b hb
    exact hA b (by rw [hAshape]; exact List.mem_cons_of_mem 5 hb)
  have hBr : exitCarry B.reverse 1=1 := by
    simpa only [hQ39,hAshape,List.tail_cons] using hAt
  have hGselected : G=N152CarrySeparation.NeutralRunInverse.aligned (5::B) 0 1 := by
    simpa only [hu,hAshape,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have hW9 : W.headD 0=9 := by simpa only [hQ41,List.tail_cons] using hWnine
  have hWtr : exitCarry W.tail.reverse 1=0 := by
    simpa only [hQ41,List.tail_cons] using hWtail
  have h40selected : elevenFollowingPhase40 17 (7::G)=(15::W)++[10] := by
    simpa only [hd,selected.2.2.1,selected.2.2.2.1] using h40
  have h42selected : elevenFollowingPhase42 (11::Z)=(5::R)++[4] := by
    simpa only [selected.2.2.2.2.2] using h42
  have hs : exitCarry Z.tail.reverse 0=1 := by
    simpa only [hQ42,List.tail_cons] using hports.1
  have hR2 : R.headD 0=2 := by
    simpa only [hQ43,List.tail_cons] using hports.2.2.1
  have hRq : exitCarry R.tail.reverse 0=0 := by
    simpa only [hQ43,List.tail_cons] using hports.2.1
  obtain ⟨T37,S38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hS38word,
    hS38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have hQ39selected : Q 39=11::6::11::18::3::5::B := by
    simpa only [selected.1,hu,hAshape] using hQ39
  have h38 : phase8Prefix S38 8=11::6::11::18::3::5::B :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39selected)
  obtain ⟨a0,a1,a2,V,E,H,D,C,z,hS38shape,hBshape,hGshape,hWshape,hZshape,
    hV,hE,hH,hD,hC,hVne,hEne,hVr,hEr,hEword,hHword,hzdef,hz,hCword,
    hCr,hCut40⟩ :=
    phase38_phase40_six_complete_sources S38 B G W Z
      hS38 hB hG hW hZ hBr hGselected hW9 hWtr hZword h38 h40selected hs
  obtain ⟨r,R0,hRcons⟩ := List.exists_cons_of_ne_nil hRne
  have hr2 : r=2 := by simpa only [hRcons,List.headD_cons] using hR2
  have hRshape : R=2::R0 := hRcons.trans (congrArg (fun n : Nat => n::R0) hr2)
  have h42cut : elevenFollowingPhase42 (11::9::(9+z)::C)=(5::2::R0)++[4] := by
    simpa only [hZshape,hRshape] using h42selected
  have hNext := phase42_nine_small_following C R0 z hz hCr h42cut
  obtain ⟨r0,X,hR0cons⟩ := List.exists_cons_of_ne_nil hNext.1
  have hr0z : r0=z := by simpa only [hR0cons,List.headD_cons] using hNext.2.1
  have hR0shape : R0=z::X := hR0cons.trans (congrArg (fun n : Nat => n::X) hr0z)
  have hX : bounded X := by
    intro b hb
    exact hR b (by rw [hRshape,hR0shape]; exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem z hb))
  have hR0r : exitCarry (z::X).reverse 0=0 := by
    simpa only [hRshape,hR0shape,List.tail_cons] using hRq
  have hFive : MiddleThirteenElevenFiveTrace Q := hJoined.2.2.2.2.2
  obtain ⟨R5,E5,P5,Y5,hFive42,hFive43,hFive44,hFive45,hR5,hE5,hP5,hY5,
    hR5ne,hP5ne,hE5word,hR5f,hR5r,hP5f,hP5r,hFive42cut,hFive44cut,hTail44⟩ := hFive
  have hRR : R5=R := by
    simpa only [hQ43,List.tail_cons] using
      (congrArg (fun X : List Nat => X.tail.tail.tail.tail.tail) hFive43).symm
  let F := N152CarrySeparation.NeutralRunInverse.aligned (z::X) 0 0
  have hE5shape : E5=4::F := by
    simpa only [hRR,hRshape,hR0shape,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hR0r,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,F] using hE5word
  have hF : bounded F := by
    intro b hb
    exact hE5 b (by rw [hE5shape]; exact List.mem_cons_of_mem 4 hb)
  obtain ⟨p5,P,hP5cons⟩ := List.exists_cons_of_ne_nil hP5ne
  have hp6 : p5=6 := by
    simpa only [hFive45,hP5cons,List.tail_cons,List.headD_cons] using hSix
  have hP5shape : P5=6::P := hP5cons.trans (congrArg (fun n : Nat => n::P) hp6)
  have hP : bounded P := by
    intro b hb
    exact hP5 b (by rw [hP5shape]; exact List.mem_cons_of_mem 6 hb)
  have h44cut : thirteenElevenPhase44Tail (4::F)=(6::P)++[16] := by
    simpa only [hE5shape,hP5shape] using hTail44
  have hNext44 := phase44_six_next_source X F P z hz hX hF rfl h44cut
  refine ⟨T37,S38,V,E,H,D,C,X,F,P,a0,a1,a2,z,hQ37,hQ38,hS38word,hS38shape,
    ?_,?_,?_,?_,?_,?_,?_,hT37,hS38,hV,hE,hH,hD,hC,hX,hF,hP,
    hT37ne,hVne,hEne,hNext44.1,hT37f,hT37r,hVr,hEr,hEword,hHword,hzdef,hz,
    hCword,rfl,hCr,hR0r,hNext44.2.2.2.2.2,?_,?_,?_,?_,?_,hCut40,?_,?_,
    h44cut,hNext44.2.2.2.2.1,hNext44.2.1,hNext44.2.2.1,hNext44.2.2.2.1⟩
  · simpa only [hBshape] using hQ39selected
  · simpa only [hd,selected.2.2.1,hGshape] using hQ40
  · simpa only [selected.2.2.2.1,hWshape] using hQ41
  · simpa only [selected.2.2.2.2.2,hZshape] using hQ42
  · simpa only [hRshape,hR0shape] using hQ43
  · simpa only [hE5shape] using hFive44
  · simpa only [hP5shape] using hFive45
  · simpa only [hRR,hRshape,hR0shape] using hR5f
  · simpa only [hP5shape] using hP5f
  · simpa only [hP5shape] using hP5r
  · simpa only [hBshape] using h38
  · simpa only [hGshape,hWshape] using h40selected
  · simpa only [hR0shape] using h42cut
  · simpa only [hR0shape] using hNext.2.2

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_six_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((((((((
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
      MiddleThirteenElevenEighteenThreeSixTrace Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_seven_excluded Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_six_sources Q
    (old.2 h11 hr hMid h13 hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_six_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((((((((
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
      MiddleThirteenElevenEighteenThreeSixTrace Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_seven_excluded Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_six_sources Q
    (old.2 h11 hr hMid h13 hEleven)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.phase38_excess_ten_exact_source
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.phase38_eighteen_three_five_eleven_exact_suffix
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.phase40_six_eleven_source_head
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.phase38_phase40_six_complete_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.phase42_nine_small_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.phase44_four_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.phase44_six_next_source
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.middle_thirteen_eleven_eighteen_three_six_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_six_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_six_sources

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources
end UniformCapLeftTailDynamics
