import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightFollowing

/-! Link the identical phase42 suffix to its complete phase44 image. The actual
reverse ports restrict the same phase40 following word; the complete phase38
scan then excludes one correlated predecessor row. Every old producer remains.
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

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightFollowing

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightLinked

private theorem eight_aligned_arithmetic (q e : Nat)
    (hq : q≤1) (he : e≤1) :
    (8+1)%10+(8+q)%10=17+q ∧
    (17+q+e)/10=1 ∧ (17+q+1)%10+2=10+q := by
  have hqs : q=0 ∨ q=1 := by omega
  have hes : e=0 ∨ e=1 := by omega
  rcases hqs with rfl | rfl <;> rcases hes with rfl | rfl <;> decide

private theorem ten_add_zero_quotient_impossible (q c : Nat)
    (h : (10+q+c)/10=0) : False := by
  omega

private theorem four_or_five (z : Nat) (hlo : 4≤z) (hhi : z≤5) :
    z=4 ∨ z=5 := by
  omega

private theorem four_five_aligned_arithmetic (z w : Nat)
    (hz : z=4 ∨ z=5) (hw : w≤1) :
    z/10=0 ∧ z%10+(z+w)%10=2*z+w := by
  have hws : w=0 ∨ w=1 := by omega
  rcases hz with rfl | rfl <;> rcases hws with rfl | rfl <;> decide

private theorem four_five_following_one (z w m e r c : Nat)
    (hz : z=4 ∨ z=5) (hw : w≤1) (he : e≤1)
    (hm : m=2*z+w)
    (hr : r=(m+1)%10+6+(m+e)/10)
    (hout : (r+c)/10=0) (hNo : r≠8) : w=1 := by
  have hws : w=0 ∨ w=1 := by omega
  rcases hz with rfl | rfl <;> rcases hws with rfl | rfl
  all_goals first | rfl | omega

private theorem high_small_aligned_head (a q : Nat)
    (ha : a≤11) (hq : q≤1) (hquot : (a+q)/10=1) :
    (a+1)%10+(a+q)%10≤4 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
      a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
  rcases has with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem small_head_zero_arithmetic (a c : Nat)
    (ha : a≤4) (hc : c≤1) : a%10=a ∧ (a+c)/10=0 := by
  constructor <;> omega

private theorem bit_mod_ten (c : Nat) (hc : c≤1) : c%10=c := by
  omega

/-- The actual low1/high0 alignment makes head8 incompatible with the
same complete phase44 terminal16 image and its reverse-one zero outlet. -/
theorem phase44_eleven_low_one_eight_impossible
    (R E S : List Nat) (hR : bounded R) (hE : bounded E) (hS : bounded S)
    (hRne : R≠[]) (hSne : S≠[])
    (hEword : E=aligned R 1 0)
    (h44 : thirteenPhase44Tail (11::E)=(5::S)++[16])
    (hSr : exitCarry S.reverse 1=0) (hHead : R.headD 0=8) : False := by
  obtain ⟨r,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr : r=8 := by simpa only [hRshape,List.headD_cons] using hHead
  have hRfull : R=8::A := by simpa only [hr] using hRshape
  have hA : bounded A := fun a ha =>
    hR a (by rw [hRfull]; exact List.mem_cons_of_mem 8 ha)
  let q := exitCarry A.reverse 0
  have hq : q≤1 := exit_bound A.reverse 0 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  let B := aligned A 0 0
  have hEshape : E=(17+q)::B := by
    rw [hEword,hRfull,aligned_cons]
    change ((8+1)%10+(8+q)%10)::aligned A ((8+1)/10) 0=(17+q)::B
    rw [(eight_aligned_arithmetic q 0 hq (by decide)).1] <;> rfl
  have hB : bounded B := fun a ha =>
    hE a (by rw [hEshape]; exact List.mem_cons_of_mem (17+q) ha)
  have he : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hArith := eight_aligned_arithmetic q (exitCarry B.reverse 0) hq he
  have hEr : exitCarry ((17+q)::B).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hArith.2.1
  have hCut : thirteenElevenPhase44Tail E=S++[16] := by
    have hh := congrArg List.tail
      ((thirteen_phase44_eleven_complete_factor E hE).symm.trans h44)
    simpa only [List.cons_append,List.tail_cons] using hh
  obtain ⟨s,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hCutFull : thirteenElevenPhase44Tail ((17+q)::B)=(s::T)++[16] := by
    simpa only [hEshape,hSshape] using hCut
  have hs0 : (17+q+1)%10+2=s := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hCutFull
    simpa only [thirteenElevenPhase44Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,hEr,
      Nat.add_assoc,Nat.reduceAdd] using hh
  have hs : s=10+q := hs0.symm.trans hArith.2.2
  have hout : (s+exitCarry T.reverse 1)/10=0 := by
    simpa only [hSshape,List.reverse_cons,exit_append,exitCarry] using hSr
  exact ten_add_zero_quotient_impossible q (exitCarry T.reverse 1)
    (by simpa only [hs] using hout)

/-- The phase42 and phase44 ports apply to the identical output R.
The following reverse-one outlet of the actual Z is forced to one. -/
theorem phase42_four_eight_linked_following_one
    (Z H R W : List Nat) (z : Nat)
    (hZ : bounded Z) (hH : bounded H) (hR : bounded R)
    (hRne : R≠[]) (hZshape : Z=z::W) (hz : z=4 ∨ z=5)
    (hHword : H=aligned Z 0 1)
    (h42 : phase42FourEightRemainder H=R++[4])
    (hRr : exitCarry R.reverse 0=0) (hNo : R.headD 0≠8) :
    exitCarry W.reverse 1=1 := by
  have hW : bounded W := fun a ha =>
    hZ a (by rw [hZshape]; exact List.mem_cons_of_mem z ha)
  let w := exitCarry W.reverse 1
  have hw : w≤1 := exit_bound W.reverse 1 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have hArith := four_five_aligned_arithmetic z w hz hw
  let m := z%10+(z+w)%10
  let I := aligned W 0 1
  have hHshape : H=m::I := by
    rw [hHword,hZshape,aligned_cons]
    simpa only [Nat.add_zero,hArith.1,m,I,w]
  have hI : bounded I := fun a ha =>
    hH a (by rw [hHshape]; exact List.mem_cons_of_mem m ha)
  have he : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun a ha => hI a (List.mem_reverse.mp ha))
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr : r=(m+1)%10+6+(m+exitCarry I.reverse 0)/10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h42
    simpa only [hHshape,hRshape,phase42FourEightRemainder,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh.symm
  have hout : (r+exitCarry T.reverse 0)/10=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hRr
  have hNoR : r≠8 := by simpa only [hRshape,List.headD_cons] using hNo
  exact four_five_following_one z w m (exitCarry I.reverse 0) r
    (exitCarry T.reverse 0) hz hw he hArith.2 hr hout hNoR

/-- The small high-one actual source cannot produce a reverse-one-high
following word under the complete low0 phase40 cut. -/
theorem phase40_small_high_alignment_following_zero
    (A G W : List Nat) (hA : bounded A) (hG : bounded G) (hW : bounded W)
    (hAne : A≠[]) (hWne : W≠[]) (hAr : exitCarry A.reverse 1=1)
    (hAhead : A.headD 0≤11) (hGword : G=aligned A 1 1)
    (hCut : phase40FourRemainder G 0 (exitCarry G.reverse 1)=W++[10]) :
    exitCarry W.reverse 1=0 := by
  obtain ⟨a,C,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a≤11 := by simpa only [hAshape,List.headD_cons] using hAhead
  have hC : bounded C := fun c hc =>
    hA c (by rw [hAshape]; exact List.mem_cons_of_mem a hc)
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun c hc => hC c (List.mem_reverse.mp hc))
  have hquot : (a+q)/10=1 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,q] using hAr
  let g := (a+1)%10+(a+q)%10
  let B := aligned C ((a+1)/10) 1
  have hGshape : G=g::B := by
    simpa only [hAshape,aligned_cons,g,B,q] using hGword
  have hg : g≤4 := high_small_aligned_head a q ha hq hquot
  have hB : bounded B := fun b hb =>
    hG b (by rw [hGshape]; exact List.mem_cons_of_mem g hb)
  have hb : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun b hb => hB b (List.mem_reverse.mp hb))
  have hArith := small_head_zero_arithmetic g (exitCarry B.reverse 1) hg hb
  have hGzero : exitCarry G.reverse 1=0 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hArith.2
  have hCutZero : phase40FourRemainder G 0 0=W++[10] := by
    simpa only [hGzero] using hCut
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hhead : w=g := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hCutZero
    simpa only [hGshape,hWshape,phase40_four_remainder_cons,
      List.cons_append,List.headD_cons,Nat.add_zero,hArith.1] using hh.symm
  have hT : bounded T := fun t ht =>
    hW t (by rw [hWshape]; exact List.mem_cons_of_mem w ht)
  have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun t ht => hT t (List.mem_reverse.mp ht))
  have hzero := (small_head_zero_arithmetic g (exitCarry T.reverse 1) hg ht).2
  simpa only [hWshape,hhead,List.reverse_cons,exit_append,exitCarry] using hzero

/-- The same six actual phase38 outputs leave base1, including the
possible empty remaining scan source. -/
theorem phase38_prefix_ten_fifteen_sixteen_nine_upper
    (R A : List Nat) (hR : bounded R) (hAne : A≠[])
    (hmap : PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::15::16::9::A) :
    PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::15::16::9::A ∧
      A.headD 0≤11 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    ffba_middle_four_three_scan_start (exitCarry R.reverse 0)
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::10::15::16::9::A := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    ffba_middle_four_three_scan_step R (6::10::15::16::9::A)
      1 (7+exitCarry R.reverse 0) 8 11 hR (by decide)
      (by intro hn; cases hn) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    ffba_middle_four_three_scan_step A0 (10::15::16::9::A)
      i1 p1 3 6 hA0 hi1
      (by intro hn; cases hn) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    ffba_middle_four_three_scan_step A1 (15::16::9::A)
      i2 p2 3 10 hA1 hi2
      (by intro hn; cases hn) hs2 (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=7+exitCarry A2.reverse 0 := hstate3
  obtain ⟨a3,A3,hR3,hA3,hi4,hcut4,hstate4⟩ :=
    ffba_middle_four_three_scan_step A2 (16::9::A)
      i3 p3 7 15 hA2 hi3
      (by intro hn; cases hn) hs3 (by decide) (by decide) hcut3.symm
  let i4 := (a3+i3)/10
  let p4 := (a3+exitCarry A3.reverse 0)%10
  have hs4 : p4+i4=8+exitCarry A3.reverse 0 := hstate4
  obtain ⟨a4,A4,hR4,hA4,hi5,hcut5,hstate5⟩ :=
    ffba_middle_four_three_scan_step A3 (9::A)
      i4 p4 8 16 hA3 hi4
      (by intro hn; cases hn) hs4 (by decide) (by decide) hcut4.symm
  let i5 := (a4+i4)/10
  let p5 := (a4+exitCarry A4.reverse 0)%10
  have hs5 : p5+i5=8+exitCarry A4.reverse 0 := hstate5
  obtain ⟨a5,A5,hR5,hA5,hi6,hcut6,hstate6⟩ :=
    ffba_middle_four_three_scan_step A4 A
      i5 p5 8 9 hA4 hi5
      hAne hs5 (by decide) (by decide) hcut5.symm
  let i6 := (a5+i5)/10
  let p6 := (a5+exitCarry A5.reverse 0)%10
  have hs6 : p6+i6=1+exitCarry A5.reverse 0 := hstate6
  have hu := ffba_middle_four_three_scan_upper A5 i6 p6 1 hA5 hs6
  exact ⟨hmap,by simpa only [←hcut6] using hu⟩

def FourEightLinkedFacts (P X R : List Nat) : Prop :=
  R.headD 0≠8 ∧ exitCarry X.tail.tail.tail.reverse 1=1 ∧
    (P.headD 0=15 → P.tail.tail.headD 0=14)

/-- The complete old following trace is retained. The additional facts
refer to its identical P, X and R, including every terminal boundary. -/
theorem phase38_phase40_phase42_phase44_four_eight_linked_sources
    (P D X N R38 R E S : List Nat)
    (h38 : bounded R38) (hR : bounded R) (hE : bounded E) (hS : bounded S)
    (hRne : R≠[]) (hSne : S≠[]) (hRr : exitCarry R.reverse 0=0)
    (hEword : E=aligned R 1 0)
    (h44 : thirteenPhase44Tail (11::E)=(5::S)++[16])
    (hSr : exitCarry S.reverse 1=0)
    (hTrace : FourEightFollowingTrace P D X N R38 R) :
    FourEightFollowingTrace P D X N R38 R ∧ FourEightLinkedFacts P X R := by
  have hKeep := hTrace
  obtain ⟨d,U,F,Z,H,hDshape,hXshape,hNshape,hU,hF,hZ,hH,hUne,hFne,hZne,
    hUr,hZr,hHword,hZlower,hZupper,hRows,hCut40,hCut42,hMap38,
    f,z,A,G,W,hFshape,hZshape,hA,hG,hW,hAne,hGne,hWne,hSourceRows,
    hFollowingRows,hCutG⟩ := hTrace
  have hNo : R.headD 0≠8 := by
    intro hHead
    exact phase44_eleven_low_one_eight_impossible R E S hR hE hS
      hRne hSne hEword h44 hSr hHead
  have hz : z=4 ∨ z=5 := four_or_five z
    (by simpa only [hZshape,List.headD_cons] using hZlower)
    (by simpa only [hZshape,List.headD_cons] using hZupper)
  have hWone := phase42_four_eight_linked_following_one Z H R W z
    hZ hH hR hRne hZshape hz hHword hCut42 hRr hNo
  refine ⟨hKeep,hNo,?_,?_⟩
  · simpa only [hXshape,hZshape,List.tail_cons] using hWone
  · intro hPhead
    have hdP : d=12 ∧ P=15::16::U := by
      rcases hRows with h3 | h12
      · have hbad : (11:Nat)=15 := by
          simpa only [h3.2.1,List.headD_cons] using hPhead
        exact False.elim ((by decide : (11:Nat)≠15) hbad)
      · exact ⟨h12.1,h12.2.1⟩
    rcases hFollowingRows with h30 | h39 | h120 | h129
    · exact False.elim ((by decide : (12:Nat)≠3) (hdP.1.symm.trans h30.1))
    · exact False.elim ((by decide : (12:Nat)≠3) (hdP.1.symm.trans h39.1))
    · have hPfull : P=15::16::9::A := by
        simpa only [h120.2.2.1] using hdP.2
      have hMap : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::15::16::9::A := by
        simpa only [hPfull] using hMap38
      have hUpper := (phase38_prefix_ten_fifteen_sixteen_nine_upper
        R38 A h38 hAne hMap).2
      have hc : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hCut0 : phase40FourRemainder G 0 (exitCarry G.reverse 1)=W++[10] := by
        simpa only [h120.2.1,Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,
          bit_mod_ten (exitCarry G.reverse 1) hc] using hCutG
      have hWzero := phase40_small_high_alignment_following_zero A G W
        hA hG hW hAne hWne h120.2.2.2.1 hUpper h120.2.2.2.2 hCut0
      exact False.elim ((by decide : (1:Nat)≠0) (hWone.symm.trans hWzero))
    · simp only [hdP.2,h129.2.2.1,List.tail_cons,List.headD_cons]

abbrev MiddleThirteenTenFourEightLinkedFacts (Q : Nat → List Nat) : Prop :=
  (Q 41).tail.tail.tail.headD 0=4 →
    (Q 43).tail.tail.tail.tail.tail.headD 0≠8 ∧
    exitCarry (Q 41).tail.tail.tail.tail.tail.tail.reverse 1=1 ∧
    ((Q 39).tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=14)

theorem middle_thirteen_ten_four_eight_linked_sources
    (Q : Nat → List Nat)
    (hKeep : (((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) :
    ((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q := by
  refine ⟨hKeep,?_⟩
  intro hFour
  have hBase : MiddleThirteenTenJoinedTrace Q := hKeep.1.1.1.1
  obtain ⟨P,D,X,N,R38,R,hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,
    hR38,hP,hD,hX,hN,hR,hRne,hRzero,hPr,hDword,h40,hNword,h42,hTrace⟩ :=
      hKeep.2 hFour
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
  have hNew := phase38_phase40_phase42_phase44_four_eight_linked_sources
    P D X N R38 R E S hR38 hR hE hS hRne hSne hRzero
      hEactual h44actual hSr hTrace
  simpa only [FourEightLinkedFacts,hQ39,hQ41,hQ43,List.tail_cons,List.headD_cons]
    using hNew.2

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_linked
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
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_following Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_linked_sources Q
    (old.2 h11 hr hMid h13 hTen)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_linked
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
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_following Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_linked_sources Q
    (old.2 h11 hr hMid h13 hTen)

#print axioms phase44_eleven_low_one_eight_impossible
#print axioms phase42_four_eight_linked_following_one
#print axioms phase40_small_high_alignment_following_zero
#print axioms phase38_prefix_ten_fifteen_sixteen_nine_upper
#print axioms phase38_phase40_phase42_phase44_four_eight_linked_sources
#print axioms middle_thirteen_ten_four_eight_linked_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_linked
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_linked

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightLinked
end UniformCapLeftTailDynamics
