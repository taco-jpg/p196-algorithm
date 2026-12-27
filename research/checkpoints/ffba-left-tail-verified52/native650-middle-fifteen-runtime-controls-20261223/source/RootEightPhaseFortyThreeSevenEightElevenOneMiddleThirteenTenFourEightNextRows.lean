import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightLinked

/-! Refine the same three surviving X4 predecessor rows. The complete
phase40 output port rules out a high reflected carry for the actual low0
alignment. The complete phase38 prefix and phase40 cut leave two correlated
following heads in the actual d12 row. Both whole physical parents remain.
This source is uncompiled and proves necessary conditions only. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightNextRows

private theorem bit_nonzero_one (r : Nat) (hr : r≤1) (hn : r≠0) : r=1 := by
  omega

private theorem low_one_zero_pad_high_scalar (g e c : Nat)
    (hg : g≤18) (he : e≤1) (hc : c≤1)
    (hG : (g+e)/10=1) (hW : ((g+1)%10+c)/10=1) :
    g=18 ∧ c=1 := by
  have hmod : (g+1)%10=9 := by omega
  exact ⟨by omega,by omega⟩

private theorem low_zero_high_head_upper (a q : Nat)
    (ha : a≤18) (hq : q≤1) (hquot : (a+q)/10=1) :
    a%10+(a+q)%10≤17 := by
  by_cases hsmall : a≤9
  · omega
  · omega

private theorem low_zero_zero_head_range (a q e : Nat)
    (ha : a≤18) (hq : q≤1) (he : e≤1)
    (hquot : (a+q)/10=1)
    (hzero : (a%10+(a+q)%10+e)/10=0) :
    9≤a ∧ a≤14 := by
  have hlo : 9≤a := by omega
  by_cases hsmall : a≤9
  · exact ⟨hlo,by omega⟩
  · exact ⟨hlo,by omega⟩

private theorem eighteen_not_small (h : (18:Nat)≤17) : False := by
  omega

private theorem six_state_pad_lower (i p r : Nat)
    (hi : i≤1) (hs : p+i=6+r) : 5≤p := by
  omega

private theorem high_one_following_scalar (a q e r g w c : Nat)
    (hlo : 5≤a) (ha : a≤18) (hq : q≤1) (he : e≤1) (hc : c≤1)
    (hquot : (a+q)/10=0)
    (hG : g=(a+1)%10+(a+q)%10)
    (hR : r=(g+e)/10)
    (hW : w=(g+1)%10+(9+r)%10)
    (hOut : (w+c)/10=1) :
    (a=9 ∧ q=0 ∧ e=0 ∧ r=0 ∧ g=9 ∧ w=9 ∧ c=1) ∨
    (a=8 ∧ q=1 ∧ r=1 ∧ g=18 ∧ w=9 ∧ c=1) := by
  have has : a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  have hes : e=0 ∨ e=1 := by omega
  have hcs : c=0 ∨ c=1 := by omega
  rcases hG with rfl
  rcases hR with rfl
  rcases hW with rfl
  rcases has with rfl | rfl | rfl | rfl | rfl
  all_goals rcases hqs with rfl | rfl
  all_goals rcases hes with rfl | rfl
  all_goals rcases hcs with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hquot hOut ⊢
  all_goals first | decide | omega

/-- The true low1, zero-pad complete cut forces the actual source head18.
The reverse-one port of the same W supplies its following carry. -/
theorem phase40_low_one_zero_pad_high_source
    (G W : List Nat) (hG : bounded G) (hW : bounded W)
    (hGne : G≠[]) (hWne : W≠[])
    (hGr : exitCarry G.reverse 1=1) (hWr : exitCarry W.reverse 1=1)
    (hCut : phase40FourRemainder G 1 0=W++[10]) :
    G.headD 0=18 ∧ W.headD 0=9 ∧ exitCarry W.tail.reverse 1=1 := by
  obtain ⟨g,B,hGshape⟩ := List.exists_cons_of_ne_nil hGne
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hg : g≤18 := hG g (by rw [hGshape]; exact List.mem_cons_self)
  have hB : bounded B := fun b hb =>
    hG b (by rw [hGshape]; exact List.mem_cons_of_mem g hb)
  have hT : bounded T := fun t ht =>
    hW t (by rw [hWshape]; exact List.mem_cons_of_mem w ht)
  have he : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun b hb => hB b (List.mem_reverse.mp hb))
  have hc : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun t ht => hT t (List.mem_reverse.mp ht))
  have hGquot : (g+exitCarry B.reverse 1)/10=1 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hGr
  have hWhead : w=(g+1)%10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hCut
    simpa only [hGshape,hWshape,phase40_four_remainder_cons,
      List.cons_append,List.headD_cons,Nat.add_zero] using hh.symm
  have hWquot : ((g+1)%10+exitCarry T.reverse 1)/10=1 := by
    simpa only [hWshape,hWhead,List.reverse_cons,exit_append,exitCarry] using hWr
  have hRows := low_one_zero_pad_high_scalar g
    (exitCarry B.reverse 1) (exitCarry T.reverse 1) hg he hc hGquot hWquot
  refine ⟨?_,?_,?_⟩
  · simpa only [hGshape,List.headD_cons] using hRows.1
  · simpa only [hWshape,List.headD_cons,hWhead,hRows.1,
      Nat.reduceAdd,Nat.reduceMod]
  · simpa only [hWshape,List.tail_cons] using hRows.2

/-- The high actual source A aligned at low0 cannot realize the head18
forced by a reflected-one low1 phase40 cut. Its actual reflected port is0. -/
theorem phase40_low_zero_alignment_following_zero
    (A G W : List Nat) (hA : bounded A) (hG : bounded G) (hW : bounded W)
    (hAne : A≠[]) (hGne : G≠[]) (hWne : W≠[])
    (hAr : exitCarry A.reverse 1=1) (hGword : G=aligned A 0 1)
    (hWr : exitCarry W.reverse 1=1)
    (hCut : phase40FourRemainder G 1 ((9+exitCarry G.reverse 1)%10)=W++[10]) :
    exitCarry G.reverse 1=0 ∧ 9≤A.headD 0 ∧ A.headD 0≤14 := by
  obtain ⟨a,C,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hC : bounded C := fun x hx =>
    hA x (by rw [hAshape]; exact List.mem_cons_of_mem a hx)
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hAquot : (a+q)/10=1 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,q] using hAr
  let g := a%10+(a+q)%10
  let B := aligned C (a/10) 1
  have hGshape : G=g::B := by
    simpa only [hAshape,aligned_cons,Nat.add_zero,g,B,q] using hGword
  have hB : bounded B := fun b hb =>
    hG b (by rw [hGshape]; exact List.mem_cons_of_mem g hb)
  have he : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun b hb => hB b (List.mem_reverse.mp hb))
  have hr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun b hb => hG b (List.mem_reverse.mp hb))
  have hzero : exitCarry G.reverse 1=0 := by
    by_cases hz : exitCarry G.reverse 1=0
    · exact hz
    · have hone := bit_nonzero_one (exitCarry G.reverse 1) hr hz
      have hCut0 : phase40FourRemainder G 1 0=W++[10] := by
        simpa only [hone,Nat.reduceAdd,Nat.reduceMod] using hCut
      have hEighteen := (phase40_low_one_zero_pad_high_source G W hG hW
        hGne hWne hone hWr hCut0).1
      have hg18 : g=18 := by
        simpa only [hGshape,List.headD_cons] using hEighteen
      have hg17 : g≤17 := low_zero_high_head_upper a q ha hq hAquot
      exact False.elim (eighteen_not_small (hg18 ▸ hg17))
  have hGquot : (g+exitCarry B.reverse 1)/10=0 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hzero
  have hRange := low_zero_zero_head_range a q (exitCarry B.reverse 1)
    ha hq he hAquot hGquot
  exact ⟨hzero,by simpa only [hAshape,List.headD_cons] using hRange.1,
    by simpa only [hAshape,List.headD_cons] using hRange.2⟩

/-- Six existing scan steps retain the complete input word; the final
source may be empty. Its base6 state supplies the actual head lower5. -/
theorem phase38_prefix_ten_fifteen_sixteen_fourteen_lower
    (R A : List Nat) (hR : bounded R) (hAne : A≠[])
    (hmap : PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::15::16::14::A) :
    PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::15::16::14::A ∧
      5≤A.headD 0 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    ffba_middle_four_three_scan_start (exitCarry R.reverse 0)
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::10::15::16::14::A := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    ffba_middle_four_three_scan_step R (6::10::15::16::14::A)
      1 (7+exitCarry R.reverse 0) 8 11 hR (by decide)
      (by intro hn; cases hn) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    ffba_middle_four_three_scan_step A0 (10::15::16::14::A)
      i1 p1 3 6 hA0 hi1
      (by intro hn; cases hn) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    ffba_middle_four_three_scan_step A1 (15::16::14::A)
      i2 p2 3 10 hA1 hi2
      (by intro hn; cases hn) hs2 (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=7+exitCarry A2.reverse 0 := hstate3
  obtain ⟨a3,A3,hR3,hA3,hi4,hcut4,hstate4⟩ :=
    ffba_middle_four_three_scan_step A2 (16::14::A)
      i3 p3 7 15 hA2 hi3
      (by intro hn; cases hn) hs3 (by decide) (by decide) hcut3.symm
  let i4 := (a3+i3)/10
  let p4 := (a3+exitCarry A3.reverse 0)%10
  have hs4 : p4+i4=8+exitCarry A3.reverse 0 := hstate4
  obtain ⟨a4,A4,hR4,hA4,hi5,hcut5,hstate5⟩ :=
    ffba_middle_four_three_scan_step A3 (14::A)
      i4 p4 8 16 hA3 hi4
      (by intro hn; cases hn) hs4 (by decide) (by decide) hcut4.symm
  let i5 := (a4+i4)/10
  let p5 := (a4+exitCarry A4.reverse 0)%10
  have hs5 : p5+i5=8+exitCarry A4.reverse 0 := hstate5
  obtain ⟨a5,A5,hR5,hA5,hi6,hcut6,hstate6⟩ :=
    ffba_middle_four_three_scan_step A4 A
      i5 p5 8 14 hA4 hi5
      hAne hs5 (by decide) (by decide) hcut5.symm
  let i6 := (a5+i5)/10
  let p6 := (a5+exitCarry A5.reverse 0)%10
  have hs6 : p6+i6=6+exitCarry A5.reverse 0 := hstate6
  have hpad : 5≤p6 := six_state_pad_lower i6 p6
    (exitCarry A5.reverse 0) hi6 hs6
  have hlower := Nat.le_trans hpad (ffba_middle_four_eight_scan_lower A5 i6 p6)
  exact ⟨hmap,by simpa only [←hcut6] using hlower⟩

/-- The full actual phase38 prefix supplies the lower bound on A.
Together with the same phase40 high output, the high1 alignment has two rows. -/
theorem phase40_high_one_alignment_following_rows
    (A G W : List Nat) (hA : bounded A) (hG : bounded G) (hW : bounded W)
    (hAne : A≠[]) (hGne : G≠[]) (hWne : W≠[])
    (hAr : exitCarry A.reverse 1=0) (hGword : G=aligned A 1 1)
    (hAhead : 5≤A.headD 0) (hWr : exitCarry W.reverse 1=1)
    (hCut : phase40FourRemainder G 1 ((9+exitCarry G.reverse 1)%10)=W++[10]) :
    (A.headD 0=9 ∧ exitCarry A.tail.reverse 1=0 ∧
      G.headD 0=9 ∧ exitCarry G.reverse 1=0 ∧ exitCarry G.tail.reverse 1=0 ∧
      W.headD 0=9 ∧ exitCarry W.tail.reverse 1=1) ∨
    (A.headD 0=8 ∧ exitCarry A.tail.reverse 1=1 ∧
      G.headD 0=18 ∧ exitCarry G.reverse 1=1 ∧
      W.headD 0=9 ∧ exitCarry W.tail.reverse 1=1) := by
  obtain ⟨a,C,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨g,B,hGshape⟩ := List.exists_cons_of_ne_nil hGne
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hlo : 5≤a := by simpa only [hAshape,List.headD_cons] using hAhead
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
  have hWhead : w=(g+1)%10+(9+r)%10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [hGshape,hWshape,phase40_four_remainder_cons,
      List.cons_append,List.headD_cons,r] using hh.symm
  have hOut : (w+c)/10=1 := by
    simpa only [hWshape,List.reverse_cons,exit_append,exitCarry,c] using hWr
  have hRows := high_one_following_scalar a q e r g w c
    hlo ha hq he hc hquot hGhead hR hWhead hOut
  rcases hRows with h9 | h8
  · exact Or.inl ⟨by simpa only [hAshape,List.headD_cons] using h9.1,
      by simpa only [hAshape,List.tail_cons,q] using h9.2.1,
      by simpa only [hGshape,List.headD_cons] using h9.2.2.2.2.1,
      h9.2.2.2.1,
      by simpa only [hGshape,List.tail_cons,e] using h9.2.2.1,
      by simpa only [hWshape,List.headD_cons] using h9.2.2.2.2.2.1,
      by simpa only [hWshape,List.tail_cons,c] using h9.2.2.2.2.2.2⟩
  · exact Or.inr ⟨by simpa only [hAshape,List.headD_cons] using h8.1,
      by simpa only [hAshape,List.tail_cons,q] using h8.2.1,
      by simpa only [hGshape,List.headD_cons] using h8.2.2.2.1,
      h8.2.2.1,
      by simpa only [hWshape,List.headD_cons] using h8.2.2.2.2.1,
      by simpa only [hWshape,List.tail_cons,c] using h8.2.2.2.2.2⟩

def FourEightNextRows (U G A W : List Nat) (d f z : Nat) : Prop :=
  (d=3 ∧ f=0 ∧ U=10::A ∧ exitCarry A.reverse 1=0 ∧
    G=aligned A 1 1 ∧ z=5) ∨
  (d=3 ∧ f=9 ∧ U=9::A ∧ exitCarry A.reverse 1=1 ∧
    G=aligned A 0 1 ∧ exitCarry G.reverse 1=0 ∧ z=4 ∧
    9≤A.headD 0 ∧ A.headD 0≤14) ∨
  (d=12 ∧ f=9 ∧ U=14::A ∧ exitCarry A.reverse 1=0 ∧
    G=aligned A 1 1 ∧
    ((A.headD 0=9 ∧ exitCarry A.tail.reverse 1=0 ∧
      G.headD 0=9 ∧ exitCarry G.reverse 1=0 ∧ exitCarry G.tail.reverse 1=0 ∧
      z=4 ∧ W.headD 0=9 ∧ exitCarry W.tail.reverse 1=1) ∨
     (A.headD 0=8 ∧ exitCarry A.tail.reverse 1=1 ∧
      G.headD 0=18 ∧ exitCarry G.reverse 1=1 ∧
      z=5 ∧ W.headD 0=9 ∧ exitCarry W.tail.reverse 1=1)))

def FourEightNextTrace (P D X N R38 R : List Nat) : Prop :=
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
      ∧ exitCarry W.reverse 1=1 ∧ FourEightNextRows U G A W d f z

/-- All preceding witness fields and complete cuts are retained; the
new rows and the actual W outlet refine those identical witnesses. -/
theorem phase38_phase40_four_eight_next_sources
    (P D X N R38 R : List Nat) (h38 : bounded R38)
    (hTrace : FourEightFollowingTrace P D X N R38 R)
    (hLink : FourEightLinkedFacts P X R) :
    (FourEightFollowingTrace P D X N R38 R ∧ FourEightLinkedFacts P X R) ∧
      FourEightNextTrace P D X N R38 R := by
  have hKeep := hTrace
  obtain ⟨d,U,F,Z,H,hDshape,hXshape,hNshape,hU,hF,hZ,hH,hUne,hFne,hZne,
    hUr,hZr,hHword,hZlower,hZupper,hRows,hCut40,hCut42,hMap38,
    f,z,A,G,W,hFshape,hZshape,hA,hG,hW,hAne,hGne,hWne,hSourceRows,
    hFollowingRows,hCutG⟩ := hTrace
  have hWone : exitCarry W.reverse 1=1 := by
    simpa only [hXshape,hZshape,List.tail_cons] using hLink.2.1
  have hNext : FourEightNextRows U G A W d f z := by
    rcases hFollowingRows with h30 | h39 | h120 | h129
    · have hz5 : z=5 := by
        rcases hSourceRows with hz0 | hz9
        · exact hz0.2
        · exact False.elim ((by decide : (0:Nat)≠9) (h30.2.1.symm.trans hz9.1))
      exact Or.inl ⟨h30.1,h30.2.1,h30.2.2.1,h30.2.2.2.1,h30.2.2.2.2,hz5⟩
    · have hCut1 : phase40FourRemainder G 1
          ((9+exitCarry G.reverse 1)%10)=W++[10] := by
        simpa only [h39.2.1,Nat.reduceAdd,Nat.reduceDiv] using hCutG
      have hLow := phase40_low_zero_alignment_following_zero A G W
        hA hG hW hAne hGne hWne h39.2.2.2.1 h39.2.2.2.2 hWone hCut1
      have hz4 : z=4 := by
        rcases hSourceRows with hz0 | hz9
        · exact False.elim ((by decide : (9:Nat)≠0) (h39.2.1.symm.trans hz0.1))
        · simpa only [hLow.1,Nat.add_zero] using hz9.2
      exact Or.inr (Or.inl ⟨h39.1,h39.2.1,h39.2.2.1,h39.2.2.2.1,
        h39.2.2.2.2,hLow.1,hz4,hLow.2.1,hLow.2.2⟩)
    · have hP15 : P=15::16::U := by
        rcases hRows with h3 | h12
        · exact False.elim ((by decide : (12:Nat)≠3) (h120.1.symm.trans h3.1))
        · exact h12.2.1
      have hPhead : P.headD 0=15 := by simp only [hP15,List.headD_cons]
      have hBad : (9:Nat)=14 := by
        simpa only [hP15,h120.2.2.1,List.tail_cons,List.headD_cons]
          using hLink.2.2 hPhead
      exact False.elim ((by decide : (9:Nat)≠14) hBad)
    · have hP15 : P=15::16::U := by
        rcases hRows with h3 | h12
        · exact False.elim ((by decide : (12:Nat)≠3) (h129.1.symm.trans h3.1))
        · exact h12.2.1
      have hMap : PhaseEightSixteenPrefix.phase8Prefix R38 8=
          11::6::10::15::16::14::A := by
        simpa only [hP15,h129.2.2.1] using hMap38
      have hLower := (phase38_prefix_ten_fifteen_sixteen_fourteen_lower
        R38 A h38 hAne hMap).2
      have hCut1 : phase40FourRemainder G 1
          ((9+exitCarry G.reverse 1)%10)=W++[10] := by
        simpa only [h129.2.1,Nat.reduceAdd,Nat.reduceDiv] using hCutG
      have hHigh := phase40_high_one_alignment_following_rows A G W
        hA hG hW hAne hGne hWne h129.2.2.2.1 h129.2.2.2.2
        hLower hWone hCut1
      have hz : z=4+exitCarry G.reverse 1 := by
        rcases hSourceRows with hz0 | hz9
        · exact False.elim ((by decide : (9:Nat)≠0) (h129.2.1.symm.trans hz0.1))
        · exact hz9.2
      refine Or.inr (Or.inr ⟨h129.1,h129.2.1,h129.2.2.1,
        h129.2.2.2.1,h129.2.2.2.2,?_⟩)
      rcases hHigh with h9 | h8
      · exact Or.inl ⟨h9.1,h9.2.1,h9.2.2.1,h9.2.2.2.1,h9.2.2.2.2.1,
          by simpa only [h9.2.2.2.1,Nat.add_zero] using hz,
          h9.2.2.2.2.2.1,h9.2.2.2.2.2.2⟩
      · exact Or.inr ⟨h8.1,h8.2.1,h8.2.2.1,h8.2.2.2.1,
          by simpa only [h8.2.2.2.1,Nat.reduceAdd] using hz,
          h8.2.2.2.2.1,h8.2.2.2.2.2⟩
  exact ⟨⟨hKeep,hLink⟩,⟨d,U,F,Z,H,hDshape,hXshape,hNshape,hU,hF,hZ,hH,hUne,hFne,hZne,
    hUr,hZr,hHword,hZlower,hZupper,hRows,hCut40,hCut42,hMap38,
    f,z,A,G,W,hFshape,hZshape,hA,hG,hW,hAne,hGne,hWne,hSourceRows,
    hFollowingRows,hCutG,hWone,hNext⟩⟩

abbrev MiddleThirteenTenFourEightNextFacts (Q : Nat → List Nat) : Prop :=
  (Q 41).tail.tail.tail.headD 0=4 →
    ∃ (P D X N R38 R : List Nat),
      Q 38=R38++[8] ∧ Q 39=11::6::10::P ∧ Q 40=2::14::1::D ∧
      Q 41=10::7::6::X ∧ Q 42=1::15::N ∧ Q 43=6::7::9::11::15::R ∧
      bounded R38 ∧ bounded P ∧ bounded D ∧ bounded X ∧ bounded N ∧ bounded R ∧
      R≠[] ∧ exitCarry R.reverse 0=0 ∧ exitCarry P.reverse 1=1 ∧ D=aligned P 1 1 ∧
      phase40FourteenTail 1 D=X++[10] ∧ N=aligned (6::X) 0 1 ∧
      phase42AfterFifteen N=(9::11::15::R)++[4] ∧
      FourEightNextTrace P D X N R38 R

/-- The complete linked producer is retained, and the new rows use
its same actual P,D,X,N,R38,R witnesses. -/
theorem middle_thirteen_ten_four_eight_next_sources
    (Q : Nat → List Nat)
    (hKeep : ((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) :
    (((((MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q := by
  refine ⟨hKeep,?_⟩
  intro hFour
  obtain ⟨P,D,X,N,R38,R,hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,
    hR38,hP,hD,hX,hN,hR,hRne,hRzero,hPr,hDword,h40,hNword,h42,hTrace⟩ :=
      hKeep.1.2 hFour
  have hLink : FourEightLinkedFacts P X R := by
    simpa only [FourEightLinkedFacts,hQ39,hQ41,hQ43,List.tail_cons,List.headD_cons]
      using hKeep.2 hFour
  have hNext := (phase38_phase40_four_eight_next_sources
    P D X N R38 R hR38 hTrace hLink).2
  exact ⟨P,D,X,N,R38,R,hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,
    hR38,hP,hD,hX,hN,hR,hRne,hRzero,hPr,hDword,h40,hNword,h42,hNext⟩

/-- Preserve the entire preceding physical producer and every guard. -/
theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_next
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
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_linked Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_next_sources Q
    (old.2 h11 hr hMid h13 hTen)

/-- Preserve the entire preceding physical producer and every guard. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_next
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
      MiddleThirteenTenFourThreeFacts Q) ∧ MiddleThirteenTenFourEightFacts Q) ∧ MiddleThirteenTenFourEightFollowingFacts Q) ∧ MiddleThirteenTenFourEightLinkedFacts Q) ∧ MiddleThirteenTenFourEightNextFacts Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_linked Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hTen
  exact middle_thirteen_ten_four_eight_next_sources Q
    (old.2 h11 hr hMid h13 hTen)

#print axioms phase40_low_one_zero_pad_high_source
#print axioms phase40_low_zero_alignment_following_zero
#print axioms phase38_prefix_ten_fifteen_sixteen_fourteen_lower
#print axioms phase40_high_one_alignment_following_rows
#print axioms phase38_phase40_four_eight_next_sources
#print axioms middle_thirteen_ten_four_eight_next_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_eight_next
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_eight_next

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEightNextRows
end UniformCapLeftTailDynamics
