import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour

/-! The actual t9 next coefficient9 is incompatible with the retained
phase54--60 words. The same phase50/52 cuts first force a phase53 prefix
13,10,7 or13,10,8. The complete phase56 and phase58 cuts then force the
same phase60 second coefficient10, contrary to its actual reverse0 port.
This removes the u0 row of the phase44-leading producer. Source only. -/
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

namespace PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing

private theorem small_reverse_scalar (a r : Nat) (ha : a≤8) (hr : r≤1) :
    (a+r)/10=0 := by omega

private theorem large_reverse_scalar (a r : Nat)
    (hlo : 10≤a) (hhi : a≤18) (hr : r≤1) : (a+r)/10=1 := by omega

private theorem five_eight_aligned_scalar (a r : Nat)
    (hlo : 5≤a) (hhi : a≤8) (hr : r≤1) :
    11≤(a+1)%10+(a+r)%10 ∧ (a+1)%10+(a+r)%10≤18 := by
  constructor <;> omega

private theorem seventeen_aligned_scalar (r : Nat) (hr : r≤1) :
    17≤9+(8+r)%10 ∧ 9+(8+r)%10≤18 := by
  constructor <;> omega

private theorem seventeen_mod_scalar (a : Nat) (hlo : 17≤a) (hhi : a≤18) :
    a%10=7 ∨ a%10=8 := by omega

private theorem seven_eight_aligned_scalar (a r : Nat)
    (ha : a=7 ∨ a=8) (hr : r≤1) :
    15≤(a+1)%10+(a+r)%10 ∧ (a+1)%10+(a+r)%10≤18 := by
  rcases ha with rfl | rfl <;> constructor <;> omega

private theorem high_phase58_head_scalar (a : Nat) (hlo : 15≤a) (hhi : a≤18) :
    12≤a%10+7 ∧ a%10+7≤15 ∧ a%10+7≠10 := by
  exact ⟨by omega,by omega,by omega⟩

private theorem seven_eight_ne_sixteen (a : Nat) (ha : a=7 ∨ a=8) : a≠16 := by
  rcases ha with rfl | rfl <;> decide

private theorem ten_reverse_nonzero (r : Nat) : (10+r)/10≠0 := by omega

private theorem nine_reverse_one_scalar (r : Nat) (hr : r≤1)
    (h : (9+r)/10=1) : r=1 := by omega

private theorem small_mod_scalar (a : Nat) (ha : a≤1) : a%10=a := by omega

private theorem seven_plus_bit_scalar (a : Nat) (ha : a≤1) :
    a+7=7 ∨ a+7=8 := by omega

/-- This is a new specialization of the retained phase54 residual.
The actual low0 inlet and the complete final2 padding remain literal. -/
private theorem phase54_seven_one_factor (N : List Nat)
    (hNr : exitCarry N.reverse 0=1) :
    phase54ElevenFollowingResidual 7 (1::N)=
      8::List.zipWith (·+·) (digits N 0++[2+exitCarry N 0])
        (2::(digits N.reverse 0).reverse) := by
  have hCr : exitCarry (1::N).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hNr,
      Nat.reduceAdd,Nat.reduceDiv]
  unfold phase54ElevenFollowingResidual
  rw [hCr,ffba_seven_six_zero_reverse_digits_cons 1 N 0]
  simp only [digits,exitCarry,hNr,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- A full phase53 prefix13,10 with following head5--8 forces the same
phase57 prefix8,13 and next head7/8. The terminal16 excludes an empty
target suffix before its head is used. -/
theorem thirteen_ten_small_phase56
    (T V B Z G : List Nat) (hSources : ThirteenFollowingSources T V B Z)
    (hTword : T=13::10::G) (hGlo : 5≤G.headD 0) (hGhi : G.headD 0≤8) :
    ∃ H : List Nat, Z=8::13::H ∧ bounded H ∧ H≠[] ∧
      (H.headD 0=7 ∨ H.headD 0=8) := by
  obtain ⟨hVdef,h54,h56,A,C,D,X,H,z,p,e,k,q,hTA,hVC,hBD,hCdef,hDdef,hXdef,
    hA,hC,hD,hX,hH,hAne,hzdef,hpdef,hedef,hz,hp,he,hIword,hZword,hcut,hRows⟩ :=
    hSources
  have hAword : A=10::G := (List.cons.inj (hTA.symm.trans hTword)).2
  have hG : bounded G := by
    intro x hx
    exact hA x (by rw [hAword]; exact List.mem_cons_of_mem 10 hx)
  have hGne : G≠[] := by
    intro hn
    have hbad : (5:Nat)≤0 := by simpa only [hn,List.headD_nil] using hGlo
    exact (by decide : ¬((5:Nat)≤0)) hbad
  have hGtail := ffba_seven_even_tail_bound G 1 hG (by decide)
  have hGr : exitCarry G.reverse 1=0 :=
    (ffba_seven_even_reverse_head G 1 hGne).trans
      (small_reverse_scalar _ _ hGhi hGtail)
  have hz1 : z=1 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry,hGr,
      Nat.reduceAdd,Nat.reduceDiv] using hzdef
  have hSelected : p=0 ∧ k=9 ∧ q=12+e := by
    rcases hRows with h0 | h1
    · exact False.elim ((by decide : (0:Nat)≠1) (h0.1.symm.trans hz1))
    · exact ⟨h1.2.1,h1.2.2.1,h1.2.2.2.1⟩
  let N := aligned G 1 1
  have hCword : C=1::N := by
    simpa only [hAword,aligned_cons,hGr,N,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hCdef
  have hN : bounded N := by
    intro x hx
    exact hC x (by rw [hCword]; exact List.mem_cons_of_mem 1 hx)
  have hNhead := ffba_seven_even_aligned_head G N 1 1 hGne rfl
  have hNrange : 11≤N.headD 0 ∧ N.headD 0≤18 := by
    simpa only [hNhead] using five_eight_aligned_scalar
      (G.headD 0) (exitCarry G.tail.reverse 1) hGlo hGhi hGtail
  have hNne : N≠[] := by
    intro hn
    have hbad : (11:Nat)≤0 := by simpa only [hn,List.headD_nil] using hNrange.1
    exact (by decide : ¬((11:Nat)≤0)) hbad
  have hNr : exitCarry N.reverse 0=1 :=
    (ffba_seven_even_reverse_head N 0 hNne).trans
      (large_reverse_scalar _ _ (Nat.le_trans (by decide) hNrange.1) hNrange.2
        (ffba_seven_even_tail_bound N 0 hN (by decide)))
  let D0 := List.zipWith (·+·) (digits N 0++[2+exitCarry N 0])
    (2::(digits N.reverse 0).reverse)
  have hDword : D=8::D0 := by
    have hd : D=phase54ElevenFollowingResidual 7 (1::N) := by
      simpa only [hz1,hCword,Nat.reduceAdd] using hDdef
    exact hd.trans (phase54_seven_one_factor N hNr)
  have hD0 : bounded D0 := by
    intro x hx
    exact hD x (by rw [hDword]; exact List.mem_cons_of_mem 8 hx)
  have hD0r : exitCarry D0.reverse 0≤1 := exit_bound D0.reverse 0 (by decide)
    (fun x hx => hD0 x (List.mem_reverse.mp hx))
  let x := 9+(8+exitCarry D0.reverse 0)%10
  have hXword : X=x::aligned D0 0 0 := by
    simpa only [hz1,hDword,aligned_cons,x,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hXdef
  have hXrange : 17≤x ∧ x≤18 := seventeen_aligned_scalar _ hD0r
  have hXne : X≠[] := by intro hn; rw [hXword] at hn; cases hn
  have hXhead : X.headD 0=x := by simp only [hXword,List.headD_cons]
  have hXr : exitCarry X.reverse 0=1 :=
    (ffba_seven_even_reverse_head X 0 hXne).trans
      (large_reverse_scalar _ _
        (by simpa only [hXhead] using Nat.le_trans (by decide : (10:Nat)≤17) hXrange.1)
        (by simpa only [hXhead] using hXrange.2)
        (ffba_seven_even_tail_bound X 0 hX (by decide)))
  have he1 : e=1 := hedef.trans hXr
  have hq13 : q=13 := by simpa only [he1,Nat.reduceAdd] using hSelected.2.2
  have hCut : List.zipWith (·+·) (digits X 0++[8+exitCarry X 0])
      (0::(digits X.reverse 0).reverse)=H++[16] := by
    simpa only [hSelected.2.1,he1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hcut
  have hxmod : x%10=7 ∨ x%10=8 := seventeen_mod_scalar _ hXrange.1 hXrange.2
  have hHne : H≠[] := by
    intro hn
    have hh := congrArg (fun P : List Nat => P.headD 0) hCut
    have hbad : x%10=16 := by
      simpa only [hXword,hn,digits,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
    exact seven_eight_ne_sixteen _ hxmod hbad
  have hHhead : x%10=H.headD 0 := by
    simpa only [hXhead,Nat.add_zero] using
      ffba_seven_even_padded_head X H 0 0 0 (8+exitCarry X 0) 16 hXne hHne hCut
  exact ⟨H,by simpa only [hq13] using hZword,hH,hHne,
    by simpa only [hHhead] using hxmod⟩

/-- The same phase58 terminal10 cut supplies a nonempty following word
whose head is12--15. Its reverse1 carry makes the actual aligned second
coefficient10, incompatible with the retained phase60 reverse0 port. -/
theorem phase58_thirteen_small_suffix_impossible
    (H Z W R Y : List Nat) (hH : bounded H) (hHne : H≠[])
    (hHhead : H.headD 0=7 ∨ H.headD 0=8)
    (hZword : Z=8::13::H) (hW : bounded W) (hR : bounded R)
    (hWdef : W=aligned Z 0 1) (h58 : phase58Prefix W=R++[10])
    (hRport : exitCarry R.tail.reverse 1=1)
    (hYdef : Y=aligned R 0 1) (hYport : exitCarry Y.tail.reverse 0=0) : False := by
  have hHhi : H.headD 0≤8 := by
    rcases hHhead with h7 | h8
    · simpa only [h7] using (by decide : (7:Nat)≤8)
    · simpa only [h8] using (by decide : (8:Nat)≤8)
  have hHtail := ffba_seven_even_tail_bound H 1 hH (by decide)
  have hHr : exitCarry H.reverse 1=0 :=
    (ffba_seven_even_reverse_head H 1 hHne).trans
      (small_reverse_scalar _ _ hHhi hHtail)
  have h13r : exitCarry (13::H).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hHr,Nat.reduceAdd,Nat.reduceDiv]
  let E := aligned H 1 1
  have hWword : W=17::6::E := by
    simpa only [hZword,aligned_cons,h13r,hHr,E,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hWdef
  have hWE : bounded (6::E) := by
    intro x hx
    exact hW x (by rw [hWword]; exact List.mem_cons_of_mem 17 hx)
  have hE : bounded E := fun x hx => hWE x (List.mem_cons_of_mem 6 hx)
  have hEhead := ffba_seven_even_aligned_head H E 1 1 hHne rfl
  have hErange : 15≤E.headD 0 ∧ E.headD 0≤18 := by
    simpa only [hEhead] using seven_eight_aligned_scalar
      (H.headD 0) (exitCarry H.tail.reverse 1) hHhead hHtail
  have hEne : E≠[] := by
    intro hn
    have hbad : (15:Nat)≤0 := by simpa only [hn,List.headD_nil] using hErange.1
    exact (by decide : ¬((15:Nat)≤0)) hbad
  have hEr : exitCarry E.reverse 1=1 :=
    (ffba_seven_even_reverse_head E 1 hEne).trans
      (large_reverse_scalar _ _ (Nat.le_trans (by decide) hErange.1) hErange.2
        (ffba_seven_even_tail_bound E 1 hE (by decide)))
  have h6r : exitCarry (6::E).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hEr,Nat.reduceAdd,Nat.reduceDiv]
  have h58actual : phase58Prefix (17::6::E)=R++[10] := by
    simpa only [hWword] using h58
  obtain ⟨K,hRword0,hK,hcut,hport⟩ :=
    ffba_six_eleven_phase58_cut 6 E R hWE hR h58actual hRport
  have hRword : R=14::14::K := by
    simpa only [h6r,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hRword0
  have hCut : List.zipWith (·+·) (digits E 0++[4+exitCarry E 0])
      (7::(digits E.reverse 1).reverse)=K++[10] := by
    change List.zipWith (·+·) (digits E ((6+1)/10)++[4+exitCarry E ((6+1)/10)])
      (((6+exitCarry E.reverse 1)%10)::(digits E.reverse 1).reverse)=K++[10] at hcut
    simpa only [hEr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hcut
  have hKrange0 := high_phase58_head_scalar (E.headD 0) hErange.1 hErange.2
  have hKne : K≠[] := by
    intro hn
    obtain ⟨a,A,hEword⟩ := List.exists_cons_of_ne_nil hEne
    have hh := congrArg (fun P : List Nat => P.headD 0) hCut
    have hbad : E.headD 0%10+7=10 := by
      simpa only [hEword,hn,digits,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
    exact hKrange0.2.2 hbad
  have hKhead : E.headD 0%10+7=K.headD 0 := by
    simpa only [Nat.add_zero] using
      ffba_seven_even_padded_head E K 0 1 7 (4+exitCarry E 0) 10 hEne hKne hCut
  have hKrange : 12≤K.headD 0 ∧ K.headD 0≤15 := by
    simpa only [hKhead] using And.intro hKrange0.1 hKrange0.2.1
  have hKr : exitCarry K.reverse 1=1 :=
    (ffba_seven_even_reverse_head K 1 hKne).trans
      (large_reverse_scalar _ _ (Nat.le_trans (by decide) hKrange.1)
        (Nat.le_trans hKrange.2 (by decide))
        (ffba_seven_even_tail_bound K 1 hK (by decide)))
  have h14r : exitCarry (14::K).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hKr,Nat.reduceAdd,Nat.reduceDiv]
  have hYword : Y=9::10::aligned K 1 1 := by
    simpa only [hRword,aligned_cons,h14r,hKr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hYdef
  have hbad : (10+exitCarry (aligned K 1 1).reverse 0)/10=0 := by
    simpa only [hYword,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hYport
  exact ten_reverse_nonzero _ hbad

/-- The universal late contradiction is independent of the t9 physical
branch. Every residual and reverse port refers to the same supplied words. -/
theorem thirteen_ten_small_following_impossible
    (T V B Z W R Y G : List Nat)
    (hSources : ThirteenFiftyEightSources T V B Z W R)
    (hTword : T=13::10::G) (hGlo : 5≤G.headD 0) (hGhi : G.headD 0≤8)
    (hW : bounded W) (hR : bounded R)
    (hYdef : Y=aligned R 0 1) (hYport : exitCarry Y.tail.reverse 0=0) : False := by
  obtain ⟨H,hZword,hH,hHne,hHhead⟩ :=
    thirteen_ten_small_phase56 T V B Z G hSources.1 hTword hGlo hGhi
  exact phase58_thirteen_small_suffix_impossible H Z W R Y hH hHne hHhead
    hZword hW hR hSources.2.1 hSources.2.2.1 hSources.2.2.2.1 hYdef hYport

/-- The two complete early residuals force the same later head7/8 when
the actual phase49 suffix starts9 and has reverse0 outlet1. -/
theorem nine_zero_source_late_seven_eight
    (E D C F H : List Nat) (hE : bounded E) (hD : bounded D)
    (hC : bounded C) (hF : bounded F)
    (hEne : E≠[]) (hDne : D≠[]) (hCne : C≠[]) (hFne : F≠[]) (hHne : H≠[])
    (hEhead : E.headD 0=9) (hEr : exitCarry E.reverse 0=1)
    (hDdef : D=aligned E 1 0) (hFdef : F=aligned C 0 1)
    (h50 : ninePhase50Tail D=C++[16]) (h52 : ninePhase52Tail F=H++[10]) :
    H.headD 0=7 ∨ H.headD 0=8 := by
  have hEtail := ffba_seven_even_tail_bound E 0 hE (by decide)
  have hEquot : (9+exitCarry E.tail.reverse 0)/10=1 := by
    simpa only [hEhead] using
      (ffba_seven_even_reverse_head E 0 hEne).symm.trans hEr
  have hEtail1 := nine_reverse_one_scalar _ hEtail hEquot
  have hDhead : D.headD 0=0 := by
    simpa only [hEhead,hEtail1,Nat.reduceAdd,Nat.reduceMod] using
      ffba_seven_even_aligned_head E D 1 0 hEne hDdef
  have hDr : exitCarry D.reverse 0=0 :=
    (ffba_seven_even_reverse_head D 0 hDne).trans
      (small_reverse_scalar _ _ (by simpa only [hDhead] using (by decide : (0:Nat)≤8))
        (ffba_seven_even_tail_bound D 0 hD (by decide)))
  have hChead : C.headD 0=0 := by
    have hh := ffba_seven_even_padded_head D C 0 0 (exitCarry D.reverse 0)
      (8+exitCarry D 0) 16 hDne hCne h50
    simpa only [hDhead,hDr,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  have hCtail := ffba_seven_even_tail_bound C 1 hC (by decide)
  have hFhead : F.headD 0=exitCarry C.tail.reverse 1 := by
    simpa only [hChead,Nat.zero_add,Nat.reduceMod,
      small_mod_scalar _ hCtail] using
        ffba_seven_even_aligned_head C F 0 1 hCne hFdef
  have hFsmall : F.headD 0≤1 := by simpa only [hFhead] using hCtail
  have hFr : exitCarry F.reverse 1=0 :=
    (ffba_seven_even_reverse_head F 1 hFne).trans
      (small_reverse_scalar _ _ (Nat.le_trans hFsmall (by decide))
        (ffba_seven_even_tail_bound F 1 hF (by decide)))
  have hHhead : F.headD 0+7=H.headD 0 := by
    simpa only [hFr,Nat.add_zero,small_mod_scalar _ hFsmall] using
      ffba_seven_even_padded_head F H 0 1 (7+exitCarry F.reverse 1)
        (4+exitCarry F 0) 10 hFne hHne h52
  simpa only [hHhead] using seven_plus_bit_scalar (F.headD 0) hFsmall

/-- This excludes the next coefficient9 of the actual t9 arm. The
complete Thirteen producer and the phase60 outlet belong to the same Q. -/
theorem eleven_one_nine_following_ne_nine
    (Q : Nat → List Nat) (hJoin : ElevenOneNineJoinedTrace Q) :
    (Q 49).tail.tail.tail.tail.headD 0≠9 := by
  intro hNine
  have hLate : ThirteenRawSources Q := hJoin.1.2.2.1
  have hUniform : FiftySixSixtyTrace Q := hLate.1.2.1
  have hRows : FiftySixSixtyHeadRows Q := hLate.1.2.2
  obtain ⟨E,D,C,F,H,h49,h50,h51,h52,h53,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hEf,hEr,hCf,hCr,hHf,hHr,
    hDE,hCD,hFC,hHF,h50full,h50cut,h52full,h52cut⟩ := hJoin.2.2
  have hEhead : E.headD 0=9 := by
    simpa only [h49,List.tail_cons] using hNine
  have hHheads := nine_zero_source_late_seven_eight E D C F H hE hD hC hF
    hEne hDne hCne hFne hHne hEhead hEr hDdef hFdef h50cut h52cut
  have hHlo : 5≤H.headD 0 := by
    rcases hHheads with h7 | h8
    · simpa only [h7] using (by decide : (5:Nat)≤7)
    · simpa only [h8] using (by decide : (5:Nat)≤8)
  have hHhi : H.headD 0≤8 := by
    rcases hHheads with h7 | h8
    · simpa only [h7] using (by decide : (7:Nat)≤8)
    · simpa only [h8] using (by decide : (8:Nat)≤8)
  obtain ⟨V,B,hFull⟩ := hLate.2.1
  have hTword : (Q 53).tail.tail=13::10::H := by simp only [h53,List.tail_cons]
  obtain ⟨hEdges,h56,h57,h58,h59,h60,h61,hMap56,h57f,h57r,h58def,hMap58,
    h59f,h59r,h60def,hMap60⟩ := hUniform
  have h60port : exitCarry (Q 60).tail.reverse 0=0 := by
    rcases hRows with h9 | h6 | h8
    · exact h9.2.2.2.2.2.2.2.2
    · exact h6.2.2.2.2.2.2.2
    · exact h8.2.2.2.2.2.2.2
  exact thirteen_ten_small_following_impossible ((Q 53).tail.tail) V B
    (Q 57) (Q 58) (Q 59) (Q 60) H hFull hTword hHlo hHhi h58 h59 h60def h60port

abbrev NineFifteenFollowingOneTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenPhase44LeadingTrace Q ∧ ElevenOneNineJoinedTrace Q ∧
    (Q 45).tail.tail.tail.tail.tail.tail≠[] ∧
    exitCarry (Q 45).tail.tail.tail.tail.tail.tail.reverse 1=1 ∧
    (Q 46).tail.tail.tail.tail.headD 0=5 ∧
    (Q 47).tail.tail.tail.tail.headD 0=14 ∧
    (Q 48).tail.tail.tail.tail.headD 0=9 ∧
    (Q 49).tail.tail.tail.tail.headD 0=
      10+exitCarry (Q 48).tail.tail.tail.tail.reverse 0

/-- Both complete parents remain before the surviving actual row.
The removed row uses the same Q49 suffix in the generic t9 obstruction. -/
theorem nine_fifteen_following_one
    (Q : Nat → List Nat) (hLeading : NineFifteenPhase44LeadingTrace Q)
    (hJoin : ElevenOneNineJoinedTrace Q) : NineFifteenFollowingOneTrace Q := by
  have hKeep := hLeading
  have hNeNine := eleven_one_nine_following_ne_nine Q hJoin
  obtain ⟨hEarlier,hOpening,hBoundary,M,T,C,J,F,R,h44,h45,h46,h47,h48,h49,
    hM,hT,hC,hJ,hF,hR,hM9,hMr,hTne,hRne,hCdef,hJdef,hFdef,h48map,
    hTr,hJr,hRr,hFr,hRaw,hRows,hT12,h45sixth⟩ := hLeading
  have hSelected : exitCarry T.tail.reverse 1=1 ∧ C.headD 0=5 ∧ J.headD 0=14 ∧
      exitCarry J.tail.reverse 1=0 ∧ F.headD 0=9 ∧
      R.headD 0=10+exitCarry F.reverse 0 := by
    rcases hRows with h0 | h1
    · have hBad : (Q 49).tail.tail.tail.tail.headD 0=9 := by
        simpa only [h49,List.tail_cons] using h0.2.2.2.2.2.2.2.1
      exact False.elim (hNeNine hBad)
    · exact h1.2
  have hTailne : T.tail≠[] := by
    intro hn
    obtain ⟨t,U,hTword⟩ := List.exists_cons_of_ne_nil hTne
    have ht : t=12 := by simpa only [hTword,List.headD_cons] using hT12
    have hUnil : U=[] := by simpa only [hTword,List.tail_cons] using hn
    have hTsingle : T=[12] := by simpa only [ht,hUnil] using hTword
    have hCsingle : C=[5] := by
      simpa only [hTsingle,aligned,digits,exitCarry,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCdef
    have hJpair : J=[14,10] := by
      simpa only [hCsingle,eighteenPhase46Tail,digits,exitCarry,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hJdef
    have hBad : (1:Nat)=0 := by
      simpa only [hJpair,List.tail_cons,List.reverse_cons,List.reverse_nil,
        List.nil_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSelected.2.2.2.1
    exact (by decide : (1:Nat)≠0) hBad
  have hCne : C≠[] := by
    intro hn
    have hbad : (0:Nat)=5 := by simpa only [hn,List.headD_nil] using hSelected.2.1
    exact (by decide : (0:Nat)≠5) hbad
  obtain ⟨c,C0,hCword⟩ := List.exists_cons_of_ne_nil hCne
  exact ⟨hKeep,hJoin,
    by simpa only [h45,List.tail_cons] using hTailne,
    by simpa only [h45,List.tail_cons] using hSelected.1,
    by simpa only [h46,hCword,List.cons_append,List.tail_cons,List.headD_cons] using
      (show C.headD 0=5 from hSelected.2.1),
    by simpa only [h47,List.tail_cons] using hSelected.2.2.1,
    by simpa only [h48,List.tail_cons] using hSelected.2.2.2.2.1,
    by simpa only [h49,h48,List.tail_cons] using hSelected.2.2.2.2.2⟩

theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_following_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      NineFifteenFollowingOneTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_phase44_leading Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  have hLeading := hKeep.2 h11 hone ht9 h15
  have hBoundaryKeep := hKeep.1.1.2 h11 hone ht9 h15
  have hJoin : ElevenOneNineJoinedTrace Q := hBoundaryKeep.1.1.1.1
  exact nine_fifteen_following_one Q hLeading hJoin

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_following_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      NineFifteenFollowingOneTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_phase44_leading Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  have hLeading := hKeep.2 h11 hone ht9 h15
  have hBoundaryKeep := hKeep.1.1.2 h11 hone ht9 h15
  have hJoin : ElevenOneNineJoinedTrace Q := hBoundaryKeep.1.1.1.1
  exact nine_fifteen_following_one Q hLeading hJoin

#print axioms thirteen_ten_small_phase56
#print axioms phase58_thirteen_small_suffix_impossible
#print axioms thirteen_ten_small_following_impossible
#print axioms nine_zero_source_late_seven_eight
#print axioms eleven_one_nine_following_ne_nine
#print axioms nine_fifteen_following_one
#print axioms returning_phase43_seven_eight_eleven_one_nine_fifteen_following_one
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_following_one
end PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
end UniformCapLeftTailDynamics
