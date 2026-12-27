import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenLate

/-! Necessary same-word port selection for the actual t9 fifth11 suffix.
The complete phase50/52/54 equations and both physical parents are retained. -/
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
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthEleven
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenLate
namespace PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne

private theorem three_residue_lower (d q : Nat) (hq : q≤1) :
    3≤d%10+(3+q)%10 := by
  have hm : (3+q)%10=3+q := Nat.mod_eq_of_lt (by omega)
  rw [hm]
  omega

private theorem zero_aligned_three_bounds (c r : Nat)
    (hc : 3≤c) (hr : r≤1) (hq : (c+r)/10=0) :
    6≤c%10+(c+r)%10 ∧ c%10+(c+r)%10≤18 := by
  have hc9 : c≤9 := by omega
  have hcr9 : c+r≤9 := by omega
  have hm : c%10=c := Nat.mod_eq_of_lt (by omega)
  have hmr : (c+r)%10=c+r := Nat.mod_eq_of_lt (by omega)
  rw [hm,hmr]
  constructor <;> omega

private theorem six_residue_lower (f s : Nat)
    (hlo : 6≤f) (hhi : f≤18) (hs : s≤1) :
    7≤f%10+(6+(f+s)/10)%10 := by
  have hq : (f+s)/10≤1 := by omega
  have hm : (6+(f+s)/10)%10=6+(f+s)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm]
  by_cases hlt : f<10
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hq1 : (f+s)/10=1 := by omega
    rw [hq1]
    omega

private theorem thirteen_large_following_scalar (a r n s : Nat)
    (hlo : 6≤a) (hr : r≤1) (hs : s≤1) (hq : (a+r)/10=0)
    (hn : n=(a+1)%10+(a+r)%10) :
    9≤n ∧ 10≤n%10+(7+(n+s)/10)%10 := by
  have ha : a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases ffba_t9_zero_bit_cases r hr with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hn <;>
    subst n <;>
    rcases ffba_t9_zero_bit_cases s hs with rfl | rfl <;>
    simp_all

/-- The actual reverse1-zero target suffix is nonempty. The complete
terminal16 map then gives its first genuine coefficient, beyond the3. -/
theorem three_phase50_tail_lower
    (D C : List Nat) (hD : bounded D)
    (hCr : exitCarry C.reverse 1=0)
    (hmap : ninePhase50Tail (3::D)=(3::C)++[16]) :
    C≠[] ∧ 3≤C.headD 0 := by
  have hCne : C≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hCr
    exact (by decide : (1:Nat)≠0) hh
  have hlen : D.length=C.length := by
    have hh := congrArg List.length hmap
    simp only [ninePhase50Tail,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  have hDne : D≠[] := by
    intro hn
    have hc0 : C.length=0 := by
      simpa only [hn,List.length_nil] using hlen.symm
    exact hCne (List.length_eq_zero.mp hc0)
  obtain ⟨d,A,hDword⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨c,T,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hcell : D.headD 0%10+(3+exitCarry D.reverse 0)%10=C.headD 0 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) hmap
    unfold ninePhase50Tail at hh
    rw [ffba_seven_six_zero_reverse_digits_cons 3 D 0] at hh
    simpa only [hDword,hCword,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hh
  have hlo := three_residue_lower (D.headD 0) (exitCarry D.reverse 0) hr
  exact ⟨hCne,by simpa only [hcell] using hlo⟩

/-- The same low0/high1 alignment and full terminal10 map carry the
preceding lower bound to the actual suffix after13. -/
theorem six_phase52_tail_lower
    (C F H : List Nat) (hC : bounded C) (hF : bounded F)
    (hClo : 3≤C.headD 0) (hCr : exitCarry C.reverse 1=0)
    (hFdef : F=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (hHr : exitCarry H.reverse 1=0)
    (hmap : ninePhase52Tail (6::F)=(13::H)++[10]) :
    7≤H.headD 0 := by
  have hCne : C≠[] := by
    intro hn
    have hh : (3:Nat)≤0 := by simpa only [hn,List.headD_nil] using hClo
    exact (by decide : ¬((3:Nat)≤0)) hh
  have hCtail := ffba_seven_even_tail_bound C 1 hC (by decide)
  have hCquot : (C.headD 0+exitCarry C.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head C 1 hCne).symm.trans hCr
  have hFhead := ffba_seven_even_aligned_head C F 0 1 hCne hFdef
  have hBounds : 6≤F.headD 0 ∧ F.headD 0≤18 := by
    have hh := zero_aligned_three_bounds (C.headD 0)
      (exitCarry C.tail.reverse 1) hClo hCtail hCquot
    simpa only [hFhead,Nat.add_zero] using hh
  have hFne : F≠[] := by
    intro hn
    have hh : (6:Nat)≤0 := by simpa only [hn,List.headD_nil] using hBounds.1
    exact (by decide : ¬((6:Nat)≤0)) hh
  have hHne : H≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hHr
    exact (by decide : (1:Nat)≠0) hh
  obtain ⟨f,A,hFword⟩ := List.exists_cons_of_ne_nil hFne
  obtain ⟨h,K,hHword⟩ := List.exists_cons_of_ne_nil hHne
  have hcell : F.headD 0%10+(6+exitCarry F.reverse 1)%10=H.headD 0 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) hmap
    unfold ninePhase52Tail at hh
    rw [ffba_seven_six_zero_reverse_digits_cons 6 F 1] at hh
    simpa only [hFword,hHword,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hh
  have hFtail := ffba_seven_even_tail_bound F 1 hF (by decide)
  have hFquot := ffba_seven_even_reverse_head F 1 hFne
  have hcell' :
      F.headD 0%10+(6+(F.headD 0+exitCarry F.tail.reverse 1)/10)%10=H.headD 0 := by
    simpa only [hFquot] using hcell
  have hlo := six_residue_lower (F.headD 0) (exitCarry F.tail.reverse 1)
    hBounds.1 hBounds.2 hFtail
  simpa only [hcell'] using hlo

/-- The complete phase54 cut bounds the actual suffix after a head13.
The retained reverse-zero outlet belongs to the same complete image. -/
theorem ten_late_zero_thirteen_following_head_upper
    (G V B Z : List Nat) (hSources : TenLateZeroSources G V B Z)
    (hG : bounded G) (hGhead : G.headD 0=13) :
    G.tail.headD 0≤5 := by
  have hGtail := ten_late_zero_thirteen_following_reverse_zero
    G V B Z hSources hG hGhead
  obtain ⟨N,D,X,K,hVword,hBword,hNdef,hXdef,hN,hD,hX,hK,
    hDr0,hXr0,h54,hZword,hKne,hKhead,h56⟩ := hSources
  have hGne : G≠[] := by
    intro hn
    have hh : (0:Nat)=13 := by simpa only [hn,List.headD_nil] using hGhead
    exact (by decide : (0:Nat)≠13) hh
  obtain ⟨g,A,hGword0⟩ := List.exists_cons_of_ne_nil hGne
  have hg : g=13 := by simpa only [hGword0,List.headD_cons] using hGhead
  have hGword : G=13::A := by simpa only [hg] using hGword0
  have hA : bounded A := by
    intro x hx
    exact hG x (by rw [hGword]; exact List.mem_cons_of_mem 13 hx)
  have hAr0 : exitCarry A.reverse 1=0 := by
    simpa only [hGword,List.tail_cons] using hGtail
  by_cases hsmall : A.headD 0≤5
  · simpa only [hGword,List.tail_cons] using hsmall
  · exfalso
    have hAlo : 6≤A.headD 0 := by omega
    have hAne : A≠[] := by
      intro hn
      have hh : (6:Nat)≤0 := by simpa only [hn,List.headD_nil] using hAlo
      exact (by decide : ¬((6:Nat)≤0)) hh
    have hAtail := ffba_seven_even_tail_bound A 1 hA (by decide)
    have hAquot : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
      (ffba_seven_even_reverse_head A 1 hAne).symm.trans hAr0
    let N0 := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hNword : N=7::N0 := by
      simpa only [hGword,aligned_cons,hAr0,N0,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hNdef
    have hN0 : bounded N0 := by
      intro x hx
      exact hN x (by rw [hNword]; exact List.mem_cons_of_mem 7 hx)
    have hN0r : exitCarry N0.reverse 0≤1 := exit_bound N0.reverse 0 (by decide)
      (fun x hx => hN0 x (List.mem_reverse.mp hx))
    have hN0tail := ffba_seven_even_tail_bound N0 0 hN0 (by decide)
    have hN0head := ffba_seven_even_aligned_head A N0 1 1 hAne rfl
    have hScalar := thirteen_large_following_scalar (A.headD 0)
      (exitCarry A.tail.reverse 1) (N0.headD 0) (exitCarry N0.tail.reverse 0)
      hAlo hAtail hN0tail hAquot hN0head
    have hN0ne : N0≠[] := by
      intro hn
      have hh : (9:Nat)≤0 := by simpa only [hn,List.headD_nil] using hScalar.1
      exact (by decide : ¬((9:Nat)≤0)) hh
    have hNr0 : exitCarry N.reverse 0=0 := by
      have hh := ffba_t9_late_small_reverse_scalar 7
        (exitCarry N0.reverse 0) (by decide) hN0r
      simpa only [hNword,List.reverse_cons,exit_append,exitCarry] using hh
    have hNr : exitCarry N.reverse 0≤1 := by
      simpa only [hNr0] using (by decide : (0:Nat)≤1)
    have hfactor := ffba_t9_following_zero_seven_two_factor N hNr
    have hCut : List.zipWith (·+·) (digits N 0++[2+exitCarry N 0])
        ((2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)=D :=
      (List.cons.inj (hfactor.symm.trans h54)).2
    let D0 := List.zipWith (·+·) (digits N0 0++[2+exitCarry N0 0])
      (((7+exitCarry N0.reverse 0)%10)::(digits N0.reverse 0).reverse)
    have hDword : D=9::D0 := by
      have hh := hCut
      rw [hNr0,hNword,ffba_seven_six_zero_reverse_digits_cons 7 N0 0] at hh
      simpa only [D0,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
        Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh.symm
    have hD0 : bounded D0 := by
      intro x hx
      exact hD x (by rw [hDword]; exact List.mem_cons_of_mem 9 hx)
    have hD0r : exitCarry D0.reverse 0≤1 := exit_bound D0.reverse 0 (by decide)
      (fun x hx => hD0 x (List.mem_reverse.mp hx))
    have hDquot : (9+exitCarry D0.reverse 0)/10=0 := by
      simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using hDr0
    have hD0r0 : exitCarry D0.reverse 0=0 :=
      ffba_t9_zero_nine_reverse_zero _ hD0r hDquot
    obtain ⟨n,U,hN0word⟩ := List.exists_cons_of_ne_nil hN0ne
    have hD0head : N0.headD 0%10+(7+exitCarry N0.reverse 0)%10=D0.headD 0 := by
      simp only [D0,hN0word,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero]
    have hN0quot := ffba_seven_even_reverse_head N0 0 hN0ne
    have hcell :
        N0.headD 0%10+(7+(N0.headD 0+exitCarry N0.tail.reverse 0)/10)%10=D0.headD 0 := by
      simpa only [hN0quot] using hD0head
    have hD0lo : 10≤D0.headD 0 := by
      simpa only [hcell] using hScalar.2
    have hD0ne : D0≠[] := by
      intro hn
      have hh : (10:Nat)≤0 := by simpa only [hn,List.headD_nil] using hD0lo
      exact (by decide : ¬((10:Nat)≤0)) hh
    have hbad : (D0.headD 0+exitCarry D0.tail.reverse 0)/10=0 :=
      (ffba_seven_even_reverse_head D0 0 hD0ne).symm.trans hD0r0
    exact ffba_t9_following_zero_high_reverse _ _ hD0lo hbad

/-- Both complete early cuts and the same late source record exclude
the reverse1-zero arm of C.tail. The compared lower and upper bounds
belong to the identical H.tail. -/
theorem eleven_zero_full_maps_zero_impossible
    (E D C F H V B Z : List Nat)
    (hE : bounded E) (hD : bounded D) (hC : bounded C)
    (hF : bounded F) (hH : bounded H)
    (hEne : E≠[]) (hCne : C≠[]) (hHne : H≠[])
    (hEhead : E.headD 0=11) (hEtail : exitCarry E.tail.reverse 0=0)
    (hDdef : D=N152CarrySeparation.NeutralRunInverse.aligned E 1 0)
    (hFdef : F=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (h50 : ninePhase50Tail D=C++[16]) (h52 : ninePhase52Tail F=H++[10])
    (hZero : TenLateZeroSources H V B Z)
    (hq0 : exitCarry C.tail.reverse 1=0) : False := by
  have hHeads := eleven_zero_source_late_heads E D C F H hE hD hC hF
    hEne hCne hHne hEhead hEtail hDdef hFdef h50 h52
  have h13 : H.headD 0=13 := by
    simpa only [hq0,Nat.add_zero] using hHeads.2.2
  have hHtail0 := ten_late_zero_thirteen_following_reverse_zero H V B Z hZero hH h13
  have hUpper := ten_late_zero_thirteen_following_head_upper H V B Z hZero hH h13
  obtain ⟨e,A,hEword0⟩ := List.exists_cons_of_ne_nil hEne
  have he : e=11 := by simpa only [hEword0,List.headD_cons] using hEhead
  have hEword : E=11::A := by simpa only [he] using hEword0
  obtain ⟨c,C1,hCword0⟩ := List.exists_cons_of_ne_nil hCne
  have hc : c=3 := by simpa only [hCword0,List.headD_cons] using hHeads.1
  have hCword : C=3::C1 := by simpa only [hc] using hCword0
  obtain ⟨h,H1,hHword0⟩ := List.exists_cons_of_ne_nil hHne
  have hh : h=13 := by simpa only [hHword0,List.headD_cons] using h13
  have hHword : H=13::H1 := by simpa only [hh] using hHword0
  have hAr0 : exitCarry A.reverse 0=0 := by
    simpa only [hEword,List.tail_cons] using hEtail
  have hC1r0 : exitCarry C1.reverse 1=0 := by
    simpa only [hCword,List.tail_cons] using hq0
  have hH1r0 : exitCarry H1.reverse 1=0 := by
    simpa only [hHword,List.tail_cons] using hHtail0
  let D1 := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
  have hDword : D=3::D1 := by
    simpa only [hEword,aligned_cons,hAr0,D1,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hDdef
  have hD1 : bounded D1 := by
    intro x hx
    exact hD x (by rw [hDword]; exact List.mem_cons_of_mem 3 hx)
  have hC1 : bounded C1 := by
    intro x hx
    exact hC x (by rw [hCword]; exact List.mem_cons_of_mem 3 hx)
  let F1 := N152CarrySeparation.NeutralRunInverse.aligned C1 0 1
  have hFword : F=6::F1 := by
    simpa only [hCword,aligned_cons,hC1r0,F1,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hFdef
  have hF1 : bounded F1 := by
    intro x hx
    exact hF x (by rw [hFword]; exact List.mem_cons_of_mem 6 hx)
  have h50cut : ninePhase50Tail (3::D1)=(3::C1)++[16] := by
    simpa only [hDword,hCword] using h50
  have h52cut : ninePhase52Tail (6::F1)=(13::H1)++[10] := by
    simpa only [hFword,hHword] using h52
  have hClo := (three_phase50_tail_lower D1 C1 hD1 hC1r0 h50cut).2
  have hHlo := six_phase52_tail_lower C1 F1 H1 hC1 hF1 hClo hC1r0 rfl hH1r0 h52cut
  have hHupper : H1.headD 0≤5 := by
    simpa only [hHword,List.tail_cons] using hUpper
  have hbad : (7:Nat)≤5 := Nat.le_trans hHlo hHupper
  exact (by decide : ¬((7:Nat)≤5)) hbad

abbrev NineFifteenFifthElevenPortOneTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenFifthElevenLateTrace Q ∧
    exitCarry (Q 51).tail.tail.tail.tail.tail.reverse 1=1 ∧
    (Q 52).tail.tail.tail.tail.headD 0=7 ∧
    (Q 53).tail.tail.tail.tail.headD 0=14 ∧
    exitCarry (Q 53).tail.tail.tail.tail.tail.reverse 1=1

/-- Every inherited predicate and complete word is kept before selecting
the necessary correlated port1/head7/head14 row. -/
theorem nine_fifteen_fifth_eleven_port_one
    (Q : Nat → List Nat) (hLate : NineFifteenFifthElevenLateTrace Q) :
    NineFifteenFifthElevenPortOneTrace Q := by
  have hFifth := hLate.1
  have hJoin := hFifth.1.1.2.1
  have hSources := eleven_one_nine_late_zero_sources Q hJoin
  obtain ⟨E,D,C,F,H,h49,h50,h51,h52,h53,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hEf,hEr,hCf,hCr,hHf,hHr,
    hDE,hCD,hFC,hHF,h50full,h50cut,h52full,h52cut⟩ := hJoin.2.2
  have hEhead : E.headD 0=11 := by
    simpa only [h49,List.tail_cons] using hFifth.2
  have hEtail : exitCarry E.tail.reverse 0=0 := by
    simpa only [h49,List.tail_cons] using hFifth.1.2
  obtain ⟨hJoinKeep,V,B,hFull,hZero⟩ := hSources
  have hZeroH : TenLateZeroSources H V B (Q 57) := by
    simpa only [h53,List.tail_cons] using hZero
  have hq : exitCarry C.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound C 1 hC (by decide)
  have hq1 : exitCarry C.tail.reverse 1=1 := by
    rcases ffba_t9_zero_bit_cases _ hq with h0 | h1
    · exact False.elim
        (eleven_zero_full_maps_zero_impossible E D C F H V B (Q 57)
          hE hD hC hF hH hEne hCne hHne hEhead hEtail hDdef hFdef
          h50cut h52cut hZeroH h0)
    · exact h1
  have hqActual : exitCarry (Q 51).tail.tail.tail.tail.tail.reverse 1=1 := by
    simpa only [h51,List.tail_cons] using hq1
  refine ⟨hLate,hqActual,?_,?_,?_⟩
  · simpa only [hqActual,Nat.reduceAdd] using hLate.2.2.1
  · simpa only [hqActual,Nat.reduceAdd] using hLate.2.2.2.1
  · exact hLate.2.2.2.2.trans hqActual

/-- Preserve the complete original physical producer before appending the same-Q port selection. -/
theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven_port_one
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
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenPortOneTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven_late Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_fifth_eleven_port_one Q (hKeep.2 h11 hone ht9 h15)

/-- Preserve the complete original physical producer before appending the same-Q port selection. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven_port_one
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
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenPortOneTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven_late Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_fifth_eleven_port_one Q (hKeep.2 h11 hone ht9 h15)

end PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne.three_phase50_tail_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne.six_phase52_tail_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne.ten_late_zero_thirteen_following_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne.eleven_zero_full_maps_zero_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne.nine_fifteen_fifth_eleven_port_one
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne.returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven_port_one
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne.returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven_port_one
