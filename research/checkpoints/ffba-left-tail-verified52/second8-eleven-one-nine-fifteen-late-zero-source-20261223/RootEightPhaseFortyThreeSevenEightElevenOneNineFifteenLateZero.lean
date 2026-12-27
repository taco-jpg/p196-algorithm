import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts

/-! Necessary same-word refinements of the actual t9/o15 late suffix.
All complete residuals remain inputs, and the joined parent is preserved. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenSixZeroLateRepeated
open PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenSixZeroLateEleven
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
open PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts
open PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero

macro "ffba_t9_zero_bit_cases" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.carry_bit_cases))

macro "ffba_t9_zero_nine_reverse_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.nine_reverse_zero_port))

macro "ffba_t9_zero_nine_reverse_one" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing.nine_reverse_one_scalar))

private theorem nine_six_head_scalar (e : Nat) (he : e≤1) :
    15≤9+(6+e)%10 ∧ 9+(6+e)%10≤16 ∧ 9+(6+e)%10≠10 := by
  omega

private theorem high_reverse_nonzero (a r : Nat) (ha : 10≤a) :
    (a+r)/10≠0 := by
  omega

private theorem fifteen_aligned_head_lower (r : Nat) (hr : r≤1) :
    10≤6+(15+r)%10 := by
  omega

/-- The actual phase58/60 ports exclude the complete phase57 prefix
8,13,9. The two possible reverse-one inlets of the same suffix are retained. -/
theorem phase58_thirteen_nine_suffix_impossible
    (H Z W R Y : List Nat) (hH : bounded H) (hHne : H≠[])
    (hHhead : H.headD 0=9)
    (hZword : Z=8::13::H) (hW : bounded W) (hR : bounded R)
    (hWdef : W=aligned Z 0 1) (h58 : phase58Prefix W=R++[10])
    (hRport : exitCarry R.tail.reverse 1=1)
    (hYdef : Y=aligned R 0 1) (hYport : exitCarry Y.tail.reverse 0=0) : False := by
  obtain ⟨a,A,hHword0⟩ := List.exists_cons_of_ne_nil hHne
  have ha9 : a=9 := by simpa only [hHword0,List.headD_cons] using hHhead
  have hHword : H=9::A := by simpa only [ha9] using hHword0
  have hA : bounded A := by
    intro x hx
    exact hH x (by rw [hHword]; exact List.mem_cons_of_mem 9 hx)
  have hAr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hHr : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hquot : (9+exitCarry A.reverse 1)/10=exitCarry H.reverse 1 := by
    simp only [hHword,List.reverse_cons,exit_append,exitCarry]
  have h13r : exitCarry (13::H).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      ffba_t9_late_large_reverse_scalar 13 _ (by decide) (by decide) hHr
  let E := aligned H 1 1
  have hEword : E=((9+1)%10+(9+exitCarry A.reverse 1)%10)::aligned A 1 1 := by
    simp only [E,hHword,aligned_cons,Nat.reduceAdd,Nat.reduceDiv]
  have hEne : E≠[] := by intro hn; rw [hEword] at hn; cases hn
  rcases ffba_t9_zero_bit_cases _ hHr with hHr0 | hHr1
  · have hAr0 : exitCarry A.reverse 1=0 :=
      ffba_t9_zero_nine_reverse_zero _ hAr (hquot.trans hHr0)
    have hWword : W=17::6::E := by
      simpa only [hZword,aligned_cons,h13r,hHr0,E,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hWdef
    have hWE : bounded (6::E) := by
      intro x hx
      exact hW x (by rw [hWword]; exact List.mem_cons_of_mem 17 hx)
    have hE : bounded E := fun x hx => hWE x (List.mem_cons_of_mem 6 hx)
    have hEhead : E.headD 0=9 := by
      simp only [hEword,hAr0,List.headD_cons,Nat.reduceAdd,Nat.reduceMod]
    have hEr : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have h6r : exitCarry (6::E).reverse 1=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using
        ffba_t9_late_small_reverse_scalar 6 _ (by decide) hEr
    have h58actual : phase58Prefix (17::6::E)=R++[10] := by
      simpa only [hWword] using h58
    obtain ⟨K,hRword0,hK,hcut,hport⟩ :=
      ffba_six_eleven_phase58_cut 6 E R hWE hR h58actual hRport
    have hRword : R=14::14::K := by
      simpa only [h6r,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hRword0
    have hCut : List.zipWith (·+·) (digits E 0++[4+exitCarry E 0])
        (((6+exitCarry E.reverse 1)%10)::(digits E.reverse 1).reverse)=K++[10] := by
      change List.zipWith (·+·) (digits E ((6+1)/10)++[4+exitCarry E ((6+1)/10)])
        (((6+exitCarry E.reverse 1)%10)::(digits E.reverse 1).reverse)=K++[10] at hcut
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hcut
    have hRange := nine_six_head_scalar _ hEr
    have hKne : K≠[] := by
      intro hn
      have hh := congrArg (fun P : List Nat => P.headD 0) hCut
      have hbad : 9+(6+exitCarry E.reverse 1)%10=10 := by
        simpa only [hEword,hAr0,hn,digits,List.nil_append,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.add_zero] using hh
      exact hRange.2.2 hbad
    have hKhead : 9+(6+exitCarry E.reverse 1)%10=K.headD 0 := by
      simpa only [hEhead,Nat.add_zero,Nat.reduceMod] using
        ffba_seven_even_padded_head E K 0 1 ((6+exitCarry E.reverse 1)%10)
          (4+exitCarry E 0) 10 hEne hKne hCut
    have hKlo : 15≤K.headD 0 := by simpa only [hKhead] using hRange.1
    have hKhi : K.headD 0≤16 := by simpa only [hKhead] using hRange.2.1
    have hKr : exitCarry K.reverse 1=1 :=
      (ffba_seven_even_reverse_head K 1 hKne).trans
        (ffba_t9_late_large_reverse_scalar _ _ (Nat.le_trans (by decide) hKlo)
          (Nat.le_trans hKhi (by decide))
          (ffba_seven_even_tail_bound K 1 hK (by decide)))
    have h14r : exitCarry (14::K).reverse 1=1 := by
      simp only [List.reverse_cons,exit_append,exitCarry,hKr,Nat.reduceAdd,Nat.reduceDiv]
    have hYword : Y=9::10::aligned K 1 1 := by
      simpa only [hRword,aligned_cons,h14r,hKr,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hYdef
    have hbad : (10+exitCarry (aligned K 1 1).reverse 0)/10=0 := by
      simpa only [hYword,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hYport
    exact high_reverse_nonzero 10 _ (by decide) hbad
  · have hAr1 : exitCarry A.reverse 1=1 :=
      ffba_t9_zero_nine_reverse_one _ hAr (hquot.trans hHr1)
    have hWword : W=17::7::E := by
      simpa only [hZword,aligned_cons,h13r,hHr1,E,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hWdef
    have hWE : bounded (7::E) := by
      intro x hx
      exact hW x (by rw [hWword]; exact List.mem_cons_of_mem 17 hx)
    have hE : bounded E := fun x hx => hWE x (List.mem_cons_of_mem 7 hx)
    have hEhead : E.headD 0=0 := by
      simp only [hEword,hAr1,List.headD_cons,Nat.reduceAdd,Nat.reduceMod]
    have hEr : exitCarry E.reverse 1=0 :=
      (ffba_seven_even_reverse_head E 1 hEne).trans
        (ffba_t9_late_small_reverse_scalar _ _
          (by simpa only [hEhead] using (by decide : (0:Nat)≤8))
          (ffba_seven_even_tail_bound E 1 hE (by decide)))
    have h7r : exitCarry (7::E).reverse 1=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry,hEr,Nat.reduceAdd,Nat.reduceDiv]
    have h58actual : phase58Prefix (17::7::E)=R++[10] := by
      simpa only [hWword] using h58
    obtain ⟨K,hRword0,hK,hcut,hport⟩ :=
      ffba_six_eleven_phase58_cut 7 E R hWE hR h58actual hRport
    have hRword : R=14::15::K := by
      simpa only [h7r,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hRword0
    have hKr : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have h15r : exitCarry (15::K).reverse 1=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using
        ffba_t9_late_large_reverse_scalar 15 _ (by decide) (by decide) hKr
    have hYword : Y=9::(6+(15+exitCarry K.reverse 1)%10)::aligned K 1 1 := by
      simpa only [hRword,aligned_cons,h15r,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hYdef
    have hbad : ((6+(15+exitCarry K.reverse 1)%10)+
        exitCarry (aligned K 1 1).reverse 0)/10=0 := by
      simpa only [hYword,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hYport
    exact high_reverse_nonzero _ _ (fifteen_aligned_head_lower _ hKr) hbad

/-- The exact surviving phase54/56 words, with both actual reverse-zero
ports and the full variable-pad terminal16 equation. -/
def TenLateZeroSources (G V B Z : List Nat) : Prop :=
  ∃ N D X K : List Nat,
    V=7::2::N ∧ B=9::9::D ∧
    N=aligned G 1 1 ∧ X=aligned D 1 0 ∧
    bounded N ∧ bounded D ∧ bounded X ∧ bounded K ∧
    exitCarry D.reverse 0=0 ∧ exitCarry X.reverse 0=0 ∧
    phase54ElevenFollowingResidual 7 (2::N)=9::D ∧
    Z=8::12::K ∧ K≠[] ∧ K.headD 0=18 ∧
    List.zipWith (·+·) (digits (9::X) 0++[8+exitCarry (9::X) 0])
      (9::(digits (9::X).reverse 0).reverse)=K++[16]

theorem thirteen_ten_late_zero_sources
    (T V B Z W R Y G : List Nat)
    (hSources : ThirteenFiftyEightSources T V B Z W R)
    (hTword : T=13::10::G) (hW : bounded W) (hR : bounded R)
    (hYdef : Y=aligned R 0 1) (hYport : exitCarry Y.tail.reverse 0=0) :
    TenLateZeroSources G V B Z := by
  have hGr1 := thirteen_ten_following_reverse_one T V B Z W R Y G
    hSources hTword hW hR hYdef hYport
  obtain ⟨hVdef,h54,h56,A,C,D,X,K,z,p,e,k,q,hTA,hVC,hBD,hCdef,hDdef,hXdef,
    hA,hC,hD,hX,hK,hAne,hzdef,hpdef,hedef,hz,hp,he,hIword,hZword,hcut,hRows⟩ :=
    hSources.1
  have hAword : A=10::G := (List.cons.inj (hTA.symm.trans hTword)).2
  have hz1 : z=1 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry,hGr1,
      Nat.reduceAdd,Nat.reduceDiv] using hzdef
  have hSelected : p=0 ∧ k=9 ∧ q=12+e := by
    rcases hRows with h0 | h1
    · exact False.elim ((by decide : (0:Nat)≠1) (h0.1.symm.trans hz1))
    · exact ⟨h1.2.1,h1.2.2.1,h1.2.2.2.1⟩
  let N := aligned G 1 1
  have hCword : C=2::N := by
    simpa only [hAword,aligned_cons,hGr1,N,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hCdef
  have hN : bounded N := by
    intro x hx
    exact hC x (by rw [hCword]; exact List.mem_cons_of_mem 2 hx)
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hCr0 : exitCarry C.reverse 0=0 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using
      ffba_t9_late_small_reverse_scalar 2 _ (by decide) hNr
  have hDhead : D.headD 0=9 := by
    have hh := congrArg (fun P : List Nat => P.headD 0) hDdef
    unfold phase54ElevenFollowingResidual at hh
    rw [hz1,hCr0,hCword] at hh
    simpa only [digits,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hh
  have hDne : D≠[] := by
    intro hn
    have hbad : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hDhead
    exact (by decide : (0:Nat)≠9) hbad
  obtain ⟨d,D0,hDword0⟩ := List.exists_cons_of_ne_nil hDne
  have hd9 : d=9 := by simpa only [hDword0,List.headD_cons] using hDhead
  have hDword : D=9::D0 := by simpa only [hd9] using hDword0
  have hD0 : bounded D0 := by
    intro x hx
    exact hD x (by rw [hDword]; exact List.mem_cons_of_mem 9 hx)
  have hD0r : exitCarry D0.reverse 0≤1 := exit_bound D0.reverse 0 (by decide)
    (fun x hx => hD0 x (List.mem_reverse.mp hx))
  have hDr0 : exitCarry D.reverse 0=0 := hpdef.symm.trans hSelected.1
  have hD0r0 : exitCarry D0.reverse 0=0 :=
    ffba_t9_zero_nine_reverse_zero _ hD0r
      (by simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using hDr0)
  let X0 := aligned D0 1 0
  have hXword : X=9::X0 := by
    simpa only [hz1,hDword,aligned_cons,hD0r0,X0,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hXdef
  have hXne : X≠[] := by intro hn; rw [hXword] at hn; cases hn
  have hXhead : X.headD 0=9 := by simp only [hXword,List.headD_cons]
  have hX0 : bounded X0 := by
    intro x hx
    exact hX x (by rw [hXword]; exact List.mem_cons_of_mem 9 hx)
  have he0 : e=0 := by
    rcases ffba_t9_zero_bit_cases e he with he0 | he1
    · exact he0
    · have hq13 : q=13 := by
        simpa only [he1,Nat.reduceAdd] using hSelected.2.2
      have hCut1 : List.zipWith (·+·) (digits X 0++[8+exitCarry X 0])
          (0::(digits X.reverse 0).reverse)=K++[16] := by
        simpa only [hSelected.2.1,he1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hcut
      have hKne : K≠[] := by
        intro hn
        have hh := congrArg (fun P : List Nat => P.headD 0) hCut1
        have hbad : (9:Nat)=16 := by
          simpa only [hXword,hn,digits,List.nil_append,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
            Nat.reduceMod,Nat.add_zero] using hh
        exact (by decide : (9:Nat)≠16) hbad
      have hKhead : K.headD 0=9 := by
        have hh := ffba_seven_even_padded_head X K 0 0 0
          (8+exitCarry X 0) 16 hXne hKne hCut1
        simpa only [hXhead,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hh.symm
      have hZshape : Z=8::13::K := by simpa only [hq13] using hZword
      exact False.elim (phase58_thirteen_nine_suffix_impossible K Z W R Y
        hK hKne hKhead hZshape hW hR hSources.2.1 hSources.2.2.1
        hSources.2.2.2.1 hYdef hYport)
  have hXr0 : exitCarry X.reverse 0=0 := hedef.symm.trans he0
  have hX0r : exitCarry X0.reverse 0≤1 := exit_bound X0.reverse 0 (by decide)
    (fun x hx => hX0 x (List.mem_reverse.mp hx))
  have hX0r0 : exitCarry X0.reverse 0=0 :=
    ffba_t9_zero_nine_reverse_zero _ hX0r
      (by simpa only [hXword,List.reverse_cons,exit_append,exitCarry] using hXr0)
  have hq12 : q=12 := by simpa only [he0,Nat.add_zero] using hSelected.2.2
  have hCut0 : List.zipWith (·+·) (digits X 0++[8+exitCarry X 0])
      (9::(digits X.reverse 0).reverse)=K++[16] := by
    simpa only [hSelected.2.1,he0,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hcut
  have hKne : K≠[] := by
    intro hn
    have hh := congrArg (fun P : List Nat => P.headD 0) hCut0
    have hbad : (18:Nat)=16 := by
      simpa only [hXword,hn,digits,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hh
    exact (by decide : (18:Nat)≠16) hbad
  have hKhead : K.headD 0=18 := by
    have hh := ffba_seven_even_padded_head X K 0 0 9
      (8+exitCarry X 0) 16 hXne hKne hCut0
    simpa only [hXhead,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hh.symm
  have h54cut : phase54ElevenFollowingResidual 7 (2::N)=9::D0 := by
    simpa only [hz1,hCword,Nat.reduceAdd] using hDdef.symm.trans hDword
  exact ⟨N,D0,X0,K,
    by simpa only [hz1,hCword,Nat.reduceAdd] using hVC,
    by simpa only [hz1,hDword,Nat.reduceAdd] using hBD,
    rfl,rfl,hN,hD0,hX0,hK,hD0r0,hX0r0,h54cut,
    by simpa only [hq12] using hZword,hKne,hKhead,
    by simpa only [hXword] using hCut0⟩

private theorem phase54_seven_two_factor (N : List Nat)
    (hNr : exitCarry N.reverse 0≤1) :
    phase54ElevenFollowingResidual 7 (2::N)=
      9::List.zipWith (·+·) (digits N 0++[2+exitCarry N 0])
        ((2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse) := by
  have hCr : exitCarry (2::N).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      ffba_t9_late_small_reverse_scalar 2 _ (by decide) hNr
  unfold phase54ElevenFollowingResidual
  rw [hCr,ffba_seven_six_zero_reverse_digits_cons 2 N 0]
  rcases ffba_t9_zero_bit_cases _ hNr with hNr0 | hNr1
  · simp only [digits,exitCarry,hNr0,List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  · simp only [digits,exitCarry,hNr1,List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

private theorem middle_head_bounds (g u v n : Nat)
    (hg : g=11 ∨ g=12 ∨ g=16) (hu : u≤1) (hv : v≤1)
    (hn : n=(g+1)%10+(g+u)%10) :
    5≤n%10+2+(n+v)/10 ∧ n%10+2+(n+v)/10≤8 := by
  rcases hg with rfl | rfl | rfl <;> omega

private theorem small_aligned_large_scalar (d s : Nat)
    (hlo : 5≤d) (hhi : d≤8) (hs : s≤1) :
    10≤(d+1)%10+(d+s)%10 := by
  omega

/-- This uses both reverse-zero ports of the same phase54 suffix and
its true low-one/high-zero alignment, not an independent head assignment. -/
theorem ten_late_zero_middle_heads_impossible
    (G V B Z : List Nat) (hSources : TenLateZeroSources G V B Z)
    (hG : bounded G) (hHeads : G.headD 0=11 ∨ G.headD 0=12 ∨ G.headD 0=16) :
    False := by
  obtain ⟨N,D,X,K,hVword,hBword,hNdef,hXdef,hN,hD,hX,hK,
    hDr0,hXr0,h54,hZword,hKne,hKhead,h56⟩ := hSources
  have hGne : G≠[] := by
    intro hn
    have hh : (0:Nat)=11 ∨ (0:Nat)=12 ∨ (0:Nat)=16 := by
      simpa only [hn,List.headD_nil] using hHeads
    rcases hh with h11 | h12 | h16
    · exact (by decide : (0:Nat)≠11) h11
    · exact (by decide : (0:Nat)≠12) h12
    · exact (by decide : (0:Nat)≠16) h16
  obtain ⟨g,A,hGword⟩ := List.exists_cons_of_ne_nil hGne
  have hg : g=11 ∨ g=12 ∨ g=16 := by
    simpa only [hGword,List.headD_cons] using hHeads
  have hA : bounded A := by
    intro x hx
    exact hG x (by rw [hGword]; exact List.mem_cons_of_mem g hx)
  have hAr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  let n := (g+1)%10+(g+exitCarry A.reverse 1)%10
  let N0 := aligned A ((g+1)/10) 1
  have hNword : N=n::N0 := by
    simpa only [hGword,aligned_cons,n,N0] using hNdef
  have hN0 : bounded N0 := by
    intro x hx
    exact hN x (by rw [hNword]; exact List.mem_cons_of_mem n hx)
  have hN0r : exitCarry N0.reverse 0≤1 := exit_bound N0.reverse 0 (by decide)
    (fun x hx => hN0 x (List.mem_reverse.mp hx))
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hNquot : exitCarry N.reverse 0=(n+exitCarry N0.reverse 0)/10 := by
    simp only [hNword,List.reverse_cons,exit_append,exitCarry]
  have hfactor := phase54_seven_two_factor N hNr
  have hCut : List.zipWith (·+·) (digits N 0++[2+exitCarry N 0])
      ((2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)=D :=
    (List.cons.inj (hfactor.symm.trans h54)).2
  have hDhead : n%10+(2+exitCarry N.reverse 0)=D.headD 0 := by
    have hh := congrArg (fun P : List Nat => P.headD 0) hCut
    simpa only [hNword,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero] using hh
  have hBounds0 := middle_head_bounds g (exitCarry A.reverse 1)
    (exitCarry N0.reverse 0) n hg hAr hN0r rfl
  have hBounds : 5≤D.headD 0 ∧ D.headD 0≤8 := by
    have hh : n%10+2+(n+exitCarry N0.reverse 0)/10=D.headD 0 := by
      simpa only [hNquot,Nat.add_assoc] using hDhead
    simpa only [hh] using hBounds0
  have hDne : D≠[] := by
    intro hn
    have hbad : (5:Nat)≤0 := by simpa only [hn,List.headD_nil] using hBounds.1
    exact (by decide : ¬((5:Nat)≤0)) hbad
  have hDtail := ffba_seven_even_tail_bound D 0 hD (by decide)
  have hXhead := ffba_seven_even_aligned_head D X 1 0 hDne hXdef
  have hXlo : 10≤X.headD 0 := by
    simpa only [hXhead] using
      small_aligned_large_scalar (D.headD 0) (exitCarry D.tail.reverse 0)
        hBounds.1 hBounds.2 hDtail
  have hXne : X≠[] := by
    intro hn
    have hbad : (10:Nat)≤0 := by simpa only [hn,List.headD_nil] using hXlo
    exact (by decide : ¬((10:Nat)≤0)) hbad
  have hbad : (X.headD 0+exitCarry X.tail.reverse 0)/10=0 :=
    (ffba_seven_even_reverse_head X 0 hXne).symm.trans hXr0
  exact high_reverse_nonzero _ _ hXlo hbad

/-- Preserve the whole actual joined trace and the same complete late
producer before appending the new phase54/56 restrictions. -/
theorem eleven_one_nine_late_zero_sources
    (Q : Nat → List Nat) (hJoin : ElevenOneNineJoinedTrace Q) :
    ElevenOneNineJoinedTrace Q ∧
      ∃ V B : List Nat,
        ThirteenFiftyEightSources ((Q 53).tail.tail) V B (Q 57) (Q 58) (Q 59) ∧
        TenLateZeroSources ((Q 53).tail.tail.tail.tail) V B (Q 57) := by
  have hLate : ThirteenRawSources Q := hJoin.1.2.2.1
  have hUniform : FiftySixSixtyTrace Q := hLate.1.2.1
  have hRows : FiftySixSixtyHeadRows Q := hLate.1.2.2
  obtain ⟨E,D,C,F,H,h49,h50,h51,h52,h53,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hEf,hEr,hCf,hCr,hHf,hHr,
    hDE,hCD,hFC,hHF,h50full,h50cut,h52full,h52cut⟩ := hJoin.2.2
  obtain ⟨V,B,hFull⟩ := hLate.2.1
  have hTword : (Q 53).tail.tail=13::10::H := by simp only [h53,List.tail_cons]
  obtain ⟨hEdges,h56,h57,h58,h59,h60,h61,hMap56,h57f,h57r,h58def,hMap58,
    h59f,h59r,h60def,hMap60⟩ := hUniform
  have h60port : exitCarry (Q 60).tail.reverse 0=0 := by
    rcases hRows with h9 | h6 | h8
    · exact h9.2.2.2.2.2.2.2.2
    · exact h6.2.2.2.2.2.2.2
    · exact h8.2.2.2.2.2.2.2
  have hZero := thirteen_ten_late_zero_sources ((Q 53).tail.tail) V B
    (Q 57) (Q 58) (Q 59) (Q 60) H hFull hTword h58 h59 h60def h60port
  exact ⟨hJoin,V,B,hFull,by simpa only [h53,List.tail_cons] using hZero⟩

private theorem two_four_eleven_scalar (r : Nat) (hr : r≤1) :
    (2+0)%10+(2+r)%10=4+r ∧ 4+r≤8 ∧
      (4+r)%10+7=11+r ∧ (11+r=11 ∨ 11+r=12) := by
  rcases ffba_t9_zero_bit_cases r hr with rfl | rfl <;> decide

/-- The true phase50 and phase52 maps send source head10 with following
reverse-zero outlet1 to the same late following head11 or12. -/
theorem ten_source_reverse_one_late_middle
    (E D C F H : List Nat) (hE : bounded E) (hD : bounded D)
    (hC : bounded C) (hF : bounded F)
    (hEne : E≠[]) (hDne : D≠[]) (hCne : C≠[]) (hFne : F≠[]) (hHne : H≠[])
    (hEhead : E.headD 0=10) (hEtail : exitCarry E.tail.reverse 0=1)
    (hDdef : D=aligned E 1 0) (hFdef : F=aligned C 0 1)
    (h50 : ninePhase50Tail D=C++[16]) (h52 : ninePhase52Tail F=H++[10]) :
    H.headD 0=11 ∨ H.headD 0=12 := by
  have hDhead : D.headD 0=2 := by
    simpa only [hEhead,hEtail,Nat.reduceAdd,Nat.reduceMod] using
      ffba_seven_even_aligned_head E D 1 0 hEne hDdef
  have hDr : exitCarry D.reverse 0=0 :=
    (ffba_seven_even_reverse_head D 0 hDne).trans
      (ffba_t9_late_small_reverse_scalar _ _
        (by simpa only [hDhead] using (by decide : (2:Nat)≤8))
        (ffba_seven_even_tail_bound D 0 hD (by decide)))
  have hChead : C.headD 0=2 := by
    have hh := ffba_seven_even_padded_head D C 0 0 (exitCarry D.reverse 0)
      (8+exitCarry D 0) 16 hDne hCne h50
    simpa only [hDhead,hDr,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  have hCtail := ffba_seven_even_tail_bound C 1 hC (by decide)
  have hScalar := two_four_eleven_scalar _ hCtail
  have hFhead : F.headD 0=4+exitCarry C.tail.reverse 1 := by
    have hh := ffba_seven_even_aligned_head C F 0 1 hCne hFdef
    exact hh.trans (by simpa only [hChead] using hScalar.1)
  have hFsmall : F.headD 0≤8 := by simpa only [hFhead] using hScalar.2.1
  have hFr : exitCarry F.reverse 1=0 :=
    (ffba_seven_even_reverse_head F 1 hFne).trans
      (ffba_t9_late_small_reverse_scalar _ _ hFsmall
        (ffba_seven_even_tail_bound F 1 hF (by decide)))
  have hHhead : (4+exitCarry C.tail.reverse 1)%10+7=H.headD 0 := by
    simpa only [hFhead,hFr,Nat.add_zero,Nat.reduceAdd] using
      ffba_seven_even_padded_head F H 0 1 (7+exitCarry F.reverse 1)
        (4+exitCarry F 0) 10 hFne hHne h52
  have hSame : 11+exitCarry C.tail.reverse 1=H.headD 0 :=
    hScalar.2.2.1.symm.trans hHhead
  simpa only [hSame] using hScalar.2.2.2

theorem eleven_one_nine_late_following_ne_middle
    (Q : Nat → List Nat) (hJoin : ElevenOneNineJoinedTrace Q) :
    ElevenOneNineJoinedTrace Q ∧
      (Q 53).tail.tail.tail.tail.headD 0≠11 ∧
      (Q 53).tail.tail.tail.tail.headD 0≠12 ∧
      (Q 53).tail.tail.tail.tail.headD 0≠16 := by
  obtain ⟨V,B,hFull,hZero⟩ := (eleven_one_nine_late_zero_sources Q hJoin).2
  obtain ⟨E,D,C,F,H,h49,h50,h51,h52,h53,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hEf,hEr,hCf,hCr,hHf,hHr,
    hDE,hCD,hFC,hHF,h50full,h50cut,h52full,h52cut⟩ := hJoin.2.2
  have hG : bounded ((Q 53).tail.tail.tail.tail) := by
    simpa only [h53,List.tail_cons] using hH
  refine ⟨hJoin,?_,?_,?_⟩
  · intro h11
    exact ten_late_zero_middle_heads_impossible _ V B (Q 57) hZero hG (Or.inl h11)
  · intro h12
    exact ten_late_zero_middle_heads_impossible _ V B (Q 57) hZero hG
      (Or.inr (Or.inl h12))
  · intro h16
    exact ten_late_zero_middle_heads_impossible _ V B (Q 57) hZero hG
      (Or.inr (Or.inr h16))

/-- Actual Q49 fifth10 requires the reverse-zero inlet of its following
suffix. This is a necessary port, not a whole fifth10 exclusion. -/
theorem eleven_one_nine_fifth_ten_reverse_zero
    (Q : Nat → List Nat) (hJoin : ElevenOneNineJoinedTrace Q)
    (hTen : (Q 49).tail.tail.tail.tail.headD 0=10) :
    ElevenOneNineJoinedTrace Q ∧
      exitCarry (Q 49).tail.tail.tail.tail.tail.reverse 0=0 := by
  have hLate := eleven_one_nine_late_following_ne_middle Q hJoin
  obtain ⟨E,D,C,F,H,h49,h50,h51,h52,h53,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hEf,hEr,hCf,hCr,hHf,hHr,
    hDE,hCD,hFC,hHF,h50full,h50cut,h52full,h52cut⟩ := hJoin.2.2
  have hEhead : E.headD 0=10 := by simpa only [h49,List.tail_cons] using hTen
  have hEtail := ffba_seven_even_tail_bound E 0 hE (by decide)
  rcases ffba_t9_zero_bit_cases _ hEtail with h0 | h1
  · exact ⟨hJoin,by simpa only [h49,List.tail_cons] using h0⟩
  · have hHeads := ten_source_reverse_one_late_middle E D C F H
      hE hD hC hF hEne hDne hCne hFne hHne hEhead h1 hDdef hFdef h50cut h52cut
    rcases hHeads with h11 | h12
    · have hBad : (Q 53).tail.tail.tail.tail.headD 0=11 := by
        simpa only [h53,List.tail_cons] using h11
      exact False.elim (hLate.2.1 hBad)
    · have hBad : (Q 53).tail.tail.tail.tail.headD 0=12 := by
        simpa only [h53,List.tail_cons] using h12
      exact False.elim (hLate.2.2.1 hBad)

#print axioms phase58_thirteen_nine_suffix_impossible
#print axioms thirteen_ten_late_zero_sources
#print axioms ten_late_zero_middle_heads_impossible
#print axioms eleven_one_nine_late_zero_sources
#print axioms ten_source_reverse_one_late_middle
#print axioms eleven_one_nine_late_following_ne_middle
#print axioms eleven_one_nine_fifth_ten_reverse_zero
end PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
end UniformCapLeftTailDynamics
