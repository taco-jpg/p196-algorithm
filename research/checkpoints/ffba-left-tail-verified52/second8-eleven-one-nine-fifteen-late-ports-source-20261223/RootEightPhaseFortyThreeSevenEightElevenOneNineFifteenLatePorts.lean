import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing

/-! A necessary late reverse inlet for the same t9 words.
This source preserves the complete parent trace and makes no whole-t9
exclusion or compilation claim. -/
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
open PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts

macro "ffba_t9_late_small_reverse_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing.small_reverse_scalar))

macro "ffba_t9_late_large_reverse_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing.large_reverse_scalar))

macro "ffba_t9_late_seventeen_aligned_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing.seventeen_aligned_scalar))

macro "ffba_t9_late_seventeen_mod_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing.seventeen_mod_scalar))

macro "ffba_t9_late_seven_eight_ne_sixteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing.seven_eight_ne_sixteen))

theorem thirteen_ten_reverse_zero_phase56
    (T V B Z G : List Nat) (hSources : ThirteenFollowingSources T V B Z)
    (hTword : T=13::10::G) (hGr : exitCarry G.reverse 1=0) :
    ∃ H : List Nat, Z=8::13::H ∧ bounded H ∧ H≠[] ∧
      (H.headD 0=7 ∨ H.headD 0=8) := by
  obtain ⟨hVdef,h54,h56,A,C,D,X,H,z,p,e,k,q,hTA,hVC,hBD,hCdef,hDdef,hXdef,
    hA,hC,hD,hX,hH,hAne,hzdef,hpdef,hedef,hz,hp,he,hIword,hZword,hcut,hRows⟩ :=
    hSources
  have hAword : A=10::G := (List.cons.inj (hTA.symm.trans hTword)).2
  have hG : bounded G := by
    intro x hx
    exact hA x (by rw [hAword]; exact List.mem_cons_of_mem 10 hx)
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
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hCr0 : exitCarry C.reverse 0=0 := by
    have hh : (1+exitCarry N.reverse 0)/10=0 :=
      ffba_t9_late_small_reverse_scalar 1 _ (by decide) hNr
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hh
  have hDhead : D.headD 0=8 := by
    have hh := congrArg (fun P : List Nat => P.headD 0) hDdef
    unfold phase54ElevenFollowingResidual at hh
    rw [hz1,hCr0,hCword] at hh
    simpa only [digits,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hh
  have hDne : D≠[] := by
    intro hn
    have hbad : (0:Nat)=8 := by simpa only [hn,List.headD_nil] using hDhead
    exact (by decide : (0:Nat)≠8) hbad
  obtain ⟨d,D0,hDword0⟩ := List.exists_cons_of_ne_nil hDne
  have hd8 : d=8 := by simpa only [hDword0,List.headD_cons] using hDhead
  have hDword : D=8::D0 := by simpa only [hd8] using hDword0
  have hD0 : bounded D0 := by
    intro x hx
    exact hD x (by rw [hDword]; exact List.mem_cons_of_mem 8 hx)
  have hD0r : exitCarry D0.reverse 0≤1 := exit_bound D0.reverse 0 (by decide)
    (fun x hx => hD0 x (List.mem_reverse.mp hx))
  let x := 9+(8+exitCarry D0.reverse 0)%10
  have hXword : X=x::aligned D0 0 0 := by
    simpa only [hz1,hDword,aligned_cons,x,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hXdef
  have hXrange : 17≤x ∧ x≤18 := ffba_t9_late_seventeen_aligned_scalar _ hD0r
  have hXne : X≠[] := by intro hn; rw [hXword] at hn; cases hn
  have hXhead : X.headD 0=x := by simp only [hXword,List.headD_cons]
  have hXr : exitCarry X.reverse 0=1 :=
    (ffba_seven_even_reverse_head X 0 hXne).trans
      (ffba_t9_late_large_reverse_scalar _ _
        (by simpa only [hXhead] using Nat.le_trans (by decide : (10:Nat)≤17) hXrange.1)
        (by simpa only [hXhead] using hXrange.2)
        (ffba_seven_even_tail_bound X 0 hX (by decide)))
  have he1 : e=1 := hedef.trans hXr
  have hq13 : q=13 := by simpa only [he1,Nat.reduceAdd] using hSelected.2.2
  have hCut : List.zipWith (·+·) (digits X 0++[8+exitCarry X 0])
      (0::(digits X.reverse 0).reverse)=H++[16] := by
    simpa only [hSelected.2.1,he1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hcut
  have hxmod : x%10=7 ∨ x%10=8 := ffba_t9_late_seventeen_mod_scalar _ hXrange.1 hXrange.2
  have hHne : H≠[] := by
    intro hn
    have hh := congrArg (fun P : List Nat => P.headD 0) hCut
    have hbad : x%10=16 := by
      simpa only [hXword,hn,digits,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
    exact ffba_t9_late_seven_eight_ne_sixteen _ hxmod hbad
  have hHhead : x%10=H.headD 0 := by
    simpa only [hXhead,Nat.add_zero] using
      ffba_seven_even_padded_head X H 0 0 0 (8+exitCarry X 0) 16 hXne hHne hCut
  exact ⟨H,by simpa only [hq13] using hZword,hH,hHne,
    by simpa only [hHhead] using hxmod⟩


private theorem bit_nonzero_one (r : Nat) (hr : r≤1) (hne : r≠0) : r=1 := by
  omega

/-- The complete retained late maps force the same G reverse-one outlet1,
without a premise on G's head or length. -/
theorem thirteen_ten_following_reverse_one
    (T V B Z W R Y G : List Nat)
    (hSources : ThirteenFiftyEightSources T V B Z W R)
    (hTword : T=13::10::G) (hW : bounded W) (hR : bounded R)
    (hYdef : Y=aligned R 0 1) (hYport : exitCarry Y.tail.reverse 0=0) :
    exitCarry G.reverse 1=1 := by
  have hFollowing := hSources.1
  obtain ⟨hVdef,h54,h56,A,C,D,X,H,z,p,e,k,q,hTA,hVC,hBD,hCdef,hDdef,hXdef,
    hA,hC,hD,hX,hH,hAne,hzdef,hpdef,hedef,hz,hp,he,hIword,hZword,hcut,hRows⟩ :=
    hFollowing
  have hAword : A=10::G := (List.cons.inj (hTA.symm.trans hTword)).2
  have hG : bounded G := by
    intro x hx
    exact hA x (by rw [hAword]; exact List.mem_cons_of_mem 10 hx)
  have hGrBound : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  apply bit_nonzero_one _ hGrBound
  intro hGr0
  obtain ⟨K,hZK,hK,hKne,hKhead⟩ :=
    thirteen_ten_reverse_zero_phase56 T V B Z G hSources.1 hTword hGr0
  exact phase58_thirteen_small_suffix_impossible K Z W R Y hK hKne hKhead
    hZK hW hR hSources.2.1 hSources.2.2.1 hSources.2.2.2.1 hYdef hYport

/-- Retain the whole actual joined trace before appending the new same-Q53
suffix port. -/
theorem eleven_one_nine_late_reverse_one
    (Q : Nat → List Nat) (hJoin : ElevenOneNineJoinedTrace Q) :
    ElevenOneNineJoinedTrace Q ∧
      exitCarry (Q 53).tail.tail.tail.tail.reverse 1=1 := by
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
  have hHreverse := thirteen_ten_following_reverse_one ((Q 53).tail.tail) V B
    (Q 57) (Q 58) (Q 59) (Q 60) H hFull hTword h58 h59 h60def h60port
  exact ⟨hJoin,by simpa only [h53,List.tail_cons] using hHreverse⟩

#print axioms thirteen_ten_reverse_zero_phase56
#print axioms thirteen_ten_following_reverse_one
#print axioms eleven_one_nine_late_reverse_one
end PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts
end UniformCapLeftTailDynamics
