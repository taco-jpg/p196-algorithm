import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources

/-! A generic SAME-word phase49 carry gate.
Only the genuine Leading, ThreeSixty and FiftySixSixty histories are used.
The actual fourth-nine / reverse-zero condition forces phase53 third16
and the SAME phase57 carry contradiction. No earlier beta, phase45 second
coefficient, or uncompiled predecessor is assumed. The complete proof
bodies are factored from B537 packets7f1facb/62da760; physical cuts remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyThreeSevenEightLeadingSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeThreeSixtySources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeThirdTwelveFourthNineZeroExclusion

private theorem head_word (W : List Nat) (n : Nat)
    (hn : n≠0) (hHead : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil =>
      simp only [List.headD_nil] at hHead
      exact False.elim (hn hHead.symm)
  | cons x X =>
      have hx : x=n := by simpa only [List.headD_cons] using hHead
      simpa only [hx,List.tail_cons]

structure NineZeroLeadingData
    (Q : Nat → List Nat) (N : List Nat) : Prop where
  leading : SevenEightLeadingTrace Q
  word49 : Q 49=[7,8,12]++N
  canonical_source : N=(Q 49).drop 3
  word50 : Q 50=[15,17,4,9]++(Q 50).drop 4
  word51 : Q 51=
    [7,14,12,13+exitCarry ((Q 50).drop 3).reverse 0]++(Q 51).drop 4
  word52 : Q 52=[15,9,6]++(Q 52).drop 3
  word53 : Q 53=[9,5,16]++(Q 53).drop 3
  phase53_third : (Q 53).tail.tail.headD 0=16
  image50_bit : exitCarry ((Q 50).drop 3).reverse 0≤1
  following51_nonempty : (Q 51).drop 3≠[]
  following51_head : ((Q 51).drop 3).headD 0=
    13+exitCarry ((Q 50).drop 3).reverse 0
  following51_reverse : exitCarry ((Q 51).drop 3).reverse 1=1
  following51_lower : 13≤((Q 51).drop 3).headD 0
  following51_upper : ((Q 51).drop 3).headD 0≤14
  image50_word : (Q 50).drop 3=aligned N 1 0
  image50_tail_word : aligned N 1 0=9::aligned N.tail 1 0
  phase50 : paddedScan ((Q 50).drop 3) 0 0
    (4+exitCarry ((Q 50).drop 3).reverse 0) 8=(Q 51).drop 3++[16]
  phase50_residual : paddedScan (aligned N.tail 1 0) 0 0
    ((9+exitCarry (aligned N.tail 1 0).reverse 0)%10) 8=
      (Q 51).drop 4++[16]
  following51_state : Terminal16State ((Q 51).drop 3++[16,16]) 4
  phase52 : paddedScan ((Q 52).drop 2) 1 1 9 4=(Q 53).drop 2++[10]

theorem third_twelve_fourth_nine_zero_data
    (Q : Nat → List Nat) (N : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hWord49 : Q 49=[7,8,12]++N)
    (hNhead : N.headD 0=9)
    (hNreverse : exitCarry N.reverse 0=0) :
    NineZeroLeadingData Q N := by
  have hKeep := hLeading
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hLeading
  have hr12 : r=12 := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.headD 0)
      (h49.symm.trans hWord49)
    simpa only [List.tail_cons,List.headD_cons,List.cons_append,
      List.nil_append] using hh
  have hTN : T=N := by
    have hh := congrArg (List.drop 3) (h49.symm.trans hWord49)
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh
  have hTr : exitCarry T.reverse 0=0 := by
    simpa only [hTN] using hNreverse
  have hx4 : x=4 := by
    simpa only [hr12,hTr,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hx
  have hU12 : U.headD 0=12 := by
    simpa only [hx4,Nat.reduceAdd] using hUhead
  have hNword : N=9::N.tail := head_word N 9 (by decide) hNhead
  have hNtailZero : exitCarry N.tail.reverse 0=0 := by
    have hh := hNreverse
    rw [hNword,List.reverse_cons,exit_append] at hh
    change (9+exitCarry N.tail.reverse 0)/10=0 at hh
    omega
  let G := aligned N.tail 1 0
  have hAligned : aligned N 1 0=9::G := by
    have hh := aligned_cons 9 N.tail 1 0
    have hStep : aligned (9::N.tail) 1 0=9::G := by
      simpa only [hNtailZero,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,G] using hh
    exact (congrArg (fun W : List Nat => aligned W 1 0) hNword).trans hStep
  have hBword : B=9::G := by
    exact hBdef.trans ((congrArg (fun W : List Nat => aligned W 1 0) hTN).trans hAligned)
  let q := exitCarry B.reverse 0
  have hq : q≤1 := exit_bound B.reverse 0 (by decide)
    (fun e he => hB e (List.mem_reverse.mp he))
  have hEr4 : exitCarry (4::B).reverse 0=0 := by
    simpa only [hx4] using hEr
  have hInner : eightPhase50Inner (4::B)=
      12::paddedScan B 0 0 (4+q) 8 := by
    change paddedScan (4::B) 1 0
      (7+exitCarry (4::B).reverse 0) 8=12::paddedScan B 0 0 (4+q) 8
    rw [hEr4,padded_scan_cons]
    change 12::paddedScan B 0 0 ((4+q)%10) 8=
      12::paddedScan B 0 0 (4+q) 8
    rw [Nat.mod_eq_of_lt (show 4+q<10 by omega)]
  obtain ⟨u,A,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hu12 : u=12 := by
    simpa only [hUword,List.headD_cons] using hU12
  subst u
  have hInnerMap :
      12::paddedScan B 0 0 (4+q) 8=12::(A++[16]) := by
    simpa only [hx4,hUword,hInner,List.cons_append] using hCut50
  have hCut : paddedScan B 0 0 (4+q) 8=A++[16] :=
    (List.cons.inj hInnerMap).2
  have hAne : A≠[] := by
    intro hNil
    have hh := congrArg List.length hCut
    simp only [padded_scan_length,hBword,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hA : bounded A := fun e he => hU e
    (by rw [hUword]; exact List.mem_cons_of_mem 12 he)
  obtain ⟨a,E,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hE : bounded E := fun e he => hA e
    (by rw [hAword]; exact List.mem_cons_of_mem a he)
  have ha : a=13+q := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut
    rw [hBword,padded_scan_cons] at hh
    simp only [hAword,List.cons_append,List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  have hEbit : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun e he => hE e (List.mem_reverse.mp he))
  have hAr : exitCarry A.reverse 1=1 := by
    simp only [hAword,List.reverse_cons,exit_append,exitCarry]
    change (a+exitCarry E.reverse 1)/10=1
    omega
  have hUrTail : exitCarry U.tail.reverse 1=1 := by
    simpa only [hUword,List.tail_cons] using hAr
  have hSelected : F.headD 0=6 ∧ V.headD 0=16 := by
    have hh : EightLeadingRows 12 0 4 12 1 (F.headD 0) (V.headD 0)
        (exitCarry F.tail.reverse 1) := by
      simpa only [hr12,hTr,hx4,hU12,hUrTail] using hRows
    rcases hh with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 <;> omega
  obtain ⟨f,F0,hFword⟩ := List.exists_cons_of_ne_nil hFne
  have hf6 : f=6 := by
    simpa only [hFword,List.headD_cons] using hSelected.1
  subst f
  obtain ⟨v,V0,hVword⟩ := List.exists_cons_of_ne_nil hVne
  have hv16 : v=16 := by
    simpa only [hVword,List.headD_cons] using hSelected.2
  subst v
  have hNcan : N=(Q 49).drop 3 := by
    have hh := congrArg (List.drop 3) hWord49
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh.symm
  have hBcan : B=(Q 50).drop 3 := by
    have hh := congrArg (List.drop 3) h50
    simpa only [List.drop_succ_cons,List.drop_zero] using hh.symm
  have hGcan : G=(Q 50).drop 4 := by
    have hh := congrArg (List.drop 4) h50
    simpa only [hBword,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hAcan : A=(Q 51).drop 3 := by
    have hh := congrArg (List.drop 3) h51
    simpa only [hUword,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hEcan : E=(Q 51).drop 4 := by
    have hh := congrArg (List.drop 4) h51
    simpa only [hUword,hAword,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hFcan : F=(Q 52).drop 2 := by
    have hh := congrArg (List.drop 2) h52
    simpa only [List.drop_succ_cons,List.drop_zero] using hh.symm
  have hVcan : V=(Q 53).drop 2 := by
    have hh := congrArg (List.drop 2) h53
    simpa only [List.drop_succ_cons,List.drop_zero] using hh.symm
  have hFtail : F0=(Q 52).drop 3 := by
    have hh := congrArg (List.drop 3) h52
    simpa only [hFword,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hVtail : V0=(Q 53).drop 3 := by
    have hh := congrArg (List.drop 3) h53
    simpa only [hVword,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hResidual : paddedScan G 0 0
      ((9+exitCarry G.reverse 0)%10) 8=E++[16] := by
    have hh := congrArg List.tail hCut
    rw [hBword,padded_scan_cons] at hh
    simpa only [hAword,List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv] using hh
  have hState : Terminal16State (A++[16,16]) 4 := by
    have hh := padded_terminal16_state B (A++[16]) 0 0 (4+q) 8 4
      hB (by decide) (by decide) (by decide)
      (by change 4+q+0=4+q; omega) hCut.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFull52 : paddedScan F 1 1 9 4=V++[10] := hCut52
  refine
    { leading := hKeep
      word49 := hWord49
      canonical_source := hNcan
      word50 := ?_
      word51 := ?_
      word52 := ?_
      word53 := ?_
      phase53_third := ?_
      image50_bit := ?_
      following51_nonempty := ?_
      following51_head := ?_
      following51_reverse := ?_
      following51_lower := ?_
      following51_upper := ?_
      image50_word := ?_
      image50_tail_word := hAligned
      phase50 := ?_
      phase50_residual := ?_
      following51_state := ?_
      phase52 := ?_ }
  · simpa only [hx4,hBword,hGcan,List.cons_append,List.nil_append] using h50
  · simpa only [hUword,hAword,ha,q,hBcan,hEcan,List.cons_append,
      List.nil_append] using h51
  · simpa only [hFword,hFtail,List.cons_append,List.nil_append] using h52
  · simpa only [hVword,hVtail,List.cons_append,List.nil_append] using h53
  · simpa only [h53,List.tail_cons] using hSelected.2
  · simpa only [q,hBcan] using hq
  · simpa only [hAcan] using hAne
  · have hh : A.headD 0=13+q := by simpa only [hAword,List.headD_cons] using ha
    simpa only [hAcan,q,hBcan] using hh
  · simpa only [hAcan] using hAr
  · have hh : 13≤A.headD 0 := by rw [hAword]; simp only [List.headD_cons]; omega
    simpa only [hAcan] using hh
  · have hh : A.headD 0≤14 := by rw [hAword]; simp only [List.headD_cons]; omega
    simpa only [hAcan] using hh
  · simpa only [hBcan,hTN] using hBdef
  · simpa only [q,hBcan,hAcan] using hCut
  · simpa only [G,hEcan] using hResidual
  · simpa only [hAcan] using hState
  · simpa only [hFcan,hVcan] using hFull52

private theorem state_four_phase52_following_positive
    (A C : List Nat) (q : Nat)
    (hA : bounded A) (hC : bounded C) (hq : q≤1)
    (hAword : A=(13+q)::A.tail)
    (hState : Terminal16State (A++[16,16]) 4)
    (hImage : bounded (aligned A 1 1))
    (hMap : paddedScan (aligned A 1 1) 0 1
      (6+exitCarry (aligned A 1 1).reverse 1) 4=C++[10]) :
    C≠[] ∧ 13≤C.headD 0 ∧ C.headD 0≤16 ∧ exitCarry C.reverse 1=1 := by
  let E := A.tail
  have hE : bounded E := fun x hx => hA x (List.mem_of_mem_tail hx)
  let beta := exitCarry E.reverse 1
  have hBeta : beta≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hExcess : q=1 → beta=0 := by
    intro hOne
    by_cases hZero : beta=0
    · exact hZero
    · have hPositive : beta=1 := by omega
      have hTail : bounded (E++[16,16]) := by
        intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact hE x hx
        · rcases List.mem_cons.mp hx with rfl|hx
          · decide
          · rcases List.mem_cons.mp hx with rfl|hx
            · decide
            · cases hx
      have hLiteral : exitCarry (E++[16,16]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,beta] using hPositive
      have hLiteralState : Terminal16State ((4+10)::(E++[16,16])) 4 := by
        have hh := congrArg (fun W : List Nat => W++[16,16]) hAword
        have hWord : A++[16,16]=14::(E++[16,16]) := by
          simpa only [hOne,E,List.cons_append,Nat.reduceAdd] using hh
        simpa only [hWord,Nat.reduceAdd] using hState
      exact False.elim
        (terminal16_excess_reverse_impossible (E++[16,16]) 4
          hLiteralState hTail hLiteral)
  let g := (13+q+1)%10+(13+q+beta)%10
  let H := aligned E 1 1
  have hCoeff : g=7+2*q+beta := by
    dsimp only [g]
    omega
  have hGlo : 7≤g := by omega
  have hGhi : g≤9 := by
    by_cases hZero : q=0
    · omega
    · have hOne : q=1 := by omega
      have hb := hExcess hOne
      omega
  have hQuot : (13+q+1)/10=1 := by omega
  have hImageWord : aligned A 1 1=g::H := by
    have hh := aligned_cons (13+q) E 1 1
    have hStep : aligned ((13+q)::E) 1 1=g::H := by
      simpa only [g,H,beta,hQuot] using hh
    exact (congrArg (fun W : List Nat => aligned W 1 1) hAword).trans hStep
  let w := exitCarry (aligned A 1 1).reverse 1
  have hw : w≤1 := exit_bound (aligned A 1 1).reverse 1 (by decide)
    (fun x hx => hImage x (List.mem_reverse.mp hx))
  have hMapW : paddedScan (aligned A 1 1) 0 1 (6+w) 4=C++[10] := hMap
  have hCne : C≠[] := by
    intro hNil
    have hh := congrArg List.length hMapW
    rw [hImageWord] at hh
    simp only [padded_scan_length,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨c,D,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hD : bounded D := fun x hx => hC x
    (by rw [hCword]; exact List.mem_cons_of_mem c hx)
  have hFirst : c=g+6+w := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMapW
    rw [hImageWord,padded_scan_cons] at hh
    simp only [hCword,List.cons_append,List.headD_cons,Nat.add_zero] at hh
    change g%10+(6+w)=c at hh
    have hm : g%10=g := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hh
    omega
  have hcLo : 13≤c := by omega
  have hcHi : c≤16 := by omega
  have hDb : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hCr : exitCarry C.reverse 1=1 := by
    simp only [hCword,List.reverse_cons,exit_append,exitCarry]
    change (c+exitCarry D.reverse 1)/10=1
    omega
  exact ⟨hCne,
    by simpa only [hCword,List.headD_cons] using hcLo,
    by simpa only [hCword,List.headD_cons] using hcHi,hCr⟩

private theorem sixteen_positive_phase56_impossible
    (Q : Nat → List Nat) (C : List Nat)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (hWhole53 : Q 53=9::5::16::C)
    (hC : bounded C) (hCr : exitCarry C.reverse 1=1) : False := by
  obtain ⟨z,s,t,q,a,d,R,X,J,Y,S,T,V,B,h49,h50,h51,h52,h53,
    hSdef,h54,h55,h56word,hR,hX,hJ,hY,hS,hT,hTne,hV,hB,hBne,
    ht,hq,hSr,hTf,hBf,hVdef,ha,hd,hMap54,hBV,hMap50,hMap52,
    hRows,h52Rows,h50Rows⟩ := hSixty
  have hSword : S=5::16::C :=
    (List.cons.inj (h53.symm.trans hWhole53)).2
  have hST : s::T=5::16::C := hSdef.symm.trans hSword
  have hs5 : s=5 := (List.cons.inj hST).1
  have hTword : T=16::C := (List.cons.inj hST).2
  have hValues : t=1 ∧ q=0 ∧ a=11 ∧ d=3 := by
    rcases hRows with h0|h1|h2|h3 <;> omega
  have ha11 : a=11 := hValues.2.2.1
  have hd3 : d=3 := hValues.2.2.2
  let G := aligned C 1 1
  have hVword : V=13::G := by
    have hStep : aligned (16::C) 0 1=13::G := by
      simpa only [hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,G]
        using aligned_cons 16 C 0 1
    exact hVdef.trans
      ((congrArg (fun W : List Nat => aligned W 0 1) hTword).trans hStep)
  have hG : bounded G := fun x hx => hV x
    (by rw [hVword]; exact List.mem_cons_of_mem 13 hx)
  have hGb : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hVr : exitCarry V.reverse 0=1 := by
    simp only [hVword,List.reverse_cons,exit_append,exitCarry]
    change (13+exitCarry G.reverse 0)/10=1
    omega
  have hWholeR : exitCarry (11::V).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hVr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hInner54 : phase54Prefix (11::V)=
      11::paddedScan V 1 0 2 2 := by
    change paddedScan (11::V) 1 0
      (8+exitCarry (11::V).reverse 0) 2=11::paddedScan V 1 0 2 2
    rw [hWholeR,padded_scan_cons]
    simp only [hVr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCut54 : paddedScan V 1 0 2 2=B := by
    have hh := hMap54
    rw [ha11,hInner54] at hh
    exact (List.cons.inj hh).2
  obtain ⟨b,D,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hb6 : b=6 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut54
    rw [hVword,padded_scan_cons] at hh
    simp only [hBword,List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  subst b
  have hD : bounded D := fun x hx => hB x
    (by rw [hBword]; exact List.mem_cons_of_mem 6 hx)
  let c := exitCarry D.reverse 0
  have hc : c≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let W := aligned B 1 0
  let H := aligned D 0 0
  have hCoeff : (6+1)%10+(6+c)%10=13+c := by omega
  have hWword : W=(13+c)::H := by
    have hStep : aligned (6::D) 1 0=(13+c)::H := by
      rw [aligned_cons]
      change ((6+1)%10+(6+c)%10)::H=(13+c)::H
      rw [hCoeff]
    exact (congrArg (fun E : List Nat => aligned E 1 0) hBword).trans hStep
  have hQ56 : Q 56=3::W := by
    simpa only [W,hd3] using h56word
  obtain ⟨hEdges,h56Bound,h57Bound,h58Bound,h59Bound,h60Bound,h61Bound,
    hMap56,h57Forward,h57Reverse,h58word,hMap58,h59Forward,h59Reverse,
    h60word,hMap60⟩ := hLater
  have hW : bounded W := fun x hx => h56Bound x
    (by rw [hQ56]; exact List.mem_cons_of_mem 3 hx)
  have hH : bounded H := fun x hx => hW x
    (by rw [hWword]; exact List.mem_cons_of_mem (13+c) hx)
  have hHb : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hWr : exitCarry W.reverse 0=1 := by
    simp only [hWword,List.reverse_cons,exit_append,exitCarry]
    change (13+c+exitCarry H.reverse 0)/10=1
    omega
  have h56r : exitCarry (3::W).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hWr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hInner56 : phase56Prefix (3::W)=
      8::paddedScan W 0 0 4 8 := by
    change paddedScan (3::W) 1 0
      (4+exitCarry (3::W).reverse 0) 8=8::paddedScan W 0 0 4 8
    rw [h56r,padded_scan_cons]
    simp only [hWr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hHead56 : (Q 56).headD 0=3 := by
    simp only [hQ56,List.headD_cons]
  have hRequired :
      (Q 57).headD 0=8 ∧ exitCarry (Q 57).tail.reverse 1=1 := by
    rcases hHeads with h0|h1|h2 <;> omega
  have h57ne : Q 57≠[] := by
    intro hNil
    have hh := hRequired.1
    simp only [hNil,List.headD_nil] at hh
    omega
  obtain ⟨u,E,h57word⟩ := List.exists_cons_of_ne_nil h57ne
  have hu8 : u=8 := by
    simpa only [h57word,List.headD_cons] using hRequired.1
  subst u
  have hCut56 : paddedScan W 0 0 4 8=E++[16] := by
    have hh := hMap56
    rw [hQ56,hInner56,h57word,List.cons_append] at hh
    exact (List.cons.inj hh).2
  have hE : bounded E := fun x hx => h57Bound x
    (by rw [h57word]; exact List.mem_cons_of_mem 8 hx)
  have hEne : E≠[] := by
    intro hNil
    have hh := congrArg List.length hCut56
    rw [hWword] at hh
    simp only [padded_scan_length,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨e,F,hEword⟩ := List.exists_cons_of_ne_nil hEne
  have hF : bounded F := fun x hx => hE x
    (by rw [hEword]; exact List.mem_cons_of_mem e hx)
  have he : e=7+c := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut56
    rw [hWword,padded_scan_cons] at hh
    simp only [hEword,List.cons_append,List.headD_cons,Nat.add_zero] at hh
    omega
  have hFb : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hEr : exitCarry E.reverse 1=0 := by
    simp only [hEword,List.reverse_cons,exit_append,exitCarry]
    change (e+exitCarry F.reverse 1)/10=0
    omega
  have hErOne : exitCarry E.reverse 1=1 := by
    simpa only [h57word,List.tail_cons] using hRequired.2
  omega

private theorem leading_data_sixty_impossible
    (Q : Nat → List Nat) (N : List Nat)
    (hData : NineZeroLeadingData Q N)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q) : False := by
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hData.leading
  let A := (Q 51).drop 3
  let E := (Q 51).drop 4
  let C := (Q 53).drop 3
  let q := exitCarry ((Q 50).drop 3).reverse 0
  have hAword : A=(13+q)::E := by
    have hh := congrArg (List.drop 3) hData.word51
    change A=(13+q)::E at hh
    exact hh
  have hAtail : A=(13+q)::A.tail := by
    have hh := congrArg List.tail hAword
    have ht : A.tail=E := by simpa only [List.tail_cons] using hh
    simpa only [ht] using hAword
  have hUA : U=12::A := by
    have hh := congrArg (List.drop 2) (h51.symm.trans hData.word51)
    change U=12::(13+q)::E at hh
    exact hh.trans (congrArg (fun W : List Nat => 12::W) hAword.symm)
  have hVC : V=16::C := by
    have hh := congrArg (List.drop 2) (h53.symm.trans hData.word53)
    change V=16::C at hh
    exact hh
  have hA : bounded A := fun y hy => hU y
    (by rw [hUA]; exact List.mem_cons_of_mem 12 hy)
  have hC : bounded C := fun y hy => hV y
    (by rw [hVC]; exact List.mem_cons_of_mem 16 hy)
  have hAr : exitCarry A.reverse 1=1 := hData.following51_reverse
  let G := aligned A 1 1
  have hFword : F=6::G := by
    have hStep : aligned (12::A) 1 1=6::G := by
      simpa only [hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,G]
        using aligned_cons 12 A 1 1
    exact hFdef.trans
      ((congrArg (fun W : List Nat => aligned W 1 1) hUA).trans hStep)
  have hG : bounded G := fun y hy => hF y
    (by rw [hFword]; exact List.mem_cons_of_mem 6 hy)
  let w := exitCarry G.reverse 1
  have hw : w≤1 := exit_bound G.reverse 1 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hTail52 : paddedScan G 0 1 (6+w) 4=C++[10] := by
    have hh : paddedScan F 1 1 9 4=V++[10] := hCut52
    rw [hFword,padded_scan_cons,hVC,List.cons_append] at hh
    change 16::paddedScan G 0 1 ((6+w)%10) 4=16::(C++[10]) at hh
    have hMod : (6+w)%10=6+w := Nat.mod_eq_of_lt (by omega)
    rw [hMod] at hh
    exact (List.cons.inj hh).2
  have hPositive := state_four_phase52_following_positive A C q hA hC
    hData.image50_bit hAtail hData.following51_state hG hTail52
  have hWhole53 : Q 53=9::5::16::C := by
    simpa only [C,List.cons_append,List.nil_append] using hData.word53
  exact sixteen_positive_phase56_impossible Q C
    hSixty hLater hHeads hWhole53 hC hPositive.2.2.2


theorem third_twelve_fourth_nine_reverse_zero_impossible
    (Q : Nat → List Nat) (N : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (hWord49 : Q 49=[7,8,12]++N)
    (hNhead : N.headD 0=9)
    (hNreverse : exitCarry N.reverse 0=0) : False := by
  exact leading_data_sixty_impossible Q N
    (third_twelve_fourth_nine_zero_data Q N hLeading hWord49 hNhead hNreverse)
    hSixty hLater hHeads

theorem third_twelve_fourth_nine_reverse_one
    (Q : Nat → List Nat) (N : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (hWord49 : Q 49=[7,8,12]++N)
    (hNhead : N.headD 0=9) : exitCarry N.reverse 0=1 := by
  have hN : bounded N := by
    obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,hT,hRest⟩ :=
      hLeading
    have hTN : T=N := by
      have hh := congrArg (List.drop 3) (h49.symm.trans hWord49)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using hh
    simpa only [hTN] using hT
  have hb : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  by_cases hz : exitCarry N.reverse 0=0
  · exact False.elim (third_twelve_fourth_nine_reverse_zero_impossible
      Q N hLeading hSixty hLater hHeads hWord49 hNhead hz)
  · omega


theorem third_twelve_fourth_ge_nine_reverse_one
    (Q : Nat → List Nat) (N : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (hWord49 : Q 49=[7,8,12]++N)
    (hLower : 9≤N.headD 0) : exitCarry N.reverse 0=1 := by
  by_cases hNine : N.headD 0=9
  · exact third_twelve_fourth_nine_reverse_one
      Q N hLeading hSixty hLater hHeads hWord49 hNine
  · have hN : bounded N := by
      obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,hT,hRest⟩ :=
        hLeading
      have hTN : T=N := by
        have hh := congrArg (List.drop 3) (h49.symm.trans hWord49)
        simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
          List.drop_zero] using hh
      simpa only [hTN] using hT
    have hNe : N≠[] := by
      intro hNil
      simp only [hNil,List.headD_nil] at hLower
      omega
    obtain ⟨n,R,hNword⟩ := List.exists_cons_of_ne_nil hNe
    have hn10 : 10≤n := by
      have hl : 9≤n := by simpa only [hNword,List.headD_cons] using hLower
      have he : n≠9 := by simpa only [hNword,List.headD_cons] using hNine
      omega
    have hn18 : n≤18 := hN n
      (by rw [hNword]; exact List.mem_cons.mpr (Or.inl rfl))
    have hR : bounded R := fun x hx => hN x
      (by rw [hNword]; exact List.mem_cons_of_mem n hx)
    have hr : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    simp only [hNword,List.reverse_cons,exit_append,exitCarry]
    change (n+exitCarry R.reverse 0)/10=1
    omega

theorem phase53_third_seventeen_or_eighteen_of_fourth_ge_nine
    (Q : Nat → List Nat) (N : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (hWord49 : Q 49=[7,8,12]++N)
    (hLower : 9≤N.headD 0) :
    (Q 53).tail.tail.headD 0=17 ∨ (Q 53).tail.tail.headD 0=18 := by
  have hPositive := third_twelve_fourth_ge_nine_reverse_one
    Q N hLeading hSixty hLater hHeads hWord49 hLower
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hLeading
  have hr12 : r=12 := by
    have hh := congrArg (fun X : List Nat => X.tail.tail.headD 0)
      (h49.symm.trans hWord49)
    simpa only [List.tail_cons,List.headD_cons,List.cons_append,List.nil_append] using hh
  have hTN : T=N := by
    have hh := congrArg (List.drop 3) (h49.symm.trans hWord49)
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh
  have hTr : exitCarry T.reverse 0=1 := by
    simpa only [hTN] using hPositive
  have hSelected : V.headD 0=17 ∨ V.headD 0=18 := by
    rcases hRows with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9 <;> omega
  simpa only [h53,List.tail_cons] using hSelected

end PhaseFortyThreeThirdTwelveFourthNineZeroExclusion
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeThirdTwelveFourthNineZeroExclusion.third_twelve_fourth_nine_zero_data
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeThirdTwelveFourthNineZeroExclusion.third_twelve_fourth_nine_reverse_zero_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeThirdTwelveFourthNineZeroExclusion.third_twelve_fourth_nine_reverse_one
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeThirdTwelveFourthNineZeroExclusion.third_twelve_fourth_ge_nine_reverse_one
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeThirdTwelveFourthNineZeroExclusion.phase53_third_seventeen_or_eighteen_of_fourth_ge_nine
