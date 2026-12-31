import P196.UniformCapLeftTailDynamics.RootEightB581DThirteenOneFortyNineCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources

/-! The SAME fourth-nine / following-zero word selects the third-sixteen
phase53 row through the complete phase50 map. The third coefficient12 of
Q49 is distinct from the fourth coefficient9. The complete beta1 late
carrier and the entire Leading trace are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyThreeSevenEightLeadingSources
open B581DThirteenOneFortyNineCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DThirteenOneFiftyThreeSixteen

private theorem head_word (W : List Nat) (n : Nat)
    (hn : n≠0) (hHead : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil =>
      simp only [List.headD_nil] at hHead
      exact False.elim (hn hHead.symm)
  | cons x X =>
      have hx : x=n := by simpa only [List.headD_cons] using hHead
      simpa only [hx,List.tail_cons]

structure NineZeroLeadingSixteenData
    (Q : Nat → List Nat) (L M N : List Nat) : Prop where
  earlier : SixFiveLateData L M N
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

theorem third_twelve_fourth_nine_zero_phase53_sixteen
    (Q : Nat → List Nat) (L M N : List Nat)
    (hLate : SixFiveLateData L M N)
    (hLeading : SevenEightLeadingTrace Q)
    (hWord49 : Q 49=[7,8,12]++N) :
    NineZeroLeadingSixteenData Q L M N := by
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
    simpa only [hTN] using hLate.phase49_reverse_zero
  have hx4 : x=4 := by
    simpa only [hr12,hTr,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hx
  have hU12 : U.headD 0=12 := by
    simpa only [hx4,Nat.reduceAdd] using hUhead
  have hNword : N=9::N.tail := head_word N 9 (by decide) hLate.phase49_head
  let G := aligned N.tail 1 0
  have hAligned : aligned N 1 0=9::G := by
    have hh := aligned_cons 9 N.tail 1 0
    have hStep : aligned (9::N.tail) 1 0=9::G := by
      simpa only [hLate.following49_zero,Nat.reduceAdd,Nat.reduceMod,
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
    { earlier := hLate
      leading := hKeep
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

end B581DThirteenOneFiftyThreeSixteen
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DThirteenOneFiftyThreeSixteen.third_twelve_fourth_nine_zero_phase53_sixteen
