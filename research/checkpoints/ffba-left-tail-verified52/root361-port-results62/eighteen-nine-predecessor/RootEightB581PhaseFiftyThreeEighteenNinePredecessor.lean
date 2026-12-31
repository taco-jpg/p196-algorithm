import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources

/-! Backward correlation from the exact phase53 prefix [9,5,18,9].
The actual phase49 upper bound12 is retained explicitly.
SOURCE_ONLY_NOT_COMPILED; no original occurrence or whole-D exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeSevenEightLeadingSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFiftyThreeEighteenNinePredecessor

private theorem same_two_map_scalar
    (n u b q a beta f w j v : Nat)
    (hn : n≤12) (hu : u≤1) (hb0 : beta≤1) (hw : w≤1) (hv : v≤1)
    (hNr : (n+u)/10=1)
    (hb : b=(n+1)%10+(n+u)%10)
    (hq : q=(b+w)/10)
    (ha : a=b%10+5+q)
    (hAr : (a+beta)/10=1)
    (hf : f=(a+1)%10+(a+beta)%10)
    (hj : j=(f+v)/10)
    (hC : f%10+8+j=9) :
    n=12 ∧ u=0 ∧ b=5 ∧ q=0 ∧ a=10 ∧ beta=0 ∧ f=1 ∧ j=0 := by
  have hn0 : 9≤n := by omega
  have hnCases : n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  have hBetaCases : beta=0 ∨ beta=1 := by omega
  rcases hnCases with rfl|rfl|rfl|rfl <;>
    rcases huCases with rfl|rfl <;>
    rcases hBetaCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hb hNr <;> omega

structure EighteenNinePredecessorData (Q : Nat → List Nat)
    (N C A B : List Nat) : Prop where
  leading : SevenEightLeadingTrace Q
  word49 : Q 49=[7,8,12]++N
  word53 : Q 53=[9,5,18,9]++C
  source_upper : N.headD 0≤12
  source_word : N=12::A
  source_canonical : A=(Q 49).drop 4
  source_bounded : bounded A
  source_reverse : exitCarry A.reverse 0=0
  word50 : Q 50=[15,17,5,5]++aligned A 1 0
  word51 : Q 51=[7,14,13,10]++B
  following_canonical : B=(Q 51).drop 4
  following_bounded : bounded B
  following_reverse : exitCarry B.reverse 1=0
  word52 : Q 52=[15,9,8,1]++aligned B 1 1
  image50_bounded : bounded (aligned A 1 0)
  image52_bounded : bounded (aligned B 1 1)
  full50 : paddedScan (aligned N 1 0) 0 0 5 8=(10::B)++[16]
  residual50 : paddedScan (aligned A 1 0) 0 0
    (5+exitCarry (aligned A 1 0).reverse 0) 8=B++[16]
  full52 : paddedScan (aligned (10::B) 1 1) 0 1 8 4=(9::C)++[10]
  residual52 : paddedScan (aligned B 1 1) 0 1
    (1+exitCarry (aligned B 1 1).reverse 1) 4=C++[10]
  following_state : Terminal16State (B++[16,16]) 5
  source_image : aligned N 1 0=5::aligned A 1 0
  following_image : aligned (10::B) 1 1=1::aligned B 1 1

theorem phase53_eighteen_nine_source_twelve
    (Q : Nat → List Nat) (N C : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (h49 : Q 49=[7,8,12]++N)
    (hUpper : N.headD 0≤12)
    (h53 : Q 53=[9,5,18,9]++C) :
    ∃ A B, EighteenNinePredecessorData Q N C A B := by
  have hKeep := hLeading
  obtain ⟨r,x,T,B50,U,F52,V,h49Old,h50,h51,h52,h53Old,hBdef,hFdef,
    hT,hB50,hU,hF52,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hLeading
  have hTN : T=N := by
    have hh := congrArg (List.drop 3) (h49Old.symm.trans h49)
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh
  have hVword : V=18::9::C := by
    have hh := congrArg (List.drop 2) (h53Old.symm.trans h53)
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh
  have hV18 : V.headD 0=18 := by simp only [hVword,List.headD_cons]
  have hSelected :
      exitCarry T.reverse 0=1 ∧ x=5 ∧ U.headD 0=13 ∧
      exitCarry U.tail.reverse 1=1 := by
    rcases hRows with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9 <;> omega
  have hN : bounded N := by simpa only [hTN] using hT
  have hNne : N≠[] := by simpa only [hTN] using hTne
  obtain ⟨n,A,hNword⟩ := List.exists_cons_of_ne_nil hNne
  have hn12 : n≤12 := by simpa only [hNword,List.headD_cons] using hUpper
  have hA : bounded A := fun k hk => hN k
    (by rw [hNword]; exact List.mem_cons_of_mem n hk)
  let u := exitCarry A.reverse 0
  have hu : u≤1 := exit_bound A.reverse 0 (by decide)
    (fun k hk => hA k (List.mem_reverse.mp hk))
  have hNr : (n+u)/10=1 := by
    have hh : exitCarry N.reverse 0=1 := by simpa only [hTN] using hSelected.1
    rw [hNword,List.reverse_cons,exit_append] at hh
    exact hh
  have hn9 : 9≤n := by omega
  let G50 := aligned A 1 0
  let b := (n+1)%10+(n+u)%10
  have hBword : B50=b::G50 := by
    have hLow : (n+1)/10=1 := by omega
    have hh := aligned_cons n A 1 0
    have hStep : aligned (n::A) 1 0=b::G50 := by
      simpa only [b,G50,u,hLow] using hh
    exact hBdef.trans
      ((congrArg (fun W : List Nat => aligned W 1 0) (hTN.trans hNword)).trans hStep)
  have hG50 : bounded G50 := fun k hk => hB50 k
    (by rw [hBword]; exact List.mem_cons_of_mem b hk)
  let w := exitCarry G50.reverse 0
  have hw : w≤1 := exit_bound G50.reverse 0 (by decide)
    (fun k hk => hG50 k (List.mem_reverse.mp hk))
  let q := exitCarry B50.reverse 0
  have hqBit : q≤1 := exit_bound B50.reverse 0 (by decide)
    (fun k hk => hB50 k (List.mem_reverse.mp hk))
  have hq : q=(b+w)/10 := by
    simp only [q,hBword,List.reverse_cons,exit_append,exitCarry,w]
  have hEr5 : exitCarry (5::B50).reverse 0=0 := by
    simpa only [hSelected.2.1] using hEr
  have hInner : eightPhase50Inner (5::B50)=
      13::paddedScan B50 0 0 (5+q) 8 := by
    change paddedScan (5::B50) 1 0
      (7+exitCarry (5::B50).reverse 0) 8=13::paddedScan B50 0 0 (5+q) 8
    rw [hEr5,padded_scan_cons]
    change 13::paddedScan B50 0 0 ((5+q)%10) 8=
      13::paddedScan B50 0 0 (5+q) 8
    rw [Nat.mod_eq_of_lt (show 5+q<10 by omega)]
  obtain ⟨uHead,R51,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hu13 : uHead=13 := by
    simpa only [hUword,List.headD_cons] using hSelected.2.2.1
  subst uHead
  have hCut : paddedScan B50 0 0 (5+q) 8=R51++[16] := by
    have hh : 13::paddedScan B50 0 0 (5+q) 8=13::(R51++[16]) := by
      simpa only [hSelected.2.1,hUword,hInner,List.cons_append] using hCut50
    exact (List.cons.inj hh).2
  have hR51ne : R51≠[] := by
    intro hNil
    have hh := congrArg List.length hCut
    simp only [hBword,padded_scan_length,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hR51 : bounded R51 := fun k hk => hU k
    (by rw [hUword]; exact List.mem_cons_of_mem 13 hk)
  have hR51Reverse : exitCarry R51.reverse 1=1 := by
    simpa only [hUword,List.tail_cons] using hSelected.2.2.2
  obtain ⟨a,B,hR51word⟩ := List.exists_cons_of_ne_nil hR51ne
  have hB : bounded B := fun k hk => hR51 k
    (by rw [hR51word]; exact List.mem_cons_of_mem a hk)
  let beta := exitCarry B.reverse 1
  have hBeta : beta≤1 := exit_bound B.reverse 1 (by decide)
    (fun k hk => hB k (List.mem_reverse.mp hk))
  have ha : a=b%10+5+q := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut
    rw [hBword,padded_scan_cons,hR51word] at hh
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hh
    omega
  have hAr : (a+beta)/10=1 := by
    have hh := hR51Reverse
    rw [hR51word,List.reverse_cons,exit_append] at hh
    exact hh
  let G52 := aligned R51 1 1
  have hFword : F52=8::G52 := by
    have hh := aligned_cons 13 R51 1 1
    have hStep : aligned (13::R51) 1 1=8::G52 := by
      simpa only [hR51Reverse,G52,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact hFdef.trans
      ((congrArg (fun W : List Nat => aligned W 1 1) hUword).trans hStep)
  have hG52 : bounded G52 := fun k hk => hF52 k
    (by rw [hFword]; exact List.mem_cons_of_mem 8 hk)
  let j := exitCarry G52.reverse 1
  have hjBit : j≤1 := exit_bound G52.reverse 1 (by decide)
    (fun k hk => hG52 k (List.mem_reverse.mp hk))
  let H52 := aligned B ((a+1)/10) 1
  let f := (a+1)%10+(a+beta)%10
  have hGword : G52=f::H52 := by
    simpa only [G52,hR51word,f,H52,beta] using aligned_cons a B 1 1
  have hH52 : bounded H52 := fun k hk => hG52 k
    (by rw [hGword]; exact List.mem_cons_of_mem f hk)
  let v := exitCarry H52.reverse 1
  have hv : v≤1 := exit_bound H52.reverse 1 (by decide)
    (fun k hk => hH52 k (List.mem_reverse.mp hk))
  have hj : j=(f+v)/10 := by
    simp only [j,hGword,List.reverse_cons,exit_append,exitCarry,v]
  have hFull52 : paddedScan F52 1 1 9 4=V++[10] := hCut52
  have hTail52 : paddedScan G52 0 1 (8+j) 4=(9::C)++[10] := by
    have hh := congrArg List.tail hFull52
    rw [hFword,padded_scan_cons,hVword] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan G52 0 1 ((8+j)%10) 4=(9::C)++[10] at hh
    simpa only [Nat.mod_eq_of_lt (show 8+j<10 by omega)] using hh
  have hCeq : f%10+8+j=9 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail52
    rw [hGword,padded_scan_cons] at hh
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hh
    omega
  have hScalar := same_two_map_scalar n u b q a beta f w j v
    hn12 hu hBeta hw hv hNr rfl hq ha hAr rfl hj hCeq
  have hnEq : n=12 := hScalar.1
  have huEq : u=0 := hScalar.2.1
  have hbEq : b=5 := hScalar.2.2.1
  have hqEq : q=0 := hScalar.2.2.2.1
  have haEq : a=10 := hScalar.2.2.2.2.1
  have hBetaEq : beta=0 := hScalar.2.2.2.2.2.1
  have hfEq : f=1 := hScalar.2.2.2.2.2.2.1
  have hjEq : j=0 := hScalar.2.2.2.2.2.2.2
  have hNfinal : N=12::A := hNword.trans
    (congrArg (fun k : Nat => k::A) hnEq)
  have hHCanonical : H52=aligned B 1 1 := by
    simp only [H52,haEq,Nat.reduceAdd,Nat.reduceDiv]
  have hRfinal : R51=10::B := hR51word.trans
    (congrArg (fun k : Nat => k::B) haEq)
  have h50Final : Q 50=[15,17,5,5]++aligned A 1 0 := by
    simpa only [hSelected.2.1,hBword,hbEq,G50,
      List.cons_append,List.nil_append] using h50
  have h51Final : Q 51=[7,14,13,10]++B := by
    simpa only [hUword,hRfinal,List.cons_append,List.nil_append] using h51
  have h52Final : Q 52=[15,9,8,1]++aligned B 1 1 := by
    simpa only [hFword,hGword,hfEq,hHCanonical,List.cons_append,List.nil_append] using h52
  have hSourceImage : aligned N 1 0=5::aligned A 1 0 := by
    have hh := hBdef.symm.trans hBword
    simpa only [hTN,hbEq,G50] using hh
  have hFollowingImage : aligned (10::B) 1 1=1::aligned B 1 1 := by
    simpa only [G52,hRfinal,hfEq,hHCanonical] using hGword
  have hFull50 : paddedScan (aligned N 1 0) 0 0 5 8=(10::B)++[16] := by
    simpa only [hBdef,hTN,hqEq,Nat.add_zero,hRfinal] using hCut
  have hResidual50 : paddedScan (aligned A 1 0) 0 0
      (5+exitCarry (aligned A 1 0).reverse 0) 8=B++[16] := by
    have hh := congrArg List.tail hCut
    rw [hBword,padded_scan_cons,hR51word] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    have hm : (5+exitCarry G50.reverse 0)%10=5+exitCarry G50.reverse 0 :=
      Nat.mod_eq_of_lt (by change 5+w<10; omega)
    simpa only [hbEq,Nat.reduceDiv,hm,G50] using hh
  have hFull52Final : paddedScan (aligned (10::B) 1 1) 0 1 8 4=(9::C)++[10] := by
    simpa only [G52,hRfinal,hjEq,Nat.add_zero] using hTail52
  have hResidual52 : paddedScan (aligned B 1 1) 0 1
      (1+exitCarry (aligned B 1 1).reverse 1) 4=C++[10] := by
    have hh := congrArg List.tail hTail52
    rw [hGword,padded_scan_cons] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    have hm : (1+exitCarry H52.reverse 1)%10=1+exitCarry H52.reverse 1 :=
      Nat.mod_eq_of_lt (by change 1+v<10; omega)
    simpa only [hfEq,Nat.reduceDiv,hm,hHCanonical] using hh
  have hBState : Terminal16State (B++[16,16]) 5 := by
    have hh := padded_terminal16_state B50 (R51++[16]) 0 0 (5+q) 8 5
      hB50 (by decide) (by decide) (by decide)
      (by change 5+q+0=5+q; omega) hCut.symm
    have hs0 : Terminal16State (10::(B++[16,16])) 5 := by
      simpa only [hRfinal,Nat.reduceAdd,List.append_assoc,List.cons_append,
        List.nil_append] using hh
    have hs := terminal16_normal_step (B++[16,16]) 5 10 hs0 (by decide) (by decide)
    simpa only [Nat.reduceSub] using hs
  have hAcan : A=(Q 49).drop 4 := by
    have hh := congrArg (List.drop 4) h49
    simpa only [hNfinal,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh.symm
  have hBcan : B=(Q 51).drop 4 := by
    have hh := congrArg (List.drop 4) h51Final
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh.symm
  refine ⟨A,B,
    { leading := hKeep
      word49 := h49
      word53 := h53
      source_upper := hUpper
      source_word := hNfinal
      source_canonical := hAcan
      source_bounded := hA
      source_reverse := huEq
      word50 := h50Final
      word51 := h51Final
      following_canonical := hBcan
      following_bounded := hB
      following_reverse := hBetaEq
      word52 := h52Final
      image50_bounded := hG50
      image52_bounded := ?_
      full50 := hFull50
      residual50 := hResidual50
      full52 := hFull52Final
      residual52 := hResidual52
      following_state := hBState
      source_image := hSourceImage
      following_image := hFollowingImage }⟩
  simpa only [hHCanonical] using hH52

end B581PhaseFiftyThreeEighteenNinePredecessor
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581PhaseFiftyThreeEighteenNinePredecessor.phase53_eighteen_nine_source_twelve
