import P196.UniformCapLeftTailDynamics.RootEightB581DThirteenOneFiftyThreeSixteen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources

/-! The SAME third-sixteen branch cannot retain the complete phase54--60
history. The literal phase51 state4/[16,16] border is essential: it forces
the phase53 following word positive through the complete phase52 map.
The accepted ThreeSixty and FiftySixSixty row predicates are reused.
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
open B581DThirteenOneFiftyThreeSixteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DThirteenOneSixteenSixtyExclusion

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
        · simp only [List.mem_cons,List.mem_singleton] at hx
          rcases hx with rfl|rfl <;> decide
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

theorem third_twelve_fourth_nine_zero_sixty_impossible
    (Q : Nat → List Nat) (L M N : List Nat)
    (hData : NineZeroLeadingSixteenData Q L M N)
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

end B581DThirteenOneSixteenSixtyExclusion
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DThirteenOneSixteenSixtyExclusion.third_twelve_fourth_nine_zero_sixty_impossible
