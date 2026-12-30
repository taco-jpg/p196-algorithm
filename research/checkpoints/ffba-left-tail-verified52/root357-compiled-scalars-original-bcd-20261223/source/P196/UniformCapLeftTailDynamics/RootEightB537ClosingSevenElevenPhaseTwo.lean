import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! The positive terminal1 closing continuation cannot feed the
positive phase2 base4 continuation with a terminal4 positive target.
Consequently the original closing7/target11 cell retains only its
aligned9 arm, including the zero image port and fixed pad9.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ClosingSevenElevenPhaseTwo

theorem closing_one_positive_phase2_four_impossible
    (K A B : List Nat)
    (hK : bounded K)
    (hKImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 0 1))
    (hKr : exitCarry K.reverse 1=1)
    (hKTerminal : Terminal16State (K++[10,13]) 1)
    (hKMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 0) 2=A)
    (hA : bounded A)
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0))
    (hAr : exitCarry A.reverse 0=1)
    (hAMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=
        B++[16])
    (hB : bounded B) (hBr : exitCarry B.reverse 1=1)
    (hBTerminal : Terminal16State B 4) : False := by
  have hBne : B≠[] := by
    intro hn
    have hh := (terminal16_head_bounds B 4 hBTerminal).2
    have hBad : (16:Nat)≤14 := by
      simpa only [hn,List.nil_append,List.headD_cons,Nat.reduceAdd] using hh
    omega
  obtain ⟨b,R,hBWord⟩ := List.exists_cons_of_ne_nil hBne
  have hR : bounded R := fun z hz => hB z
    (by rw [hBWord]; exact List.mem_cons_of_mem b hz)
  have hRBit : exitCarry R.reverse 1≤1 :=
    exit_bound R.reverse 1 (by decide)
      (fun z hz => hR z (List.mem_reverse.mp hz))
  have hBPort : (b+exitCarry R.reverse 1)/10=1 := by
    simpa only [hBWord,List.reverse_cons,exit_append,exitCarry] using hBr
  have hBLower : 9≤b := by omega
  have hAne : A≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hAr
  obtain ⟨a,P,hAWord⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a≤18 := hA a (by rw [hAWord]; exact List.mem_cons_self)
  have hP : bounded P := fun z hz => hA z
    (by rw [hAWord]; exact List.mem_cons_of_mem a hz)
  let s := exitCarry P.reverse 0
  have hs : s≤1 := exit_bound P.reverse 0 (by decide)
    (fun z hz => hP z (List.mem_reverse.mp hz))
  have hAPort : (a+s)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,s] using hAr
  let g := (a+1)%10+(a+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned P ((a+1)/10) 0
  have hAForm : N152CarrySeparation.NeutralRunInverse.aligned A 1 0=g::G := by
    simp only [hAWord,aligned_cons,g,G,s]
  have hG : bounded G := fun z hz => hAImage z
    (by rw [hAForm]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hPhase2Head : g%10+(4+(g+u)/10)=b := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hAMap
    rw [hAForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,
      hBWord,List.cons_append,List.headD_cons,u] using hh
  have hALower : 12≤a := by
    dsimp only [g] at hPhase2Head
    omega
  have hKne : K≠[] := by
    intro hn
    have hLiteral : Terminal16State [10,13] 1 := by
      simpa only [hn,List.nil_append] using hKTerminal
    have hThirteen : Terminal16State [13] 9 :=
      terminal16_normal_step [13] 1 10 hLiteral (by decide) (by decide)
    have hEmpty : Terminal16State ([] : List Nat) 4 :=
      terminal16_normal_step [] 9 13 hThirteen (by decide) (by decide)
    have hBad : (16:Nat)≤14 := by
      simpa only [List.nil_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds [] 4 hEmpty).2
    omega
  obtain ⟨k,T,hKWord⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k≤11 := by
    have hh := (terminal16_head_bounds (K++[10,13]) 1 hKTerminal).2
    simpa only [hKWord,List.cons_append,List.headD_cons] using hh
  have hT : bounded T := fun z hz => hK z
    (by rw [hKWord]; exact List.mem_cons_of_mem k hz)
  let v := exitCarry T.reverse 1
  have hv : v≤1 := exit_bound T.reverse 1 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hKPort : (k+v)/10=1 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,v] using hKr
  let q := k%10+(k+v)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned T (k/10) 1
  have hKForm : N152CarrySeparation.NeutralRunInverse.aligned K 0 1=q::H := by
    simp only [hKWord,aligned_cons,Nat.add_zero,q,H,v]
  have hH : bounded H := fun z hz => hKImage z
    (by rw [hKForm]; exact List.mem_cons_of_mem q hz)
  let w := exitCarry H.reverse 0
  have hw : w≤1 := exit_bound H.reverse 0 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hClosingHead : (q+1)%10+(8+(q+w)/10)=a := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hKMap
    rw [hKForm,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,
      hAWord,List.headD_cons,w] using hh
  have hValues : k=11 ∧ v=1 := by
    dsimp only [q] at hClosingHead
    omega
  have hLiteral : Terminal16State (11::(T++[10,13])) 1 := by
    simpa only [hKWord,hValues.1,List.cons_append] using hKTerminal
  have hTailBound : bounded (T++[10,13]) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hT z hz
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with hz | hz
      all_goals
        subst z
        decide
  have hTailPort : exitCarry (T++[10,13]).reverse 1=1 := by
    rw [List.reverse_append,exit_append]
    change exitCarry T.reverse 1=1
    exact hValues.2
  exact terminal16_excess_reverse_impossible (T++[10,13]) 1
    hLiteral hTailBound hTailPort

theorem closing_seven_eleven_phase2_fixed_nine
    (J A B : List Nat)
    (hJ : bounded J)
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1))
    (hJr : exitCarry J.reverse 1=0)
    (hJTerminal : Terminal16State (J++[10,13]) 7)
    (hJMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 0
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 0) 2=
        11::A)
    (hA : bounded A)
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0))
    (hAr : exitCarry A.reverse 0=1)
    (hAMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=
        B++[16])
    (hB : bounded B) (hBr : exitCarry B.reverse 1=1)
    (hBTerminal : Terminal16State B 4) :
    ∃ K, J=9::K ∧ bounded K ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) ∧
      exitCarry K.reverse 1=0 ∧ Terminal16State (K++[10,13]) 2 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 0=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 0 9 2=A := by
  have hAne : A≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hAr
  have hStart : AlignedPaddedState J (11::A) 1 1 0 2 2 0 :=
    { source_bounded := hJ
      image_bounded := hJImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hJr
      source_reverse_bit := by decide
      scan := ⟨0,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 0,
        by decide,by omega,hJMap⟩ }
  obtain ⟨x,K,s,g,u,i,hShape,hx,hs,hg,hu,hi,hK,hKr,hSource,hCell,
    hKImage,hImagePort,hForms,hCut⟩ :=
    aligned_padded_nine_step J A 1 1 0 2 2 0 hStart hAne
  have hLower : 7≤x+1 := by
    have hh := (terminal16_head_bounds (J++[10,13]) 7 hJTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hh
  rcases hForms with ⟨hgNine,hiZero,huZero⟩ | hgEighteen
  · have hValues : x=9 ∧ s=0 := by omega
    have hLow : (x+1)/10=1 := by omega
    have hWord : J=9::K := by rw [hShape,hValues.1]
    have hKBound : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) := by
      simpa only [hLow] using hKImage
    have hReverse : exitCarry K.reverse 1=0 := hKr.trans hValues.2
    have hLiteral : Terminal16State (9::(K++[10,13])) 7 := by
      simpa only [hWord,List.cons_append] using hJTerminal
    have hTerminal : Terminal16State (K++[10,13]) 2 :=
      terminal16_normal_step (K++[10,13]) 7 9 hLiteral (by decide) (by decide)
    have hZero : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 0=0 := by
      simpa only [hLow,huZero] using hImagePort
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 0 9 2=A := by
      simpa only [hLow,hgNine,hiZero,huZero,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] using hCut
    exact ⟨K,hWord,hK,hKBound,hReverse,hTerminal,hZero,hTail⟩
  · have hValues : x=8 ∧ s=1 := by omega
    have hLow : (x+1)/10=0 := by omega
    have hKBound : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) := by
      simpa only [hLow] using hKImage
    have hReverse : exitCarry K.reverse 1=1 := hKr.trans hValues.2
    have hLiteral : Terminal16State (8::(K++[10,13])) 7 := by
      simpa only [hShape,hValues.1,List.cons_append] using hJTerminal
    have hTerminal : Terminal16State (K++[10,13]) 1 :=
      terminal16_normal_step (K++[10,13]) 7 8 hLiteral (by decide) (by decide)
    have hOut : (g+i)/10=1 := by omega
    have hPad : (g+u)%10=8+u := by omega
    have hPort : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 0=u := by
      simpa only [hLow] using hImagePort
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 0) 2=A := by
      simpa only [hLow,hOut,hPad,←hPort] using hCut
    exact False.elim (closing_one_positive_phase2_four_impossible K A B
      hK hKBound hReverse hTerminal hTail hA hAImage hAr hAMap hB hBr hBTerminal)

#print axioms closing_one_positive_phase2_four_impossible
#print axioms closing_seven_eleven_phase2_fixed_nine
end B537ClosingSevenElevenPhaseTwo
end UniformCapLeftTailDynamics
