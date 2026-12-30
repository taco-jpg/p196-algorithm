import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightB581U9SourceOnePositiveTailScalar

/-! Exclude the positive remaining phase8 target port in the SAME
source1 continuation. All four complete maps and literal10/13/16
borders are retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581U9SourceOnePositiveTailScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SourceOnePositiveTailExclusion

theorem source_one_four_map_positive_tail_impossible
    (P A V K L : List Nat)
    (hPState : Terminal16State (P++[10]) 1)
    (hPMap : AlignedPaddedState P (A++[16]) 0 0 0 2 8 0)
    (hPExact : paddedScan (aligned P 0 0) 0 0
      (2+exitCarry (aligned P 0 0).reverse 0) 8=A++[16])
    (hAState : Terminal16State A 2)
    (hAMap : AlignedPaddedState A (V++[10]) 0 1 1 8 4 1)
    (hAExact : paddedScan (aligned A 0 1) 1 1
      (7+exitCarry (aligned A 0 1).reverse 1) 4=V++[10])
    (hVState : Terminal16State (V++[10,13]) 8)
    (hVMap : AlignedPaddedState V K 1 1 0 8 2 1)
    (hVExact : paddedScan (aligned V 1 1) 0 0
      (8+exitCarry (aligned V 1 1).reverse 0) 2=K)
    (hKMap : AlignedPaddedState K (L++[16]) 1 0 0 0 8 1)
    (hKExact : paddedScan (aligned K 1 0) 0 0
      (exitCarry (aligned K 1 0).reverse 0) 8=L++[16])
    (hL : bounded L) (hLReverse : exitCarry L.reverse 1=1) : False := by
  have hANe : A≠[] := by
    intro hn
    have hh := (terminal16_head_bounds A 2 hAState).2
    rw [hn] at hh
    change (16 : Nat)≤12 at hh
    omega
  have hPNe : P≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hPExact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hZero : A.length=0 := by omega
    exact hANe (List.length_eq_zero.mp hZero)
  have hVNe : V≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hAExact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hZero : A.length=0 := by omega
    exact hANe (List.length_eq_zero.mp hZero)
  have hKNe : K≠[] := by
    intro hn
    have hh := hKMap.source_reverse
    rw [hn] at hh
    change (0 : Nat)=1 at hh
    omega
  have hLNe : L≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hKExact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hZero : K.length=0 := by omega
    exact hKNe (List.length_eq_zero.mp hZero)
  obtain ⟨p,P0,hPWord⟩ : ∃ p P0, P=p::P0 := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p P0 => exact ⟨p,P0,rfl⟩
  have hP0 : bounded P0 := fun x hx => hPMap.source_bounded x
    (by rw [hPWord]; exact List.mem_cons_of_mem p hx)
  let sP := exitCarry P0.reverse 0
  have hsP : sP≤1 := exit_bound P0.reverse 0 (by decide)
    (fun x hx => hP0 x (List.mem_reverse.mp hx))
  have hrP : (p+sP)/10=0 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry,sP]
      using hPMap.source_reverse
  obtain ⟨a,A0,hAWord⟩ : ∃ a A0, A=a::A0 := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a A0 => exact ⟨a,A0,rfl⟩
  have hA0 : bounded A0 := fun x hx => hAMap.source_bounded x
    (by rw [hAWord]; exact List.mem_cons_of_mem a hx)
  let sA := exitCarry A0.reverse 1
  have hsA : sA≤1 := exit_bound A0.reverse 1 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have hrA : (a+sA)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,sA]
      using hAMap.source_reverse
  obtain ⟨v,V0,hVWord⟩ : ∃ v V0, V=v::V0 := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons v V0 => exact ⟨v,V0,rfl⟩
  have hV0 : bounded V0 := fun x hx => hVMap.source_bounded x
    (by rw [hVWord]; exact List.mem_cons_of_mem v hx)
  let sV := exitCarry V0.reverse 1
  have hsV : sV≤1 := exit_bound V0.reverse 1 (by decide)
    (fun x hx => hV0 x (List.mem_reverse.mp hx))
  have hrV : (v+sV)/10=1 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,sV]
      using hVMap.source_reverse
  obtain ⟨k,K0,hKWord⟩ : ∃ k K0, K=k::K0 := by
    cases K with
    | nil => exact False.elim (hKNe rfl)
    | cons k K0 => exact ⟨k,K0,rfl⟩
  have hK0 : bounded K0 := fun x hx => hKMap.source_bounded x
    (by rw [hKWord]; exact List.mem_cons_of_mem k hx)
  let sK := exitCarry K0.reverse 0
  have hsK : sK≤1 := exit_bound K0.reverse 0 (by decide)
    (fun x hx => hK0 x (List.mem_reverse.mp hx))
  have hrK : (k+sK)/10=1 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,sK]
      using hKMap.source_reverse
  obtain ⟨l,L0,hLWord⟩ : ∃ l L0, L=l::L0 := by
    cases L with
    | nil => exact False.elim (hLNe rfl)
    | cons l L0 => exact ⟨l,L0,rfl⟩
  have hL0 : bounded L0 := fun x hx => hL x
    (by rw [hLWord]; exact List.mem_cons_of_mem l hx)
  let sL := exitCarry L0.reverse 1
  have hsL : sL≤1 := exit_bound L0.reverse 1 (by decide)
    (fun x hx => hL0 x (List.mem_reverse.mp hx))
  have hrL : (l+sL)/10=1 := by
    simpa only [hLWord,List.reverse_cons,exit_append,exitCarry,sL]
      using hLReverse
  have haUpper : a≤12 := by
    have hh := (terminal16_head_bounds A 2 hAState).2
    simpa only [hAWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  let gP := p%10+(p+sP)%10
  let GP := aligned P0 (p/10) 0
  have hPForm : aligned P 0 0=gP::GP := by
    simp only [hPWord,aligned_cons,gP,GP,sP,Nat.add_zero]
  have hGP : bounded GP := fun x hx => hPMap.image_bounded x
    (by rw [hPForm]; exact List.mem_cons_of_mem gP hx)
  let uP := exitCarry GP.reverse 0
  have huP : uP≤1 := exit_bound GP.reverse 0 (by decide)
    (fun x hx => hGP x (List.mem_reverse.mp hx))
  have hPImage : exitCarry (aligned P 0 0).reverse 0=(gP+uP)/10 := by
    simp only [hPForm,List.reverse_cons,exit_append,exitCarry,uP]
  let gA := a%10+(a+sA)%10
  let GA := aligned A0 (a/10) 1
  have hAForm : aligned A 0 1=gA::GA := by
    simp only [hAWord,aligned_cons,gA,GA,sA,Nat.add_zero]
  have hGA : bounded GA := fun x hx => hAMap.image_bounded x
    (by rw [hAForm]; exact List.mem_cons_of_mem gA hx)
  let uA := exitCarry GA.reverse 1
  have huA : uA≤1 := exit_bound GA.reverse 1 (by decide)
    (fun x hx => hGA x (List.mem_reverse.mp hx))
  have hAImage : exitCarry (aligned A 0 1).reverse 1=(gA+uA)/10 := by
    simp only [hAForm,List.reverse_cons,exit_append,exitCarry,uA]
  let gV := (v+1)%10+(v+sV)%10
  let GV := aligned V0 ((v+1)/10) 1
  have hVForm : aligned V 1 1=gV::GV := by
    simp only [hVWord,aligned_cons,gV,GV,sV,Nat.add_zero]
  have hGV : bounded GV := fun x hx => hVMap.image_bounded x
    (by rw [hVForm]; exact List.mem_cons_of_mem gV hx)
  let uV := exitCarry GV.reverse 0
  have huV : uV≤1 := exit_bound GV.reverse 0 (by decide)
    (fun x hx => hGV x (List.mem_reverse.mp hx))
  have hVImage : exitCarry (aligned V 1 1).reverse 0=(gV+uV)/10 := by
    simp only [hVForm,List.reverse_cons,exit_append,exitCarry,uV]
  let gK := (k+1)%10+(k+sK)%10
  let GK := aligned K0 ((k+1)/10) 0
  have hKForm : aligned K 1 0=gK::GK := by
    simp only [hKWord,aligned_cons,gK,GK,sK,Nat.add_zero]
  have hGK : bounded GK := fun x hx => hKMap.image_bounded x
    (by rw [hKForm]; exact List.mem_cons_of_mem gK hx)
  let uK := exitCarry GK.reverse 0
  have huK : uK≤1 := exit_bound GK.reverse 0 (by decide)
    (fun x hx => hGK x (List.mem_reverse.mp hx))
  have hKImage : exitCarry (aligned K 1 0).reverse 0=(gK+uK)/10 := by
    simp only [hKForm,List.reverse_cons,exit_append,exitCarry,uK]
  have hPA : gP%10+(2+(gP+uP)/10)=a := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hPExact
    rw [hPImage,hPForm,padded_scan_cons] at hh
    simpa only [hAWord,List.cons_append,List.headD_cons,Nat.add_zero] using hh
  have hAV : (gA+1)%10+(7+(gA+uA)/10)=v := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hAExact
    rw [hAImage,hAForm,padded_scan_cons] at hh
    simpa only [hVWord,List.cons_append,List.headD_cons] using hh
  have hVK : gV%10+(8+(gV+uV)/10)=k := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hVExact
    rw [hVImage,hVForm,padded_scan_cons] at hh
    simpa only [hKWord,List.headD_cons,Nat.add_zero] using hh
  have hKL : gK%10+(gK+uK)/10=l := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hKExact
    rw [hKImage,hKForm,padded_scan_cons] at hh
    simpa only [hLWord,List.cons_append,List.headD_cons,Nat.add_zero] using hh
  obtain ⟨hpFour,hsPOne,huPOne,haTwelve,hsAZero,
      hvTwelve,hsVOne,hkFourteen,hsKZero⟩ :=
    four_map_positive_tail_first_cells p a v k l gP gA gV gK
      sP sA sV sK sL uP uA uV uK
      haUpper hsP hsA hsV hsK hsL huP huA huV huK
      hrP hrA hrV hrK hrL rfl rfl rfl rfl hPA hAV hVK hKL
  have hPWordFour : P=4::P0 := by simpa only [hpFour] using hPWord
  have hAWordTwelve : A=12::A0 := by simpa only [haTwelve] using hAWord
  have hVWordTwelve : V=12::V0 := by simpa only [hvTwelve] using hVWord
  have hKWordFourteen : K=14::K0 := by simpa only [hkFourteen] using hKWord
  have hP0Reverse : exitCarry P0.reverse 0=1 := hsPOne
  have hA0Reverse : exitCarry A0.reverse 1=0 := hsAZero
  have hV0Reverse : exitCarry V0.reverse 1=1 := hsVOne
  have hK0Reverse : exitCarry K0.reverse 0=0 := hsKZero
  have hP0ImageBound : bounded (aligned P0 0 0) := by
    simpa only [GP,hpFour,Nat.reduceDiv] using hGP
  have hP0ImageReverse : exitCarry (aligned P0 0 0).reverse 0=1 := by
    simpa only [uP,GP,hpFour,Nat.reduceDiv] using huPOne
  have hPFixedForm : aligned P 0 0=9::aligned P0 0 0 := by
    simp only [hPWordFour,aligned_cons,hP0Reverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hP0Exact : paddedScan (aligned P0 0 0) 0 0 0 8=A0++[16] := by
    have hh := congrArg List.tail hPExact
    simpa only [hPFixedForm,padded_scan_cons,hP0ImageReverse,hAWordTwelve,
      List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hh
  have hP0State : Terminal16State (P0++[10]) 3 :=
    terminal16_normal_step (P0++[10]) 1 4
      (by simpa only [hPWordFour,List.cons_append] using hPState)
      (by decide) (by decide)
  have hP0Ne : P0≠[] := by
    intro hn
    rw [hn] at hP0Reverse
    change (0 : Nat)=1 at hP0Reverse
    omega
  obtain ⟨z,B,hP0Word⟩ : ∃ z B, P0=z::B := by
    cases P0 with
    | nil => exact False.elim (hP0Ne rfl)
    | cons z B => exact ⟨z,B,rfl⟩
  have hB : bounded B := fun x hx => hP0 x
    (by rw [hP0Word]; exact List.mem_cons_of_mem z hx)
  let r := exitCarry B.reverse 0
  have hr : r≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hzUpper : z≤13 := by
    have hh := (terminal16_head_bounds (P0++[10]) 3 hP0State).2
    simpa only [hP0Word,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hP0Source : (z+r)/10=1 := by
    simpa only [hP0Word,List.reverse_cons,exit_append,exitCarry,r]
      using hP0Reverse
  let g0 := z%10+(z+r)%10
  let G0 := aligned B (z/10) 0
  have hP0Form : aligned P0 0 0=g0::G0 := by
    simp only [hP0Word,aligned_cons,g0,G0,r,Nat.add_zero]
  have hG0 : bounded G0 := fun x hx => hP0ImageBound x
    (by rw [hP0Form]; exact List.mem_cons_of_mem g0 hx)
  let w0 := exitCarry G0.reverse 0
  have hw0 : w0≤1 := exit_bound G0.reverse 0 (by decide)
    (fun x hx => hG0 x (List.mem_reverse.mp hx))
  have hP0ImagePort : (g0+w0)/10=1 := by
    simpa only [hP0Form,List.reverse_cons,exit_append,exitCarry,w0]
      using hP0ImageReverse
  have hSecondForced : z=9 ∧ r=1 ∧ w0=1 := by
    dsimp only [g0] at hP0ImagePort
    omega
  obtain ⟨hzNine,hrOne,hwOne⟩ := hSecondForced
  have hP0WordNine : P0=9::B := by simpa only [hzNine] using hP0Word
  have hBReverse : exitCarry B.reverse 0=1 := hrOne
  have hBImageReverse : exitCarry (aligned B 0 0).reverse 0=1 := by
    simpa only [w0,G0,hzNine,Nat.reduceDiv] using hwOne
  have hP0FixedForm : aligned P0 0 0=9::aligned B 0 0 := by
    simp only [hP0WordNine,aligned_cons,hBReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hA0Full : 9::paddedScan (aligned B 0 0) 0 0 0 8=A0++[16] := by
    simpa only [hP0FixedForm,padded_scan_cons,hBImageReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hP0Exact
  obtain ⟨C,hA0Word⟩ : ∃ C, A0=9::C := by
    cases A0 with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hA0Full
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons x C =>
      change 9::paddedScan (aligned B 0 0) 0 0 0 8=x::(C++[16]) at hA0Full
      have hx : 9=x := (List.cons.inj hA0Full).1
      exact ⟨C,by rw [←hx]⟩
  have hC : bounded C := fun x hx => hA0 x
    (by rw [hA0Word]; exact List.mem_cons_of_mem 9 hx)
  have hCReverse : exitCarry C.reverse 1=0 := by
    have hh : (9+exitCarry C.reverse 1)/10=0 := by
      simpa only [hA0Word,List.reverse_cons,exit_append,exitCarry]
        using hA0Reverse
    omega
  have hA0ImageBound : bounded (aligned A0 1 1) := by
    simpa only [GA,haTwelve,Nat.reduceDiv] using hGA
  let H := aligned C 1 1
  have hA0Form : aligned A0 1 1=9::H := by
    simp only [hA0Word,aligned_cons,hCReverse,H,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hH : bounded H := fun x hx => hA0ImageBound x
    (by rw [hA0Form]; exact List.mem_cons_of_mem 9 hx)
  let c := exitCarry H.reverse 1
  have hc : c≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hA0ImageValue : exitCarry (aligned A0 1 1).reverse 1=c := by
    simp only [hA0Form,List.reverse_cons,exit_append,exitCarry]
    change (9+c)/10=c
    omega
  have hAFixedForm : aligned A 0 1=4::aligned A0 1 1 := by
    simp only [hAWordTwelve,aligned_cons,hA0Reverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hATailPad : (4+c)%10=4+c := by omega
  have hA0Exact : paddedScan (aligned A0 1 1) 0 1 (4+c) 4=V0++[10] := by
    have hh := congrArg List.tail hAExact
    simpa only [hAFixedForm,padded_scan_cons,hA0ImageValue,hVWordTwelve,
      List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hATailPad] using hh
  have hAVHead : (9+0)%10+(4+c)=13+c := by omega
  have hV0Full :
      (13+c)::paddedScan H 0 1 ((9+c)%10) 4=V0++[10] := by
    simpa only [hA0Form,padded_scan_cons,hAVHead,Nat.reduceAdd,Nat.reduceDiv,c]
      using hA0Exact
  obtain ⟨D,hV0Word⟩ : ∃ D, V0=(13+c)::D := by
    cases V0 with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hV0Full
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons x D =>
      change (13+c)::paddedScan H 0 1 ((9+c)%10) 4=x::(D++[10]) at hV0Full
      have hx : 13+c=x := (List.cons.inj hV0Full).1
      exact ⟨D,by rw [←hx]⟩
  have hV0State : Terminal16State (V0++[10,13]) 4 :=
    terminal16_normal_step (V0++[10,13]) 8 12
      (by simpa only [hVWordTwelve,List.cons_append] using hVState)
      (by decide) (by decide)
  have hV0ImageBound : bounded (aligned V0 1 1) := by
    simpa only [GV,hvTwelve,Nat.reduceAdd,Nat.reduceDiv] using hGV
  have hV0ImageBit : exitCarry (aligned V0 1 1).reverse 0≤1 :=
    exit_bound (aligned V0 1 1).reverse 0 (by decide)
      (fun x hx => hV0ImageBound x (List.mem_reverse.mp hx))
  have hVFixedForm : aligned V 1 1=6::aligned V0 1 1 := by
    simp only [hVWordTwelve,aligned_cons,hV0Reverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hVPad : (6+exitCarry (aligned V0 1 1).reverse 0)%10=
      6+exitCarry (aligned V0 1 1).reverse 0 := by omega
  have hV0Exact : paddedScan (aligned V0 1 1) 0 0
      (6+exitCarry (aligned V0 1 1).reverse 0) 2=K0 := by
    have hh := congrArg List.tail hVExact
    simpa only [hVFixedForm,padded_scan_cons,hKWordFourteen,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hVPad] using hh
  have hD : bounded D := fun x hx => hV0 x
    (by rw [hV0Word]; exact List.mem_cons_of_mem (13+c) hx)
  let d := exitCarry D.reverse 1
  have hd : d≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let g1 := (13+c+1)%10+(13+c+d)%10
  let I := aligned D ((13+c+1)/10) 1
  have hV0Form : aligned V0 1 1=g1::I := by
    simp only [hV0Word,aligned_cons,g1,I,d]
  have hI : bounded I := fun x hx => hV0ImageBound x
    (by rw [hV0Form]; exact List.mem_cons_of_mem g1 hx)
  let w1 := exitCarry I.reverse 0
  have hw1 : w1≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hV0ImagePort : exitCarry (aligned V0 1 1).reverse 0=(g1+w1)/10 := by
    simp only [hV0Form,List.reverse_cons,exit_append,exitCarry,w1]
  have hK0Ne : K0≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hV0Exact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,List.length_nil] at hh
    omega
  obtain ⟨zK,E0,hK0Word⟩ : ∃ zK E0, K0=zK::E0 := by
    cases K0 with
    | nil => exact False.elim (hK0Ne rfl)
    | cons zK E0 => exact ⟨zK,E0,rfl⟩
  have hzKUpper : zK≤9 := by
    have hh : (zK+exitCarry E0.reverse 0)/10=0 := by
      simpa only [hK0Word,List.reverse_cons,exit_append,exitCarry]
        using hK0Reverse
    omega
  have hLastHead : g1%10+(6+(g1+w1)/10)=zK := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hV0Exact
    rw [hV0ImagePort,hV0Form,padded_scan_cons] at hh
    simpa only [hK0Word,List.headD_cons,Nat.add_zero] using hh
  have hLastForced : c=1 ∧ d=1 := by
    dsimp only [g1] at hLastHead
    omega
  obtain ⟨hcOne,hdOne⟩ := hLastForced
  have hDBorder : bounded (D++[10,13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hD x hx
    · have hValues : x=10 ∨ x=13 := by
        simpa only [List.mem_cons,List.mem_singleton] using hx
      rcases hValues with rfl | rfl <;> decide
  have hDBorderReverse : exitCarry (D++[10,13]).reverse 1=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,d] using hdOne
  have hExcess : Terminal16State (14::(D++[10,13])) 4 := by
    simpa only [hV0Word,hcOne,Nat.reduceAdd,List.cons_append] using hV0State
  exact terminal16_excess_reverse_impossible (D++[10,13]) 4
    hExcess hDBorder hDBorderReverse

#print axioms source_one_four_map_positive_tail_impossible
end B581U9SourceOnePositiveTailExclusion
end UniformCapLeftTailDynamics
