import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Literal phase36/38 coupling in the phase37-head11 branch.
The phase34-derived source head bound remains an explicit raw premise.
All complete words, own-image carries and terminal borders are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadElevenPhaseThirtySixThirtyEightCoupling

private theorem small_source_alignment
    (b q : Nat) (hb : b≤8) (hq : q≤1) :
    (b+1)/10=0 ∧ (b+1)%10=b+1 ∧ (b+q)%10=b+q ∧
      (b+1)+(b+q)=2*b+1+q := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem low_source_decimal
    (b q k : Nat) (hb0 : 6≤b) (hb8 : b≤8)
    (hq : q≤1) (hk : k≤1) (hDeficit : b=6 → q=1) :
    13≤2*b+1+q ∧ 2*b+1+q≤18 ∧
    (2*b+1+q+k)/10=1 ∧ (2*b+1+q)/10=1 ∧
    (2*b+1+q)%10+6=2*b-3+q ∧
    (2*b+1+q+k)%10=2*b-9+q+k ∧
    10≤2*b-3+q ∧ 2*b-3+q≤14 ∧
    (2*b-3+q=14 → b=8 ∧ q=1) := by
  have hCases : b=6 ∨ b=7 ∨ b=8 := by omega
  rcases hCases with hSix|hSeven|hEight
  · have hqOne : q=1 := hDeficit hSix
    subst b
    subst q
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · subst b
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · subst b
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem four_image_decimal (u : Nat) (hu : u≤1) :
    (4+u)/10=0 ∧ (4+u)%10=4+u := by
  constructor <;> omega

private theorem middle_head_reverse_one
    (x r : Nat) (hLow : 10≤x) (hHigh : x≤14) (hr : r≤1) :
    (x+r)/10=1 := by omega

private theorem state_one_positive_head_scalar
    (x r u : Nat) (hHigh : x≤11) (hr : r≤1) (hu : u≤1)
    (hReverse : (x+r)/10=1) (hExcess : x=11 → r=0) :
    ((x%10+(x+r)%10+1)%10)+(8+(x%10+(x+r)%10+u)/10)≤11 := by
  have hCases : x=9 ∨ x=10 ∨ x=11 := by omega
  rcases hCases with hNine|hTen|hEleven
  · subst x
    have hrOne : r=1 := by omega
    subst r
    omega
  · subst x
    omega
  · have hrZero : r=0 := hExcess hEleven
    subst x
    subst r
    omega

private theorem terminal_one_ten_thirteen_nonempty
    (C : List Nat) (hState : Terminal16State (C++[10,13]) 1) : C≠[] := by
  intro hNil
  have hFirst : Terminal16State [10,13] 1 := by
    simpa only [hNil,List.nil_append] using hState
  have hSecond : Terminal16State [13] 9 :=
    terminal16_normal_step [13] 1 10 hFirst (by decide) (by decide)
  have hThird : Terminal16State [] 4 :=
    terminal16_normal_step [] 9 13 hSecond (by decide) (by decide)
  have hBad : (16 : Nat)≤14 := (terminal16_head_bounds [] 4 hThird).2
  exact (by decide : ¬((16 : Nat)≤14)) hBad

private theorem state_one_positive_scan_head_le_eleven
    (C F : List Nat) (hC : bounded C)
    (hImage : bounded (aligned C 0 1))
    (hState : Terminal16State (C++[10,13]) 1)
    (hReverse : exitCarry C.reverse 1=1)
    (hMap : paddedScan (aligned C 0 1) 1 0
      (8+exitCarry (aligned C 0 1).reverse 0) 2=F++[4]) :
    F≠[] ∧ F.headD 0≤11 := by
  have hCNe := terminal_one_ten_thirteen_nonempty C hState
  have hFNe : F≠[] := by
    intro hNil
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,aligned_length] at hLength
    simp only [hNil,List.length_append,List.length_cons,List.length_nil] at hLength
    have hZero : C.length=0 := by omega
    exact hCNe (List.length_eq_zero.mp hZero)
  obtain ⟨x,D,hCWord⟩ : ∃ x D, C=x::D := by
    cases C with
    | nil => exact False.elim (hCNe rfl)
    | cons x D => exact ⟨x,D,rfl⟩
  obtain ⟨f,F0,hFWord⟩ : ∃ f F0, F=f::F0 := by
    cases F with
    | nil => exact False.elim (hFNe rfl)
    | cons f F0 => exact ⟨f,F0,rfl⟩
  have hD : bounded D := fun y hy => hC y
    (by rw [hCWord]; exact List.mem_cons_of_mem x hy)
  let r := exitCarry D.reverse 1
  have hr : r≤1 := exit_bound D.reverse 1 (by decide)
    (fun y hy => hD y (List.mem_reverse.mp hy))
  have hx : x≤11 := by
    have hh := (terminal16_head_bounds (C++[10,13]) 1 hState).2
    simpa only [hCWord,List.cons_append,List.headD_cons] using hh
  have hSource : (x+r)/10=1 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,r] using hReverse
  have hExcess : x=11 → r=0 := by
    intro hEleven
    by_cases hZero : r=0
    · exact hZero
    · have hOne : r=1 := by omega
      have hStateEleven : Terminal16State ((1+10)::(D++[10,13])) 1 := by
        simpa only [hCWord,hEleven,List.cons_append] using hState
      have hDPad : bounded (D++[10,13]) := by
        intro y hy
        rcases List.mem_append.mp hy with hy|hy
        · exact hD y hy
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with rfl|rfl <;> decide
      have hDReverse : exitCarry (D++[10,13]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,r] using hOne
      exact False.elim (terminal16_excess_reverse_impossible
        (D++[10,13]) 1 hStateEleven hDPad hDReverse)
  let g := x%10+(x+r)%10
  let G := aligned D (x/10) 1
  have hWord : aligned C 0 1=g::G := by
    simp only [hCWord,aligned_cons,Nat.add_zero,g,G,r]
  have hG : bounded G := fun y hy => hImage y
    (by rw [hWord]; exact List.mem_cons_of_mem g hy)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hImageReverse : exitCarry (aligned C 0 1).reverse 0=(g+u)/10 := by
    simp only [hWord,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+1)%10+(8+(g+u)/10)=f := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hImageReverse,hWord,padded_scan_cons,hFWord] at hh
    simpa only [List.cons_append,List.headD_cons] using hh
  have hScalar : (g+1)%10+(8+(g+u)/10)≤11 :=
    state_one_positive_head_scalar x r u hx hr hu hSource hExcess
  have hf : f≤11 := Eq.mp (congrArg (fun n : Nat => n≤11) hHead) hScalar
  refine ⟨hFNe,?_⟩
  simpa only [hFWord,List.headD_cons] using hf

structure HeadElevenPhase36Phase38Data (B E U : List Nat) : Prop where
  source_bounded : bounded B
  target37_bounded : bounded E
  image36_bounded : bounded (aligned B 1 1)
  image38_bounded : bounded (aligned (11::E) 1 0)
  source_nonempty : B≠[]
  source_reverse : exitCarry B.reverse 1=0
  source_head_upper : B.headD 0≤8
  source_state : Terminal16State (B++[10,13]) 7
  whole37_state : Terminal16State ((11::E)++[4,10]) 6
  phase36_map : paddedScan (aligned B 1 1) 0 0
    (5+exitCarry (aligned B 1 1).reverse 0) 2=E++[4]
  phase38_map : phase38Scan (aligned (11::E) 1 0) 0
    (3+exitCarry (aligned (11::E) 1 0).reverse 0)=U
  source_cut : ∃ b C q k, B=b::C ∧ q=exitCarry C.reverse 1 ∧
    k=exitCarry (aligned C 0 1).reverse 0 ∧
    6≤b ∧ b≤8 ∧ q≤1 ∧ k≤1 ∧ (b=6 → q=1) ∧
    bounded C ∧ bounded (aligned C 0 1) ∧
    aligned B 1 1=(2*b+1+q)::aligned C 0 1 ∧
    E=(2*b-3+q)::E.tail ∧
    paddedScan (aligned C 0 1) 1 0 (2*b-9+q+k) 2=E.tail++[4]
  target37_nonempty : E≠[]
  target37_head_lower : 10≤E.headD 0
  target37_head_upper : E.headD 0≤14
  target37_reverse : exitCarry E.reverse 0=1
  target37_state : Terminal16State (E++[4,10]) 5
  image38_word : aligned (11::E) 1 0=4::aligned E 1 0
  image38_reverse : exitCarry (aligned (11::E) 1 0).reverse 0=0
  image38_tail_bounded : bounded (aligned E 1 0)
  word39 : U=7::U.tail
  target39_nonempty : U≠[]
  phase38_tail_map : phase38Scan (aligned E 1 0) 0
    (4+exitCarry (aligned E 1 0).reverse 0)=U.tail
  tail39_state : Terminal16State (U.tail++[16]) 4
  fourteen : E.headD 0=14 →
    B=8::B.tail ∧ exitCarry B.tail.reverse 1=1 ∧
    Terminal16State (B.tail++[10,13]) 1 ∧
    paddedScan (aligned B.tail 0 1) 1 0
      (8+exitCarry (aligned B.tail 0 1).reverse 0) 2=E.tail++[4] ∧
    E.tail≠[] ∧ 8≤E.tail.headD 0 ∧ E.tail.headD 0≤11 ∧
    Terminal16State (E.tail++[4,10]) 9

theorem phase36_phase38_head_eleven_coupling
    (B E U : List Nat)
    (hB : bounded B) (hE : bounded E)
    (hImage36 : bounded (aligned B 1 1))
    (hImage38 : bounded (aligned (11::E) 1 0))
    (hBNe : B≠[]) (hBReverse : exitCarry B.reverse 1=0)
    (hBHead : B.headD 0≤8)
    (hBState : Terminal16State (B++[10,13]) 7)
    (hZState : Terminal16State ((11::E)++[4,10]) 6)
    (hMap36 : paddedScan (aligned B 1 1) 0 0
      (5+exitCarry (aligned B 1 1).reverse 0) 2=E++[4])
    (hMap38 : phase38Scan (aligned (11::E) 1 0) 0
      (3+exitCarry (aligned (11::E) 1 0).reverse 0)=U) :
    HeadElevenPhase36Phase38Data B E U := by
  obtain ⟨b,C,hBWord⟩ : ∃ b C, B=b::C := by
    cases B with
    | nil => exact False.elim (hBNe rfl)
    | cons b C => exact ⟨b,C,rfl⟩
  have hC : bounded C := fun x hx => hB x
    (by rw [hBWord]; exact List.mem_cons_of_mem b hx)
  have hb8 : b≤8 := by simpa only [hBWord,List.headD_cons] using hBHead
  have hbLower : 7≤b+1 := by
    have hh := (terminal16_head_bounds (B++[10,13]) 7 hBState).1
    simpa only [hBWord,List.cons_append,List.headD_cons] using hh
  have hb6 : 6≤b := Nat.le_of_succ_le_succ hbLower
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hDeficit : b=6 → q=1 := by
    intro hSix
    by_cases hZero : q=0
    · have hState : Terminal16State ((7-1)::(C++[10,13])) 7 := by
        simpa only [hBWord,hSix,List.cons_append] using hBState
      have hReverse : exitCarry (C++[10,13]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,q] using hZero
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (C++[10,13]) 7 (by decide) hState hReverse)
    · omega
  obtain ⟨hForwardB,hModB,hModBq,hSumB⟩ := small_source_alignment b q hb8 hq
  let g := 2*b+1+q
  let G := aligned C 0 1
  have hImageWord : aligned B 1 1=g::G := by
    rw [hBWord,aligned_cons]
    change ((b+1)%10+(b+q)%10)::aligned C ((b+1)/10) 1=g::G
    simpa only [hForwardB,hModB,hModBq,hSumB,g,G]
  have hG : bounded G := fun x hx => hImage36 x
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hx)
  let k := exitCarry G.reverse 0
  have hk : k≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  obtain ⟨hgLower,hgUpper,hImageQuotient,hForwardG,hHeadG,hPadG,
    hyLower,hyUpper,hFourteen⟩ := low_source_decimal b q k hb6 hb8 hq hk hDeficit
  let y := 2*b-3+q
  have hWholeReverse : exitCarry (aligned B 1 1).reverse 0=1 := by
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,g,k]
      using hImageQuotient
  have hFull36 :
      y::paddedScan G 1 0 (2*b-9+q+k) 2=E++[4] := by
    have hh := hMap36
    rw [hWholeReverse,hImageWord,padded_scan_cons] at hh
    change (g%10+6)::paddedScan G (g/10) 0 ((g+k)%10) 2=E++[4] at hh
    simpa only [g,y,hForwardG,hHeadG,hPadG] using hh
  have hENe : E≠[] := by
    intro hNil
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull36
    have hFour : y=4 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    have hBad : (10 : Nat)≤4 :=
      Eq.mp (congrArg (fun n : Nat => 10≤n) hFour) hyLower
    exact (by decide : ¬((10 : Nat)≤4)) hBad
  obtain ⟨e,F,hEWord⟩ : ∃ e F, E=e::F := by
    cases E with
    | nil => exact False.elim (hENe rfl)
    | cons e F => exact ⟨e,F,rfl⟩
  have hCons : y::paddedScan G 1 0 (2*b-9+q+k) 2=e::(F++[4]) := by
    simpa only [hEWord,List.cons_append] using hFull36
  have hHead : y=e := (List.cons.inj hCons).1
  have hETail : E.tail=F := congrArg List.tail hEWord
  have hECanonical : E=y::E.tail := by
    simp only [hEWord,List.tail_cons,hHead]
  have hEHead : E.headD 0=y := by
    simpa only [List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) hECanonical
  have hResidual36 : paddedScan G 1 0 (2*b-9+q+k) 2=E.tail++[4] :=
    (List.cons.inj hCons).2.trans
      (congrArg (fun L : List Nat => L++[4]) hETail.symm)
  have hELow : 10≤E.headD 0 :=
    Eq.mp (congrArg (fun n : Nat => 10≤n) hEHead.symm) hyLower
  have hEHigh : E.headD 0≤14 :=
    Eq.mp (congrArg (fun n : Nat => n≤14) hEHead.symm) hyUpper
  have hF : bounded F := fun x hx => hE x
    (by rw [hEWord]; exact List.mem_cons_of_mem e hx)
  have hFBit : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have heLow : 10≤e := Eq.mp (congrArg (fun n : Nat => 10≤n) hHead) hyLower
  have heHigh : e≤14 := Eq.mp (congrArg (fun n : Nat => n≤14) hHead) hyUpper
  have hEQuotient := middle_head_reverse_one e (exitCarry F.reverse 0)
    heLow heHigh hFBit
  have hEReverse : exitCarry E.reverse 0=1 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry] using hEQuotient
  have hEState : Terminal16State (E++[4,10]) 5 := by
    have hState : Terminal16State (11::(E++[4,10])) 6 := by
      simpa only [List.cons_append] using hZState
    exact terminal16_normal_step (E++[4,10]) 6 11 hState (by decide) (by decide)
  let H := aligned E 1 0
  have hImage38Word : aligned (11::E) 1 0=4::H := by
    simp only [aligned_cons,hEReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,H]
  have hH : bounded H := fun x hx => hImage38 x
    (by rw [hImage38Word]; exact List.mem_cons_of_mem 4 hx)
  let u := exitCarry H.reverse 0
  have hu : u≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  obtain ⟨hFourDiv,hFourMod⟩ := four_image_decimal u hu
  have hImage38Reverse : exitCarry (aligned (11::E) 1 0).reverse 0=0 := by
    simpa only [hImage38Word,List.reverse_cons,exit_append,exitCarry,u]
      using hFourDiv
  have hFull38 : 7::phase38Scan H 0 (4+u)=U := by
    have hh := hMap38
    rw [hImage38Reverse,hImage38Word,phase38_scan_cons] at hh
    change 7::phase38Scan H 0 ((4+u)%10)=U at hh
    simpa only [hFourMod] using hh
  have hTail38 : phase38Scan H 0 (4+u)=U.tail := by
    simpa only [List.tail_cons] using congrArg List.tail hFull38
  have hUWord : U=7::U.tail :=
    hFull38.symm.trans (congrArg (fun L : List Nat => 7::L) hTail38)
  have hUNe : U≠[] := by
    intro hNil
    have hh : 7::U.tail=[] := hUWord.symm.trans hNil
    cases hh
  have hPaddedTail : U.tail=paddedScan H 0 0 (4+u) 8 := by
    simpa only [phase38Scan,paddedScan] using hTail38.symm
  have hTailState : Terminal16State (U.tail++[16]) 4 := by
    have hh := padded_terminal16_state H U.tail 0 0 (4+u) 8 4
      hH (by decide) (by decide) (by decide) (by rfl) hPaddedTail
    simpa only [Nat.reduceAdd] using hh
  have hAtFourteen : E.headD 0=14 →
      B=8::B.tail ∧ exitCarry B.tail.reverse 1=1 ∧
      Terminal16State (B.tail++[10,13]) 1 ∧
      paddedScan (aligned B.tail 0 1) 1 0
        (8+exitCarry (aligned B.tail 0 1).reverse 0) 2=E.tail++[4] ∧
      E.tail≠[] ∧ 8≤E.tail.headD 0 ∧ E.tail.headD 0≤11 ∧
      Terminal16State (E.tail++[4,10]) 9 := by
    intro hFourteenHead
    have hy14 : y=14 := hEHead.symm.trans hFourteenHead
    obtain ⟨hbEight,hqOne⟩ := hFourteen hy14
    have hBTail : B.tail=C := congrArg List.tail hBWord
    have hB8Word : B=8::B.tail := by
      simp only [hBWord,hbEight,List.tail_cons]
    have hState8 : Terminal16State (8::(C++[10,13])) 7 := by
      simpa only [hBWord,hbEight,List.cons_append] using hBState
    have hCState : Terminal16State (C++[10,13]) 1 :=
      terminal16_normal_step (C++[10,13]) 7 8 hState8 (by decide) (by decide)
    have hResidual : paddedScan (aligned C 0 1) 1 0
        (8+exitCarry (aligned C 0 1).reverse 0) 2=E.tail++[4] := by
      simpa only [hbEight,hqOne,Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd,G,k]
        using hResidual36
    have hBound := state_one_positive_scan_head_le_eleven C E.tail
      hC hG hCState hqOne hResidual
    have hE14Word : E=14::E.tail :=
      hECanonical.trans (congrArg (fun n : Nat => n::E.tail) hy14)
    have hState14 : Terminal16State (14::(E.tail++[4,10])) 5 := by
      have hh := Eq.mp (congrArg
        (fun L : List Nat => Terminal16State (L++[4,10]) 5) hE14Word) hEState
      simpa only [List.cons_append] using hh
    have hTailNine : Terminal16State (E.tail++[4,10]) 9 :=
      terminal16_normal_step (E.tail++[4,10]) 5 14 hState14 (by decide) (by decide)
    have hTailLow : 8≤E.tail.headD 0 := by
      obtain ⟨f,F0,hFWord⟩ : ∃ f F0, E.tail=f::F0 :=
        List.exists_cons_of_ne_nil hBound.1
      have hh : 9≤f+1 := by
        have hx := (terminal16_head_bounds (E.tail++[4,10]) 9 hTailNine).1
        simpa only [hFWord,List.cons_append,List.headD_cons] using hx
      have hf : 8≤f := Nat.le_of_succ_le_succ hh
      simpa only [hFWord,List.headD_cons] using hf
    have hBTailReverse : exitCarry B.tail.reverse 1=1 :=
      Eq.mp (congrArg (fun L : List Nat => exitCarry L.reverse 1=1) hBTail.symm) hqOne
    have hBTailState : Terminal16State (B.tail++[10,13]) 1 :=
      Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++[10,13]) 1)
        hBTail.symm) hCState
    have hBTailMap : paddedScan (aligned B.tail 0 1) 1 0
        (8+exitCarry (aligned B.tail 0 1).reverse 0) 2=E.tail++[4] :=
      Eq.mp (congrArg (fun L : List Nat => paddedScan (aligned L 0 1) 1 0
        (8+exitCarry (aligned L 0 1).reverse 0) 2=E.tail++[4]) hBTail.symm)
        hResidual
    exact ⟨hB8Word,hBTailReverse,hBTailState,hBTailMap,
      hBound.1,hTailLow,hBound.2,hTailNine⟩
  refine
    { source_bounded := hB
      target37_bounded := hE
      image36_bounded := hImage36
      image38_bounded := hImage38
      source_nonempty := hBNe
      source_reverse := hBReverse
      source_head_upper := hBHead
      source_state := hBState
      whole37_state := hZState
      phase36_map := hMap36
      phase38_map := hMap38
      source_cut := ?_
      target37_nonempty := hENe
      target37_head_lower := hELow
      target37_head_upper := hEHigh
      target37_reverse := hEReverse
      target37_state := hEState
      image38_word := hImage38Word
      image38_reverse := hImage38Reverse
      image38_tail_bounded := hH
      word39 := hUWord
      target39_nonempty := hUNe
      phase38_tail_map := hTail38
      tail39_state := hTailState
      fourteen := hAtFourteen }
  exact ⟨b,C,q,k,hBWord,rfl,rfl,hb6,hb8,hq,hk,hDeficit,
    hC,hG,hImageWord,hECanonical,hResidual36⟩

end B581DHeadElevenPhaseThirtySixThirtyEightCoupling
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHeadElevenPhaseThirtySixThirtyEightCoupling.phase36_phase38_head_eleven_coupling
