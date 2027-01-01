import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive

/-! Complete SAME-word recurrence in the remaining third17 carry-one arm.
All three following bits are canonical outlets of retained physical tails.
The phase60 target remains 5::Q61; no literal head-nine shortcut is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeThreeSixtySources PhaseFortyThreeTwoFiftyFive
open PhaseFortyThreeTwoSixty PhaseSixtyFiveTwelveForced
open PhaseFiftyThreeSeventeenFollowingPositive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace PhaseFiftyThreeSeventeenLateRecurrence

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons a A =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

structure SeventeenLateRecurrenceData
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (delta eps rho : Nat) : Prop where
  earlier : SeventeenFollowingPositiveData Q C
  phase54 : Q 54=(11::15::aligned C 1 1)++[2]
  phase55 : Q 55=11::8::D
  phase56 : Q 56=3::(17+delta)::aligned D 0 0
  phase57 : Q 57=8::(11+delta)::E
  phase58 : Q 58=17::(2+2*delta+eps)::aligned E 1 1
  phase59 : Q 59=14::(10+2*delta+eps)::F
  phase60 : Q 60=9::(1+4*delta+2*eps+rho)::aligned F 1 1
  phase61 : Q 61=(11+4*delta+2*eps+rho)::K
  canonical55 : D=(Q 55).drop 2
  canonical57 : E=(Q 57).drop 2
  canonical59 : F=(Q 59).drop 2
  canonical61 : K=(Q 61).tail
  first_bounded : bounded D
  second_bounded : bounded E
  third_bounded : bounded F
  final_bounded : bounded K
  image54_bounded : bounded (aligned C 1 1)
  image56_bounded : bounded (aligned D 0 0)
  image58_bounded : bounded (aligned E 1 1)
  image60_bounded : bounded (aligned F 1 1)
  first_port : delta=exitCarry D.reverse 0
  second_port : eps=exitCarry E.reverse 1
  third_port : rho=exitCarry F.reverse 1
  first_bit : delta≤1
  second_bit : eps≤1
  third_bit : rho≤1
  final_nonempty : K≠[]
  first_state : Terminal16State (D++[10]) 6
  second_state : Terminal16State (E++[16,16]) (8+delta)
  third_state : Terminal16State (F++[10,13]) (2+2*delta+eps)
  final_state : Terminal16State (K++[10]) (1+4*delta+2*eps+rho)
  residual54 : paddedScan (aligned C 1 1) 1 0
    (5+exitCarry (aligned C 1 1).reverse 0) 2=D
  residual56 : paddedScan (aligned D 0 0) 1 0
    (7+delta+exitCarry (aligned D 0 0).reverse 0) 8=E++[16]
  residual58 : paddedScan (aligned E 1 1) 0 1
    (2+2*delta+eps+exitCarry (aligned E 1 1).reverse 1) 4=F++[10]
  residual60 : paddedScan (aligned F 1 1) 0 0
    (1+4*delta+2*eps+rho+exitCarry (aligned F 1 1).reverse 0) 2=K
  positive_third_correlation : rho=1 → delta=1 ∧ eps=1
  head_cases : (Q 61).headD 0=11 ∨ (Q 61).headD 0=13 ∨
    (Q 61).headD 0=15 ∨ (Q 61).headD 0=17 ∨ (Q 61).headD 0=18

theorem phase53_seventeen_positive_late_recurrence
    (Q : Nat → List Nat) (C : List Nat)
    (h : SeventeenFollowingPositiveData Q C) :
    ∃ D E F K delta eps rho, SeventeenLateRecurrenceData Q C D E F K delta eps rho := by
  have hSixty := h.sixty
  have hLater := h.later
  have hHeads := h.heads
  have h53 := h.word53
  have hCpositive := h.reverse_tail
  obtain ⟨z0,s,t,q0,a0,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49S,h50S,h51S,h52S,h53S,hS0,h54,h55,h56,hR0,hX0,hJ0,hY0,hSBound,
    hT0,hTne,hV0,hB0,hBne,ht,hq0,hSReverse,hTForward,hBForward,hVDef,
    haRelation,hd0,hMap54,hLength54,hMap50S,hMap52S,hSixtyRows,hRows52,hRows50⟩ :=
    hSixty
  have hST : s::T0=5::17::C := by
    have hh := congrArg List.tail (h53S.symm.trans h53)
    simpa only [hS0,List.cons_append,List.nil_append,List.tail_cons] using hh
  have hs5 : s=5 := (List.cons.inj hST).1
  have hTword : T0=17::C := (List.cons.inj hST).2
  have hValues : t=1 ∧ q0=0 ∧ a0=11 ∧ d0=3 := by
    rcases hSixtyRows with h0|h1|h2|h3 <;> omega
  have ha11 : a0=11 := hValues.2.2.1
  have hd3 : d0=3 := hValues.2.2.2
  let G := aligned C 1 1
  have hVword : V0=15::G := by
    have hh : aligned (17::C) 0 1=15::G := by
      simpa only [hCpositive,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,G] using
        aligned_cons 17 C 0 1
    exact hVDef.trans ((congrArg (fun W : List Nat => aligned W 0 1) hTword).trans hh)
  have hG : bounded G := fun x hx => hV0 x
    (by rw [hVword]; exact List.mem_cons_of_mem 15 hx)
  have hGbit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hVReverse : exitCarry V0.reverse 0=1 := by
    rw [hVword,List.reverse_cons,exit_append]
    change (15+exitCarry G.reverse 0)/10=1
    omega
  have hBMap : paddedScan V0 1 0 2 2=B0 := by
    change paddedScan (a0::V0) 1 0
      (8+exitCarry (a0::V0).reverse 0) 2=a0::B0 at hMap54
    have hh := congrArg List.tail hMap54
    rw [ha11,padded_scan_cons] at hh
    simp only [List.tail_cons] at hh
    change paddedScan V0 1 0 ((11+exitCarry V0.reverse 0)%10) 2=B0 at hh
    simpa only [hVReverse,Nat.reduceAdd,Nat.reduceMod] using hh
  obtain ⟨b,D,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b=8 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hBMap
    rw [hVword,padded_scan_cons,hBword] at hh
    simp only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  subst b
  have hD : bounded D := fun x hx => hB0 x
    (by rw [hBword]; exact List.mem_cons_of_mem 8 hx)
  let delta := exitCarry D.reverse 0
  have hDelta : delta≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hResidual54 : paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=D := by
    have hh := congrArg List.tail hBMap
    rw [hVword,padded_scan_cons,hBword] at hh
    simp only [List.tail_cons] at hh
    change paddedScan G 1 0 ((15+exitCarry G.reverse 0)%10) 2=D at hh
    have hm : (15+exitCarry G.reverse 0)%10=5+exitCarry G.reverse 0 := by omega
    simpa only [hm] using hh
  obtain ⟨hEdges,h56Bound,h57Bound,h58Bound,h59Bound,h60Bound,h61Bound,
    hMap56,h57Forward,h57Reverse,h58Aligned,hMap58,h59Forward,h59Reverse,
    h60Aligned,hMap60⟩ := hLater
  have hHead56 : (Q 56).headD 0=3 := by
    simp only [h56,hd3,List.headD_cons]
  have hHeadRows :
      (Q 57).headD 0=8 ∧ exitCarry (Q 57).tail.reverse 1=1 ∧
      (Q 59).headD 0=14 ∧ exitCarry (Q 59).tail.reverse 1=1 ∧
      (Q 60).headD 0=9 ∧ exitCarry (Q 60).tail.reverse 0=0 := by
    rcases hHeads with h0|h1|h2 <;> omega
  let J56 := aligned D 0 0
  have hBImage : aligned B0 1 0=(17+delta)::J56 := by
    rw [hBword,aligned_cons]
    change ((8+1)%10+(8+delta)%10)::aligned D ((8+1)/10) 0=
      (17+delta)::J56
    have hm : (8+delta)%10=8+delta := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J56] <;>
      congr 1 <;> omega
  have h56Word : Q 56=3::(17+delta)::J56 := by
    simpa only [hd3,hBImage] using h56
  have hJ56 : bounded J56 := fun x hx => h56Bound x
    (by rw [h56Word]; exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem (17+delta) hx))
  have hJ56bit : exitCarry J56.reverse 0≤1 := exit_bound J56.reverse 0 (by decide)
    (fun x hx => hJ56 x (List.mem_reverse.mp hx))
  have hTail56Reverse : exitCarry ((17+delta)::J56).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (17+delta+exitCarry J56.reverse 0)/10=1
    omega
  have h56Reverse : exitCarry (Q 56).reverse 0=0 := by
    rw [h56Word,List.reverse_cons,exit_append]
    change (3+exitCarry ((17+delta)::J56).reverse 0)/10=0
    simpa only [hTail56Reverse,Nat.reduceAdd,Nat.reduceDiv]
  have h57Word0 : Q 57=8::(Q 57).tail :=
    head_word (Q 57) 8 (by decide) hHeadRows.1
  have hFull56 : paddedScan (Q 56) 1 0 4 8=Q 57++[16] := by
    change paddedScan (Q 56) 1 0 (4+exitCarry (Q 56).reverse 0) 8=Q 57++[16] at hMap56
    simpa only [h56Reverse,Nat.add_zero] using hMap56
  have hTail56 : paddedScan ((17+delta)::J56) 0 0 4 8=(Q 57).tail++[16] := by
    have hh := congrArg List.tail hFull56
    rw [h56Word,padded_scan_cons,h57Word0] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan ((17+delta)::J56) 0 0
      ((3+exitCarry ((17+delta)::J56).reverse 0)%10) 8=(Q 57).tail++[16] at hh
    simpa only [hTail56Reverse,Nat.reduceAdd,Nat.reduceMod] using hh
  have h57TailNe : (Q 57).tail≠[] := by
    intro hn
    have hh := congrArg List.length hTail56
    simp only [padded_scan_length,hn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨a57,E,h57TailWord⟩ := List.exists_cons_of_ne_nil h57TailNe
  have ha57 : a57=11+delta := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail56
    rw [padded_scan_cons,h57TailWord] at hh
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hh
    have hm : (17+delta)%10=7+delta := by omega
    rw [hm] at hh
    omega
  have h57Word : Q 57=8::(11+delta)::E := by
    simpa only [h57TailWord,ha57] using h57Word0
  have hE : bounded E := fun x hx => h57Bound x
    (by rw [h57Word]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem (11+delta) hx))
  let eps := exitCarry E.reverse 1
  have hEps : eps≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hEQuot : (11+delta+eps)/10=1 := by
    have hh := hHeadRows.2.1
    simpa only [h57Word,List.tail_cons,List.reverse_cons,exit_append,exitCarry,eps] using hh

  have hResidual56 : paddedScan J56 1 0
      (7+delta+exitCarry J56.reverse 0) 8=E++[16] := by
    have hh := congrArg List.tail hTail56
    have hl : (17+delta)/10=1 := by omega
    rw [padded_scan_cons,h57Word] at hh
    simp only [List.tail_cons,List.cons_append,Nat.add_zero,hl] at hh
    change paddedScan J56 1 0 ((17+delta+exitCarry J56.reverse 0)%10) 8=E++[16] at hh
    have hm : (17+delta+exitCarry J56.reverse 0)%10=
        7+delta+exitCarry J56.reverse 0 := by omega
    simpa only [hm] using hh
  let k := 2+2*delta+eps
  let J58 := aligned E 1 1
  have hk : k≤5 := by dsimp only [k]; omega
  have hInner58 : aligned ((11+delta)::E) 0 1=k::J58 := by
    rw [aligned_cons]
    change ((11+delta)%10+(11+delta+eps)%10)::
      aligned E ((11+delta)/10) 1=k::J58
    have hm1 : (11+delta)%10=1+delta := by omega
    have hm2 : (11+delta+eps)%10=1+delta+eps := by omega
    have hl : (11+delta)/10=1 := by omega
    rw [hm1,hm2,hl]
    change (1+delta+(1+delta+eps))::J58=k::J58
    congr 1 <;> dsimp only [k] <;> omega
  have hTail57Reverse : exitCarry ((11+delta)::E).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,eps] using hEQuot
  have h58Word : Q 58=17::k::J58 := by
    have hh : aligned (8::(11+delta)::E) 0 1=17::k::J58 := by
      rw [aligned_cons]
      simpa only [hTail57Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hInner58]
    exact h58Aligned.trans ((congrArg (fun W : List Nat => aligned W 0 1) h57Word).trans hh)
  have hJ58 : bounded J58 := fun x hx => h58Bound x
    (by rw [h58Word]; exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem k hx))
  let j := exitCarry J58.reverse 1
  have hj : j≤1 := exit_bound J58.reverse 1 (by decide)
    (fun x hx => hJ58 x (List.mem_reverse.mp hx))
  have hTail58Reverse : exitCarry (k::J58).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (k+j)/10=0
    omega
  have h58Reverse : exitCarry (Q 58).reverse 1=1 := by
    rw [h58Word,List.reverse_cons,exit_append]
    change (17+exitCarry (k::J58).reverse 1)/10=1
    simpa only [hTail58Reverse,Nat.reduceAdd,Nat.reduceDiv]

  have hFull58 : paddedScan (Q 58) 1 1 6 4=Q 59++[10] := by
    change paddedScan (Q 58) 1 1 (5+exitCarry (Q 58).reverse 1) 4=Q 59++[10] at hMap58
    simpa only [h58Reverse,Nat.reduceAdd] using hMap58
  have h59Word0 : Q 59=14::(Q 59).tail :=
    head_word (Q 59) 14 (by decide) hHeadRows.2.2.1
  have hTail58 : paddedScan (k::J58) 1 1 7 4=(Q 59).tail++[10] := by
    have hh := congrArg List.tail hFull58
    rw [h58Word,padded_scan_cons,h59Word0] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan (k::J58) 1 1
      ((17+exitCarry (k::J58).reverse 1)%10) 4=(Q 59).tail++[10] at hh
    simpa only [hTail58Reverse,Nat.reduceAdd,Nat.reduceMod] using hh
  have h59TailNe : (Q 59).tail≠[] := by
    intro hn
    have hh := congrArg List.length hTail58
    simp only [padded_scan_length,hn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨f,F,h59TailWord⟩ := List.exists_cons_of_ne_nil h59TailNe
  have hf : f=10+2*delta+eps := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail58
    rw [padded_scan_cons,h59TailWord] at hh
    simp only [List.cons_append,List.headD_cons] at hh
    have hm : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hh
    dsimp only [k] at hh
    omega
  have h59Word : Q 59=14::(10+2*delta+eps)::F := by
    simpa only [h59TailWord,hf] using h59Word0
  have hF : bounded F := fun x hx => h59Bound x
    (by rw [h59Word]; exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem (10+2*delta+eps) hx))
  let rho := exitCarry F.reverse 1
  have hRho : rho≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hResidual58 : paddedScan J58 0 1 (k+j) 4=F++[10] := by
    have hh := congrArg List.tail hTail58
    have hl : (k+1)/10=0 := by omega
    have hm : (k+j)%10=k+j := Nat.mod_eq_of_lt (by omega)
    rw [padded_scan_cons,h59Word] at hh
    simp only [List.tail_cons,List.cons_append,hl] at hh
    change paddedScan J58 0 1 ((k+j)%10) 4=F++[10] at hh
    simpa only [hm] using hh
  let z := 1+4*delta+2*eps+rho
  have hzlo : 1≤z := by dsimp only [z]; omega
  have hzhi : z≤8 := by dsimp only [z]; omega
  let J60 := aligned F 1 1
  have hInner60 : aligned ((10+2*delta+eps)::F) 1 1=z::J60 := by
    rw [aligned_cons]
    change ((10+2*delta+eps+1)%10+(10+2*delta+eps+rho)%10)::
      aligned F ((10+2*delta+eps+1)/10) 1=z::J60
    have hm1 : (10+2*delta+eps+1)%10=1+2*delta+eps := by omega
    have hm2 : (10+2*delta+eps+rho)%10=2*delta+eps+rho := by omega
    have hl : (10+2*delta+eps+1)/10=1 := by omega
    rw [hm1,hm2,hl]
    change (1+2*delta+eps+(2*delta+eps+rho))::J60=z::J60
    congr 1 <;> dsimp only [z] <;> omega
  have hTail59Reverse : exitCarry ((10+2*delta+eps)::F).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+2*delta+eps+rho)/10=1
    omega
  have h60Word : Q 60=9::z::J60 := by
    have hh : aligned (14::(10+2*delta+eps)::F) 0 1=9::z::J60 := by
      rw [aligned_cons]
      simpa only [hTail59Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hInner60]
    exact h60Aligned.trans ((congrArg (fun W : List Nat => aligned W 0 1) h59Word).trans hh)
  have hJ60 : bounded J60 := fun x hx => h60Bound x
    (by rw [h60Word]; exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem z hx))
  let w := exitCarry J60.reverse 0
  have hw : w≤1 := exit_bound J60.reverse 0 (by decide)
    (fun x hx => hJ60 x (List.mem_reverse.mp hx))
  have hTail60Reverse : exitCarry (z::J60).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (z+w)/10=0
    omega
  have h60Reverse : exitCarry (Q 60).reverse 0=0 := by
    rw [h60Word,List.reverse_cons,exit_append]
    change (9+exitCarry (z::J60).reverse 0)/10=0
    simpa only [hTail60Reverse,Nat.reduceAdd,Nat.reduceDiv]
  have hFull60 : paddedScan (Q 60) 1 0 5 2=5::Q 61 := by
    change paddedScan (Q 60) 1 0 (5+exitCarry (Q 60).reverse 0) 2=5::Q 61 at hMap60
    simpa only [h60Reverse,Nat.add_zero] using hMap60
  have hTail60 : paddedScan (z::J60) 1 0 9 2=Q 61 := by
    have hh := congrArg List.tail hFull60
    rw [h60Word,padded_scan_cons] at hh
    simp only [List.tail_cons] at hh
    change paddedScan (z::J60) 1 0
      ((9+exitCarry (z::J60).reverse 0)%10) 2=Q 61 at hh
    simpa only [hTail60Reverse,Nat.reduceAdd,Nat.reduceMod] using hh

  have hHead61 : (Q 61).headD 0=10+z := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail60
    rw [padded_scan_cons] at hh
    simp only [List.headD_cons] at hh
    have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hh
    omega
  let K := (Q 61).tail
  have h61Word : Q 61=(10+z)::K :=
    head_word (Q 61) (10+z) (by omega) hHead61
  have hK : bounded K := fun x hx => h61Bound x
    (by rw [h61Word]; exact List.mem_cons_of_mem (10+z) hx)
  have hResidual60 : paddedScan J60 0 0 (z+w) 2=K := by
    have hh := congrArg List.tail hTail60
    have hl : (z+1)/10=0 := by omega
    have hm : (z+w)%10=z+w := Nat.mod_eq_of_lt (by omega)
    rw [padded_scan_cons,h61Word] at hh
    simp only [List.tail_cons,hl] at hh
    change paddedScan J60 0 0 ((z+w)%10) 2=K at hh
    simpa only [hm] using hh
  have hKne : K≠[] := by
    intro hn
    have hh := congrArg List.length hResidual60
    simp only [padded_scan_length,hn,List.length_nil] at hh
    omega
  have hDState : Terminal16State (D++[10]) 6 := by
    have hh := padded_terminal16_state G D 1 0
      (5+exitCarry G.reverse 0) 2 6 hG
      (by decide) (by decide) (by decide) (by omega) hResidual54.symm
    simpa only [Nat.reduceAdd] using hh
  have hEState : Terminal16State (E++[16,16]) (8+delta) := by
    have hh := padded_terminal16_state J56 (E++[16]) 1 0
      (7+delta+exitCarry J56.reverse 0) 8 (8+delta) hJ56
      (by decide) (by decide) (by decide) (by omega) hResidual56.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hFState : Terminal16State (F++[10,13]) k := by
    have hh := padded_terminal16_state J58 (F++[10]) 0 1
      (k+j) 4 k hJ58
      (by decide) (by decide) (by decide) (by rfl) hResidual58.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hKState : Terminal16State (K++[10]) z := by
    have hh := padded_terminal16_state J60 K 0 0 (z+w) 2 z hJ60
      (by decide) (by decide) (by decide) (by rfl) hResidual60.symm
    simpa only [Nat.reduceAdd] using hh
  have hFront : 10+z=11+4*delta+2*eps+rho := by
    dsimp only [z]
    omega
  have hActualHead : (Q 61).headD 0=11+4*delta+2*eps+rho :=
    hHead61.trans hFront
  obtain ⟨A65,B67,hCollar,hCases⟩ :=
    phase61_high_head_cases Q h.returning (by omega)
  have hCorrelation : rho=1 → delta=1 ∧ eps=1 := by
    intro hr
    rcases hCases with h11|h13|h15|h17|h18 <;> omega
  refine ⟨D,E,F,K,delta,eps,rho,?_⟩
  refine {
    earlier := h
    phase54 := ?_
    phase55 := ?_
    phase56 := ?_
    phase57 := h57Word
    phase58 := ?_
    phase59 := h59Word
    phase60 := ?_
    phase61 := ?_
    canonical55 := ?_
    canonical57 := ?_
    canonical59 := ?_
    canonical61 := rfl
    first_bounded := hD
    second_bounded := hE
    third_bounded := hF
    final_bounded := hK
    image54_bounded := hG
    image56_bounded := hJ56
    image58_bounded := hJ58
    image60_bounded := hJ60
    first_port := rfl
    second_port := rfl
    third_port := rfl
    first_bit := hDelta
    second_bit := hEps
    third_bit := hRho
    final_nonempty := hKne
    first_state := hDState
    second_state := hEState
    third_state := hFState
    final_state := hKState
    residual54 := hResidual54
    residual56 := hResidual56
    residual58 := hResidual58
    residual60 := hResidual60
    positive_third_correlation := hCorrelation
    head_cases := hCases }
  · simpa only [ha11,hVword,G] using h54
  · simpa only [ha11,hBword] using h55
  · simpa only [J56] using h56Word
  · simpa only [k,J58] using h58Word
  · simpa only [z,J60] using h60Word
  · simpa only [hFront] using h61Word
  · simp only [h55,ha11,hBword,List.drop_succ_cons,List.drop_zero]
  · simp only [h57Word,List.drop_succ_cons,List.drop_zero]
  · simp only [h59Word,List.drop_succ_cons,List.drop_zero]

#print axioms phase53_seventeen_positive_late_recurrence
end PhaseFiftyThreeSeventeenLateRecurrence
end UniformCapLeftTailDynamics
