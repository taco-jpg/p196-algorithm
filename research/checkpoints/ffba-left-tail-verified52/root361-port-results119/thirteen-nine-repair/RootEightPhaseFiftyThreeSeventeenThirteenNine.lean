import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierState

/-! The SAME head17 trace and its actual C53 head13 determine a complete
following carry chain. The literal phase52 state excludes the zero
following D55 outlet. Full54/56/58 then force E57 head16 and F59 head9.
All residual words and all inherited records remain unchanged.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenMiddlePortObstruction
open PhaseFiftyThreeSeventeenEarlierState
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenThirteenNine

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem positive_head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil =>
    have hz : (0:Nat)=n := hh
    omega
  | cons w T =>
    have hw : w=n := hh
    simpa only [List.tail_cons] using congrArg (fun a : Nat => a::T) hw

private theorem zero_reverse_head_bound (W : List Nat)
    (hZero : exitCarry W.reverse 0=0) : W.headD 0≤9 := by
  cases W with
  | nil => decide
  | cons w T =>
    have hPort : (w+exitCarry T.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZero
    change w≤9
    omega

private theorem state_six_scalar (c s q : Nat)
    (hc5 : 5≤c) (hc9 : c≤9) (hs : s≤1) (hq : q≤1)
    (hPort : (c+s)/10=0)
    (hHead : ((c+1)%10+(c+s)%10)%10+7+
      ((c+1)%10+(c+s)%10+q)/10≤9) :
    c=5 ∧ s=0 := by
  have hcCases : c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hcCases with rfl|rfl|rfl|rfl|rfl <;>
    rcases hsCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead
  all_goals (first | decide | omega)

private theorem state_six_phase54_positive
    (X Y : List Nat)
    (hX : bounded X) (hI : bounded (aligned X 1 1))
    (hY : bounded Y)
    (hReverse : exitCarry X.reverse 1=0)
    (hState : Terminal16State (X++[10,13]) 6)
    (hMap : paddedScan (aligned X 1 1) 0 0
      (7+exitCarry (aligned X 1 1).reverse 0) 2=Y) :
    exitCarry Y.reverse 0=1 := by
  have hYBit := reverse_bit Y 0 hY (by decide)
  by_cases hYZero : exitCarry Y.reverse 0=0
  · have hXne : X≠[] := by
      intro hz
      have hh : (1:Nat)=0 := by
        simpa only [hz,List.reverse_nil,exitCarry] using hReverse
      omega
    obtain ⟨c,T,hWord⟩ := List.exists_cons_of_ne_nil hXne
    have hT : bounded T := fun x hx =>
      hX x (by rw [hWord]; exact List.mem_cons_of_mem c hx)
    have hs := reverse_bit T 1 hT (by decide)
    have hPort : (c+exitCarry T.reverse 1)/10=0 := by
      simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hReverse
    have hc5 : 5≤c := by
      have hh := (terminal16_head_bounds (X++[10,13]) 6 hState).1
      simp only [hWord,List.cons_append,List.headD_cons] at hh
      omega
    have hc9 : c≤9 := by omega
    let g := (c+1)%10+(c+exitCarry T.reverse 1)%10
    let G := aligned T ((c+1)/10) 1
    have hImage : aligned X 1 1=g::G := by
      rw [hWord]
      exact aligned_cons c T 1 1
    have hG : bounded G := fun x hx =>
      hI x (by rw [hImage]; exact List.mem_cons_of_mem g hx)
    have hq := reverse_bit G 0 hG (by decide)
    have hWhole : exitCarry (aligned X 1 1).reverse 0=
        (g+exitCarry G.reverse 0)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hCell : g%10+7+(g+exitCarry G.reverse 0)/10=Y.headD 0 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [Nat.add_zero,List.headD_cons,Nat.add_assoc] using hh
    have hUpper := zero_reverse_head_bound Y hYZero
    have hScalar : c=5 ∧ exitCarry T.reverse 1=0 :=
      state_six_scalar c (exitCarry T.reverse 1) (exitCarry G.reverse 0)
        hc5 hc9 hs hq hPort (by change g%10+7+(g+exitCarry G.reverse 0)/10≤9; omega)
    have hDeficit : Terminal16State ((6-1)::(T++[10,13])) 6 := by
      simpa only [hWord,hScalar.1,List.cons_append,Nat.reduceSub] using hState
    have hSuffix : exitCarry (T++[10,13]).reverse 1=0 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hScalar.2
    exact False.elim (terminal16_deficit_reverse_zero_impossible
      (T++[10,13]) 6 (by decide) hDeficit hSuffix)
  · omega

structure SeventeenThirteenNineData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat) : Prop where
  earlier : SeventeenMiddlePortData Q C D E F K R A B
  state53 : SeventeenPhase52TailStateData Q C
  word53_tail : C=13::C.tail
  reverse53_following : exitCarry C.tail.reverse 1=0
  state53_following : Terminal16State (C.tail++[10,13]) 6
  image54 : aligned C 1 1=7::aligned C.tail 1 1
  residual54 : paddedScan (aligned C.tail 1 1) 0 0
    (7+exitCarry (aligned C.tail 1 1).reverse 0) 2=D.tail
  word55_tail : D=13::D.tail
  reverse55_following : exitCarry D.tail.reverse 0=1
  state55_following : Terminal16State (D.tail++[10]) 7
  image56 : aligned D 0 0=7::aligned D.tail 1 0
  residual56 : paddedScan (aligned D.tail 1 0) 0 0
    (7+exitCarry (aligned D.tail 1 0).reverse 0) 8=E.tail++[16]
  word57_tail : E=16::E.tail
  reverse57_following : exitCarry E.tail.reverse 1=0
  state57_following : Terminal16State (E.tail++[16,16]) 7
  image58 : aligned E 1 1=13::aligned E.tail 1 1
  residual58 : paddedScan (aligned E.tail 1 1) 1 1
    (3+exitCarry (aligned E.tail 1 1).reverse 1) 4=F.tail++[10]
  word59_tail : F=9::F.tail
  reverse59_following : exitCarry F.tail.reverse 1=0
  state59_following : Terminal16State (F.tail++[10,13]) 4

theorem phase53_head17_thirteen_forces_fiftynine_nine
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hThirteen : C.headD 0=13) :
    SeventeenThirteenNineData Q C D E F K R A B := by
  have hMiddle := phase53_head17_middle_extreme_rows_excluded Q C D E F K R A B h
  have hState := phase53_seventeen_earlier_tail_state Q C
    h.earlier.earlier.returning h.earlier.earlier.word53
  have hCWord := positive_head_word C 13 (by decide) hThirteen
  have hCReverse := hMiddle.source53_thirteen_tail_zero hThirteen
  have hCt : bounded C.tail := fun x hx =>
    h.earlier.earlier.bounded_tail x (by rw [hCWord]; exact List.mem_cons_of_mem 13 hx)
  have hCStateWord : Terminal16State (13::(C.tail++[10,13])) 7 := by
    have hh := hState.tail_state
    rw [hCWord,List.cons_append] at hh
    exact hh
  have hCtState : Terminal16State (C.tail++[10,13]) 6 :=
    terminal16_normal_step (C.tail++[10,13]) 7 13 hCStateWord (by decide) (by decide)
  have hCImage : aligned C 1 1=7::aligned C.tail 1 1 := by
    calc
      aligned C 1 1=aligned (13::C.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) hCWord
      _=7::aligned C.tail 1 1 := by
        simp only [aligned_cons,hCReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCI : bounded (aligned C.tail 1 1) := fun x hx =>
    h.earlier.image54_bounded x (by rw [hCImage]; exact List.mem_cons_of_mem 7 hx)
  have hCq := reverse_bit (aligned C.tail 1 1) 0 hCI (by decide)
  have hCWhole : exitCarry (aligned C 1 1).reverse 0=0 := by
    rw [hCImage,List.reverse_cons,exit_append]
    change (7+exitCarry (aligned C.tail 1 1).reverse 0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hDHead : D.headD 0=13 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h.earlier.residual54
    rw [hCWhole,hCImage,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,List.headD_cons] using hh.symm
  have hDWord := positive_head_word D 13 (by decide) hDHead
  have hCMod : (7+exitCarry (aligned C.tail 1 1).reverse 0)%10=
      7+exitCarry (aligned C.tail 1 1).reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have h54 : paddedScan (aligned C.tail 1 1) 0 0
      (7+exitCarry (aligned C.tail 1 1).reverse 0) 2=D.tail := by
    have hh := h.earlier.residual54
    rw [hCWhole,hCImage,padded_scan_cons,hDWord] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hCMod] using (List.cons.inj hh).2
  have hDt : bounded D.tail := fun x hx =>
    h.earlier.first_bounded x (by rw [hDWord]; exact List.mem_cons_of_mem 13 hx)
  have hDReverse : exitCarry D.tail.reverse 0=1 :=
    state_six_phase54_positive C.tail D.tail hCt hCI hDt hCReverse hCtState h54
  have hDStateWord : Terminal16State (13::(D.tail++[10])) 6 := by
    have hh := h.earlier.first_state
    rw [hDWord,List.cons_append] at hh
    exact hh
  have hDtState : Terminal16State (D.tail++[10]) 7 :=
    terminal16_normal_step (D.tail++[10]) 6 13 hDStateWord (by decide) (by decide)
  have hDImage : aligned D 0 0=7::aligned D.tail 1 0 := by
    calc
      aligned D 0 0=aligned (13::D.tail) 0 0 :=
        congrArg (fun W : List Nat => aligned W 0 0) hDWord
      _=7::aligned D.tail 1 0 := by
        simp only [aligned_cons,hDReverse,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDI : bounded (aligned D.tail 1 0) := fun x hx =>
    h.earlier.image56_bounded x (by rw [hDImage]; exact List.mem_cons_of_mem 7 hx)
  have hDq := reverse_bit (aligned D.tail 1 0) 0 hDI (by decide)
  have hDWhole : exitCarry (aligned D 0 0).reverse 0=0 := by
    rw [hDImage,List.reverse_cons,exit_append]
    change (7+exitCarry (aligned D.tail 1 0).reverse 0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hMap56 : paddedScan (aligned D 0 0) 1 0
      (8+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    simpa only [Nat.reduceAdd] using h.earlier.residual56
  have hEHeadAppend : (E++[16]).headD 0=16 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap56
    rw [hDWhole,hDImage,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,List.headD_cons] using hh.symm
  have hFutureNonempty : F≠[] := by
    intro hz
    have hh := h.source59_head_lower
    simp only [hz,List.headD_nil] at hh
    omega
  have hEne : E≠[] := by
    intro hz
    have hh := congrArg List.length h.earlier.residual58
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
    simp only [hz,List.length_nil,List.length_append,List.length_cons] at hh
    have hFLength : F.length=0 := by omega
    exact hFutureNonempty (List.length_eq_zero.mp hFLength)
  have hEHead : E.headD 0=16 := by
    obtain ⟨e,T,he⟩ := List.exists_cons_of_ne_nil hEne
    simpa only [he,List.cons_append,List.headD_cons] using hEHeadAppend
  have hEWord := positive_head_word E 16 (by decide) hEHead
  have hDMod : (7+exitCarry (aligned D.tail 1 0).reverse 0)%10=
      7+exitCarry (aligned D.tail 1 0).reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have h56 : paddedScan (aligned D.tail 1 0) 0 0
      (7+exitCarry (aligned D.tail 1 0).reverse 0) 8=E.tail++[16] := by
    have hh := hMap56
    rw [hDWhole,hDImage,padded_scan_cons,hEWord,List.cons_append] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hDMod] using (List.cons.inj hh).2
  have hEt : bounded E.tail := fun x hx =>
    h.earlier.second_bounded x (by rw [hEWord]; exact List.mem_cons_of_mem 16 hx)
  have hEta := reverse_bit E.tail 1 hEt (by decide)
  let eta := exitCarry E.tail.reverse 1
  have hEtaCases : eta=0 ∨ eta=1 := by omega
  have hCoeff : (16+1)%10+(16+eta)%10=13+eta := by
    rcases hEtaCases with he|he <;>
      simp only [he,Nat.reduceAdd,Nat.reduceMod]
  have hEImage : aligned E 1 1=(13+eta)::aligned E.tail 1 1 := by
    calc
      aligned E 1 1=aligned (16::E.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) hEWord
      _=(13+eta)::aligned E.tail 1 1 := by
        have hh := aligned_cons 16 E.tail 1 1
        change aligned (16::E.tail) 1 1=
          ((16+1)%10+(16+eta)%10)::aligned E.tail ((16+1)/10) 1 at hh
        have hDiv : (16+1)/10=1 := by decide
        simpa only [hDiv,hCoeff] using hh
  have hEI : bounded (aligned E.tail 1 1) := fun x hx =>
    h.earlier.image58_bounded x (by rw [hEImage]; exact List.mem_cons_of_mem (13+eta) hx)
  have hEq := reverse_bit (aligned E.tail 1 1) 1 hEI (by decide)
  have hEWhole : exitCarry (aligned E 1 1).reverse 1=1 := by
    rw [hEImage,List.reverse_cons,exit_append]
    change (13+eta+exitCarry (aligned E.tail 1 1).reverse 1)/10=1
    omega
  have hEMod : (13+eta)%10=3+eta := by
    rcases hEtaCases with he|he <;> simp only [he,Nat.reduceAdd,Nat.reduceMod]
  have hMap58 : paddedScan (aligned E 1 1) 0 1
      (5+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceAdd,Nat.reduceMul] using h.earlier.residual58
  have hFHeadAppend : (F++[10]).headD 0=9+eta := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap58
    rw [hEWhole,hEImage,padded_scan_cons] at hh
    have hc : (3+eta)+6=(F++[10]).headD 0 := by
      simpa only [Nat.add_zero,Nat.reduceAdd,hEMod,List.headD_cons] using hh
    omega
  have hFne : F≠[] := hFutureNonempty
  have hFHead : F.headD 0=9+eta := by
    obtain ⟨f,T,hf⟩ := List.exists_cons_of_ne_nil hFne
    simpa only [hf,List.cons_append,List.headD_cons] using hFHeadAppend
  have hEtaZero : eta=0 := by
    have hh := h.source59_head_upper
    omega
  have hEReverse : exitCarry E.tail.reverse 1=0 := hEtaZero
  have hFWord : F=9::F.tail :=
    positive_head_word F 9 (by decide) (by simpa only [hEtaZero,Nat.add_zero] using hFHead)
  have hEImage13 : aligned E 1 1=13::aligned E.tail 1 1 := by
    simpa only [hEtaZero,Nat.add_zero] using hEImage
  have hTailMod : (13+exitCarry (aligned E.tail 1 1).reverse 1)%10=
      3+exitCarry (aligned E.tail 1 1).reverse 1 := by
    have hqCases : exitCarry (aligned E.tail 1 1).reverse 1=0 ∨
        exitCarry (aligned E.tail 1 1).reverse 1=1 := by omega
    rcases hqCases with hq|hq <;> simp only [hq,Nat.reduceAdd,Nat.reduceMod]
  have h58 : paddedScan (aligned E.tail 1 1) 1 1
      (3+exitCarry (aligned E.tail 1 1).reverse 1) 4=F.tail++[10] := by
    have hh := hMap58
    rw [hEWhole,hEImage13,padded_scan_cons,hFWord,List.cons_append] at hh
    simpa only [Nat.add_zero,Nat.reduceDiv,hTailMod] using (List.cons.inj hh).2
  have hFPort : (9+exitCarry F.tail.reverse 1)/10=0 := by
    have hh : exitCarry F.reverse 1=0 := h.earlier.third_port.symm
    rw [hFWord,List.reverse_cons,exit_append] at hh
    simpa only [exitCarry] using hh
  have hFReverse : exitCarry F.tail.reverse 1=0 := by omega
  have hEStateWord : Terminal16State (16::(E.tail++[16,16])) 9 := by
    have hh := h.earlier.second_state
    rw [hEWord,List.cons_append] at hh
    simpa only [Nat.reduceAdd] using hh
  have hEtState : Terminal16State (E.tail++[16,16]) 7 :=
    terminal16_normal_step (E.tail++[16,16]) 9 16 hEStateWord (by decide) (by decide)
  have hFStateWord : Terminal16State (9::(F.tail++[10,13])) 5 := by
    have hh := h.earlier.third_state
    rw [hFWord,List.cons_append] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMul] using hh
  have hFtState : Terminal16State (F.tail++[10,13]) 4 :=
    terminal16_normal_step (F.tail++[10,13]) 5 9 hFStateWord (by decide) (by decide)
  exact
    { earlier := hMiddle
      state53 := hState
      word53_tail := hCWord
      reverse53_following := hCReverse
      state53_following := hCtState
      image54 := hCImage
      residual54 := h54
      word55_tail := hDWord
      reverse55_following := hDReverse
      state55_following := hDtState
      image56 := hDImage
      residual56 := h56
      word57_tail := hEWord
      reverse57_following := hEReverse
      state57_following := hEtState
      image58 := hEImage13
      residual58 := h58
      word59_tail := hFWord
      reverse59_following := hFReverse
      state59_following := hFtState }

#print axioms phase53_head17_thirteen_forces_fiftynine_nine
end PhaseFiftyThreeSeventeenThirteenNine
end UniformCapLeftTailDynamics
