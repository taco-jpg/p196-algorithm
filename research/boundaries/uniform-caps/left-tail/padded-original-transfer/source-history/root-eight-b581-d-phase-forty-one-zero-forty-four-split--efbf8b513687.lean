import P196.UniformCapLeftTailDynamics.RootEightB581DPositiveZeroFortyFiveSix

/-! The SAME positive/zero carrier with phase41 following port zero.
The complete phase44 map distinguishes the phase43 following bit, retains
both literal terminal16 cells, and records the full remaining-word map.
No new original-caller guard is introduced. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPositiveZeroFortyFiveSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseFortyOneZeroFortyFourSplit

private theorem head_word (X : List Nat) (hX : X≠[]) :
    X=X.headD 0::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => rfl

structure ZeroFortyFourData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : PositiveZeroFortyFiveSixData W V P Z U T S L a
  following41_zero : exitCarry T.tail.reverse 1=0
  word43 : S=11::4::S.tail.tail
  bounded43_tail : bounded S.tail.tail
  image44_tail_bounded : bounded (aligned S.tail.tail 0 0)
  following43_bit : exitCarry S.tail.tail.reverse 0≤1
  image44_tail_bit : exitCarry (aligned S.tail.tail 0 0).reverse 0≤1
  image44_following_bit : exitCarry (aligned S.tail 1 0).reverse 0≤1
  image44_following_word : aligned S.tail 1 0=
    (9+exitCarry S.tail.tail.reverse 0)::aligned S.tail.tail 0 0
  image44_following_reverse : exitCarry (aligned S.tail 1 0).reverse 0=
    (9+exitCarry S.tail.tail.reverse 0+
      exitCarry (aligned S.tail.tail 0 0).reverse 0)/10
  phase44_residual : paddedScan (aligned S.tail 1 0) 0 0
    (3+exitCarry (aligned S.tail 1 0).reverse 0) 8=L.tail++[16]
  following45_nonempty : L.tail≠[]
  phase45_second : L.tail.headD 0=
    (9+exitCarry S.tail.tail.reverse 0)%10+3+
      exitCarry (aligned S.tail 1 0).reverse 0
  word45 : L=6::((9+exitCarry S.tail.tail.reverse 0)%10+3+
    exitCarry (aligned S.tail 1 0).reverse 0)::L.tail.tail
  bounded45_tail : bounded L.tail.tail
  following45_bit : exitCarry L.tail.reverse 1≤1
  further45_bit : exitCarry L.tail.tail.reverse 1≤1
  terminal45 : Terminal16State (L.tail++[16,16]) 3
  phase44_tail : paddedScan (aligned S.tail.tail 0 0)
    (exitCarry S.tail.tail.reverse 0) 0
    ((9+exitCarry S.tail.tail.reverse 0+
      exitCarry (aligned S.tail.tail 0 0).reverse 0)%10) 8=
      L.tail.tail++[16]
  tail_length : L.tail.tail.length=S.tail.tail.length
  source_tail_nonempty : S.tail.tail≠[]
  target_tail_nonempty : L.tail.tail≠[]
  phase42_residual : paddedScan (aligned T.tail 0 1) 1 0
    (exitCarry (aligned T.tail 0 1).reverse 0) 2=S.tail.tail++[4]
  zero_case : exitCarry S.tail.tail.reverse 0=0 →
    exitCarry (aligned S.tail 1 0).reverse 0=
      exitCarry (aligned S.tail.tail 0 0).reverse 0 ∧
    L.tail.headD 0=12+exitCarry (aligned S.tail.tail 0 0).reverse 0 ∧
    exitCarry L.tail.reverse 1=1
  one_case : exitCarry S.tail.tail.reverse 0=1 →
    exitCarry (aligned S.tail 1 0).reverse 0=1 ∧
    L.tail.headD 0=4 ∧ exitCarry L.tail.reverse 1=0 ∧
    Terminal16State (L.tail.tail++[16,16]) 1
  second_thirteen_following_zero : L.tail.headD 0=13 →
    exitCarry L.tail.tail.reverse 1=0

/-- The phase41 zero port splits phase44 by the actual phase43 suffix bit.
The excess13 case keeps the literal suffix before applying its accepted
terminal-state obstruction. -/
theorem phase41_zero_phase44_split
    (W V P Z U T S L : List Nat) (a : Nat)
    (h : PositiveZeroFortyFiveSixData W V P Z U T S L a)
    (hZero : exitCarry T.tail.reverse 1=0) :
    ZeroFortyFourData W V P Z U T S L a := by
  have hFull := h.earlier.earlier.later.full_data
  let D := S.tail.tail
  let H := aligned D 0 0
  let G := aligned S.tail 1 0
  let eta := exitCarry D.reverse 0
  let gamma := exitCarry H.reverse 0
  let c := exitCarry G.reverse 0
  let E := L.tail.tail
  let chi := exitCarry E.reverse 1
  let delta := exitCarry L.tail.reverse 1
  have hD : bounded D := fun x hx =>
    hFull.bounded43 x (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  have hEta : eta≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hS : S=11::4::D := by
    simpa only [hZero,Nat.add_zero,D] using h.word43
  have hSTail : S.tail=4::D := congrArg List.tail hS
  have hMod : (4+eta)%10=4+eta := by omega
  have hSum : 5+(4+eta)=9+eta := by omega
  have hGWord : G=(9+eta)::H := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hSTail).trans
      (aligned_cons 4 D 1 0)
    change G=((4+1)%10+(4+eta)%10)::aligned D ((4+1)/10) 0 at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hMod,hSum,H]
      using hh
  have hG : bounded G := fun x hx =>
    hFull.image44_bounded x
      (by rw [h.image44_word]; exact List.mem_cons_of_mem 3 hx)
  have hH : bounded H := fun x hx =>
    hG x (by rw [hGWord]; exact List.mem_cons_of_mem (9+eta) hx)
  have hGamma : gamma≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hCBit : c≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hC : c=(9+eta+gamma)/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      congrArg (fun X : List Nat => exitCarry X.reverse 0) hGWord
  have hMap : paddedScan G 0 0 (3+c) 8=L.tail++[16] :=
    h.phase44_residual
  have hLTNe : L.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hMap
    rw [hGWord,hNil] at hh
    simp only [padded_scan_length,List.length_append,List.length_cons,
      List.length_nil,Nat.add_zero] at hh
    omega
  have hDiv : (9+eta)/10=eta := by omega
  have hAdd : (9+eta)%10+(3+c)=(9+eta)%10+3+c := by omega
  have hFull44 :
      ((9+eta)%10+3+c)::
        paddedScan H eta 0 ((9+eta+gamma)%10) 8=L.tail++[16] := by
    have hh := hMap
    rw [hGWord,padded_scan_cons] at hh
    change ((9+eta+0)%10+(3+c))::
      paddedScan H ((9+eta+0)/10) 0 ((9+eta+gamma)%10) 8=
        L.tail++[16] at hh
    simpa only [Nat.add_zero,hDiv,hAdd] using hh
  have hSecond : L.tail.headD 0=(9+eta)%10+3+c := by
    obtain ⟨ell,R,hLR⟩ := List.exists_cons_of_ne_nil hLTNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull44
    simpa only [hLR,List.cons_append,List.headD_cons] using hh.symm
  have hLTWord : L.tail=((9+eta)%10+3+c)::E :=
    (head_word L.tail hLTNe).trans
      (congrArg (fun x : Nat => x::E) hSecond)
  have hLWord : L=6::((9+eta)%10+3+c)::E :=
    h.word45.trans (congrArg (fun X : List Nat => 6::X) hLTWord)
  have hLT : bounded L.tail := fun x hx =>
    hFull.bounded45 x (List.mem_of_mem_tail hx)
  have hE : bounded E := fun x hx => hLT x (List.mem_of_mem_tail hx)
  have hChi : chi≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hDelta : delta≤1 := exit_bound L.tail.reverse 1 (by decide)
    (fun x hx => hLT x (List.mem_reverse.mp hx))
  have hDeltaEq : delta=((9+eta)%10+3+c+chi)/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      congrArg (fun X : List Nat => exitCarry X.reverse 1) hLTWord
  have hTail : paddedScan H eta 0 ((9+eta+gamma)%10) 8=E++[16] := by
    have hh := hFull44
    rw [hLTWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  have hLength : E.length=D.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,H,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.add_zero] at hh
    omega
  have hDNe : D≠[] := by
    intro hNil
    have hENil : E=[] := List.length_eq_zero_iff.mp
      (by simpa only [hNil,List.length_nil] using hLength)
    have hEtaZero : eta=0 := by
      change exitCarry D.reverse 0=0
      rw [hNil] <;> rfl
    have hGammaZero : gamma=0 := by
      change exitCarry (aligned D 0 0).reverse 0=0
      rw [hNil] <;> rfl
    have hNilMap : paddedScan [] 0 0 9 8=[]++[16] := by
      simpa only [H,hNil,hEtaZero,hGammaZero,hENil,
        Nat.reduceAdd,Nat.reduceMod] using hTail
    have hBad : (17 : Nat)=16 :=
      congrArg (fun X : List Nat => X.headD 0) hNilMap
    omega
  have hENe : E≠[] := by
    intro hNil
    have hDLength : D.length=0 := by
      have hh := hLength
      rw [hNil,List.length_nil] at hh
      omega
    exact hDNe (List.length_eq_zero_iff.mp hDLength)
  have hTerminal : Terminal16State (L.tail++[16,16]) 3 := by
    have hh := padded_terminal16_state G (L.tail++[16]) 0 0 (3+c) 8 3
      hG (by decide) (by decide) (by decide)
      (by change 3+c+0=3+c; omega) hMap.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have hCaseZero : eta=0 →
      c=gamma ∧ L.tail.headD 0=12+gamma ∧ delta=1 := by
    intro hz
    have hc : c=gamma := by omega
    refine ⟨hc,?_,?_⟩ <;> omega
  have hCaseOne : eta=1 →
      c=1 ∧ L.tail.headD 0=4 ∧ delta=0 ∧
        Terminal16State (E++[16,16]) 1 := by
    intro ho
    have hc : c=1 := by omega
    have hl : L.tail.headD 0=4 := by omega
    have hd : delta=0 := by omega
    have hFour : L.tail=4::E :=
      (head_word L.tail hLTNe).trans (congrArg (fun x : Nat => x::E) hl)
    have hs : Terminal16State (4::(E++[16,16])) 3 := by
      have hh := hTerminal
      rw [hFour,List.cons_append] at hh
      exact hh
    have ht := terminal16_normal_step (E++[16,16]) 3 4 hs (by decide) (by decide)
    exact ⟨hc,hl,hd,by simpa only [Nat.reduceSub] using ht⟩
  have hExcess : L.tail.headD 0=13 → chi=0 := by
    intro h13
    have h13Word : L.tail=13::E :=
      (head_word L.tail hLTNe).trans (congrArg (fun x : Nat => x::E) h13)
    have hState : Terminal16State ((3+10)::(E++[16,16])) 3 := by
      have hh := hTerminal
      rw [h13Word,List.cons_append] at hh
      simpa only [Nat.reduceAdd] using hh
    have hEB : bounded (E++[16,16]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hE x hx
      · simp only [List.mem_cons,List.mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
    by_cases hz : chi=0
    · exact hz
    · have ho : chi=1 := by omega
      have hReverse : exitCarry (E++[16,16]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using ho
      exact False.elim
        (terminal16_excess_reverse_impossible (E++[16,16]) 3 hState hEB hReverse)
  exact {
    earlier := h
    following41_zero := hZero
    word43 := hS
    bounded43_tail := hD
    image44_tail_bounded := hH
    following43_bit := hEta
    image44_tail_bit := hGamma
    image44_following_bit := hCBit
    image44_following_word := hGWord
    image44_following_reverse := hC
    phase44_residual := hMap
    following45_nonempty := hLTNe
    phase45_second := hSecond
    word45 := hLWord
    bounded45_tail := hE
    following45_bit := hDelta
    further45_bit := hChi
    terminal45 := hTerminal
    phase44_tail := hTail
    tail_length := hLength
    source_tail_nonempty := hDNe
    target_tail_nonempty := hENe
    phase42_residual := by
      simpa only [hZero,Nat.zero_add] using h.phase42_residual
    zero_case := hCaseZero
    one_case := hCaseOne
    second_thirteen_following_zero := hExcess }

end B581DPhaseFortyOneZeroFortyFourSplit
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DPhaseFortyOneZeroFortyFourSplit.phase41_zero_phase44_split
