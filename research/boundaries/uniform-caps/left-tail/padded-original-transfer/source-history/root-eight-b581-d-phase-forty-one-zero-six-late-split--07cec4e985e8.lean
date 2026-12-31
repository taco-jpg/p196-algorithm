import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseFortyOneZeroFortyFourSplit
import P196.UniformCapLeftTailDynamics.RootEightB581DSixLateCoupling

/-! The SAME phase44 split continued through the existing full46/48 record.
The low inlet1 in residual46 is retained before reducing its remainder.
The actual image bit is independent of the actual source-tail bit.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseFortyOneZeroFortyFourSplit B581DSixLateCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseFortyOneZeroSixLateSplit

private theorem head_word (X : List Nat) (hX : X≠[]) :
    X=X.headD 0::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => rfl

structure FourSecondLateData (L M N : List Nat) : Prop where
  earlier : SixLateData L M N
  phase45_second : L.tail.headD 0=4
  word45 : L=6::4::L.tail.tail
  following45_zero : exitCarry L.tail.reverse 1=0
  bounded45_tail : bounded L.tail.tail
  further45_bit : exitCarry L.tail.tail.reverse 1≤1
  image46_tail_bounded : bounded (aligned L.tail.tail 0 1)
  image46_tail_bit : exitCarry (aligned L.tail.tail 0 1).reverse 1≤1
  image46_following_bit : exitCarry (aligned L.tail 0 1).reverse 1≤1
  image46_following_word : aligned L.tail 0 1=
    (8+exitCarry L.tail.tail.reverse 1)::aligned L.tail.tail 0 1
  image46_following_reverse : exitCarry (aligned L.tail 0 1).reverse 1=
    (8+exitCarry L.tail.tail.reverse 1+
      exitCarry (aligned L.tail.tail 0 1).reverse 1)/10
  phase46_residual : paddedScan (aligned L.tail 0 1) 1 1
    (3+exitCarry (aligned L.tail 0 1).reverse 1) 4=M.tail
  following47_nonempty : M.tail≠[]
  phase47_second : M.tail.headD 0=
    (9+exitCarry L.tail.tail.reverse 1)%10+3+
      exitCarry (aligned L.tail 0 1).reverse 1
  word47 : M=10::((9+exitCarry L.tail.tail.reverse 1)%10+3+
    exitCarry (aligned L.tail 0 1).reverse 1)::M.tail.tail
  phase46_tail : paddedScan (aligned L.tail.tail 0 1)
    (exitCarry L.tail.tail.reverse 1) 1
    ((8+exitCarry L.tail.tail.reverse 1+
      exitCarry (aligned L.tail.tail 0 1).reverse 1)%10) 4=M.tail.tail
  terminal47 : Terminal16State (M.tail++[13]) 4
  further47_bit : exitCarry M.tail.tail.reverse 1≤1
  following49_bit : exitCarry N.tail.reverse 0≤1
  zero_case : exitCarry L.tail.tail.reverse 1=0 →
    exitCarry (aligned L.tail 0 1).reverse 1=0 ∧
    M.tail.headD 0=12 ∧ exitCarry M.tail.reverse 1=1 ∧
    N.headD 0=10 ∧ exitCarry N.reverse 0=1
  one_case : exitCarry L.tail.tail.reverse 1=1 →
    exitCarry (aligned L.tail 0 1).reverse 1=
      exitCarry (aligned L.tail.tail 0 1).reverse 1 ∧
    M.tail.headD 0=3+exitCarry (aligned L.tail.tail 0 1).reverse 1 ∧
    exitCarry M.tail.reverse 1=0 ∧ N.headD 0=9 ∧
    exitCarry N.reverse 0=exitCarry N.tail.reverse 0

private theorem four_second_late_split
    (L M N : List Nat) (h : SixLateData L M N)
    (hFour : L.tail.headD 0=4) : FourSecondLateData L M N := by
  let E := L.tail.tail
  let G := aligned L.tail 0 1
  let K := aligned E 0 1
  let chi := exitCarry E.reverse 1
  let q := exitCarry K.reverse 1
  let p := exitCarry G.reverse 1
  let epsilon := exitCarry M.tail.reverse 1
  let nu := exitCarry M.tail.tail.reverse 1
  let rho := exitCarry N.tail.reverse 0
  have hLTNe : L.tail≠[] := by
    intro hNil
    have hBad : (0 : Nat)=4 := by
      simpa only [hNil,List.headD_nil] using hFour
    omega
  have hLTWord : L.tail=4::E :=
    (head_word L.tail hLTNe).trans (congrArg (fun x : Nat => x::E) hFour)
  have hLWord : L=6::4::E :=
    h.word45.trans (congrArg (fun X : List Nat => 6::X) hLTWord)
  have hE : bounded E := fun x hx =>
    h.bounded45 x (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  have hChi : chi≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hDelta : exitCarry L.tail.reverse 1=0 := by
    have hh := congrArg (fun X : List Nat => exitCarry X.reverse 1) hLTWord
    have hEq : exitCarry L.tail.reverse 1=(4+chi)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hh
    omega
  have hMod : (4+chi)%10=4+chi := by omega
  have hSum : 4+(4+chi)=8+chi := by omega
  have hGWord : G=(8+chi)::K := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hLTWord).trans
      (aligned_cons 4 E 0 1)
    change G=((4+0)%10+(4+chi)%10)::aligned E ((4+0)/10) 1 at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hMod,hSum,K]
      using hh
  have hG : bounded G := fun x hx =>
    h.image46_bounded x
      (by rw [h.image46_word]; exact List.mem_cons_of_mem
        (13+exitCarry L.tail.reverse 1) hx)
  have hK : bounded K := fun x hx =>
    hG x (by rw [hGWord]; exact List.mem_cons_of_mem (8+chi) hx)
  have hQ : q≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hP : p≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hPEq : p=(8+chi+q)/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      congrArg (fun X : List Nat => exitCarry X.reverse 1) hGWord
  have hMap : paddedScan G 1 1 (3+p) 4=M.tail := by
    simpa only [hDelta,Nat.add_zero] using h.residual46
  have hDiv : (8+chi+1)/10=chi := by omega
  have hHead : (8+chi+1)%10+(3+p)=(9+chi)%10+3+p := by omega
  have hFull46 : ((9+chi)%10+3+p)::
      paddedScan K chi 1 ((8+chi+q)%10) 4=M.tail := by
    have hh := hMap
    rw [hGWord,padded_scan_cons] at hh
    change ((8+chi+1)%10+(3+p))::
      paddedScan K ((8+chi+1)/10) 1 ((8+chi+q)%10) 4=M.tail at hh
    simpa only [hDiv,hHead] using hh
  have hTail : paddedScan K chi 1 ((8+chi+q)%10) 4=M.tail.tail :=
    congrArg List.tail hFull46
  have hMTWord : M.tail=((9+chi)%10+3+p)::M.tail.tail :=
    hFull46.symm.trans (congrArg (fun X : List Nat => ((9+chi)%10+3+p)::X) hTail)
  have hMTNe : M.tail≠[] := by
    intro hNil
    have hh := hMTWord
    rw [hNil] at hh
    cases hh
  have hSecond : M.tail.headD 0=(9+chi)%10+3+p := by
    simpa only [List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hMTWord
  have hMWord : M=10::((9+chi)%10+3+p)::M.tail.tail := by
    have hm : M=10::M.tail := by
      simpa only [hDelta,Nat.add_zero] using h.word47
    exact hm.trans (congrArg (fun X : List Nat => 10::X) hMTWord)
  have hMTT : bounded M.tail.tail := fun x hx =>
    h.bounded47 x (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  have hNu : nu≤1 := exit_bound M.tail.tail.reverse 1 (by decide)
    (fun x hx => hMTT x (List.mem_reverse.mp hx))
  have hNT : bounded N.tail := fun x hx =>
    h.bounded49 x (List.mem_of_mem_tail hx)
  have hRho : rho≤1 := exit_bound N.tail.reverse 0 (by decide)
    (fun x hx => hNT x (List.mem_reverse.mp hx))
  have hEpsilon : epsilon=((9+chi)%10+3+p+nu)/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      congrArg (fun X : List Nat => exitCarry X.reverse 1) hMTWord
  have hNWord : N=(9+epsilon)::N.tail := by
    simpa only [hDelta,Nat.reduceMul,Nat.add_zero,epsilon] using h.word49
  have hNHead : N.headD 0=9+epsilon := by
    simpa only [List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hNWord
  have hNReverse : exitCarry N.reverse 0=(9+epsilon+rho)/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      congrArg (fun X : List Nat => exitCarry X.reverse 0) hNWord
  have hTerminal : Terminal16State (M.tail++[13]) 4 := by
    have hh := padded_terminal16_state G M.tail 1 1 (3+p) 4 4
      hG (by decide) (by decide) (by decide)
      (by change 3+p+1=4+p; omega) hMap.symm
    simpa only [Nat.reduceAdd] using hh
  have hCaseZero : chi=0 →
      p=0 ∧ M.tail.headD 0=12 ∧ epsilon=1 ∧
        N.headD 0=10 ∧ exitCarry N.reverse 0=1 := by
    intro hz
    have hp : p=0 := by omega
    have he : epsilon=1 := by omega
    refine ⟨hp,?_,he,?_,?_⟩ <;> omega
  have hCaseOne : chi=1 →
      p=q ∧ M.tail.headD 0=3+q ∧ epsilon=0 ∧
        N.headD 0=9 ∧ exitCarry N.reverse 0=rho := by
    intro ho
    have hp : p=q := by omega
    have he : epsilon=0 := by omega
    refine ⟨hp,?_,he,?_,?_⟩ <;> omega
  exact {
    earlier := h
    phase45_second := hFour
    word45 := hLWord
    following45_zero := hDelta
    bounded45_tail := hE
    further45_bit := hChi
    image46_tail_bounded := hK
    image46_tail_bit := hQ
    image46_following_bit := hP
    image46_following_word := hGWord
    image46_following_reverse := hPEq
    phase46_residual := hMap
    following47_nonempty := hMTNe
    phase47_second := hSecond
    word47 := hMWord
    phase46_tail := hTail
    terminal47 := hTerminal
    further47_bit := hNu
    following49_bit := hRho
    zero_case := hCaseZero
    one_case := hCaseOne }

structure ZeroSixLateData
    (W V P Z U T S L M N : List Nat) (a : Nat) : Prop where
  earlier : ZeroFortyFourData W V P Z U T S L a
  late : SixLateData L M N
  zero_case : exitCarry S.tail.tail.reverse 0=0 →
    M.headD 0=11 ∧ 11≤N.headD 0 ∧ N.headD 0≤12 ∧ exitCarry N.reverse 0=1
  one_case : exitCarry S.tail.tail.reverse 0=1 →
    FourSecondLateData L M N

/-- The shared d0/full44 split is joined to the SAME existing46/48 record.
In the eta1 branch, the actual next source bit distinguishes N head10
from N head9; no reflected carry is identified with an image carry. -/
theorem phase41_zero_phase49_split
    (W V P Z U T S L M N : List Nat) (a : Nat)
    (h : ZeroFortyFourData W V P Z U T S L a)
    (hLate : SixLateData L M N) :
    ZeroSixLateData W V P Z U T S L M N a := by
  have hZero : exitCarry S.tail.tail.reverse 0=0 →
      M.headD 0=11 ∧ 11≤N.headD 0 ∧ N.headD 0≤12 ∧ exitCarry N.reverse 0=1 := by
    intro hz
    have hDelta := (h.zero_case hz).2.2
    let epsilon := exitCarry M.tail.reverse 1
    let rho := exitCarry N.tail.reverse 0
    have hEpsilon : epsilon≤1 := hLate.following47_bit
    have hNT : bounded N.tail := fun x hx =>
      hLate.bounded49 x (List.mem_of_mem_tail hx)
    have hRho : rho≤1 := exit_bound N.tail.reverse 0 (by decide)
      (fun x hx => hNT x (List.mem_reverse.mp hx))
    have hMHead : M.headD 0=11 := by
      simpa only [List.headD_cons,hDelta,Nat.reduceAdd] using
        congrArg (fun X : List Nat => X.headD 0) hLate.word47
    have hNWord : N=(11+epsilon)::N.tail := by
      simpa only [hDelta,Nat.reduceMul,Nat.reduceAdd,epsilon] using hLate.word49
    have hNHead : N.headD 0=11+epsilon := by
      simpa only [List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hNWord
    have hNReverse : exitCarry N.reverse 0=(11+epsilon+rho)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using
        congrArg (fun X : List Nat => exitCarry X.reverse 0) hNWord
    refine ⟨hMHead,?_,?_,?_⟩ <;> omega
  exact {
    earlier := h
    late := hLate
    zero_case := hZero
    one_case := fun ho =>
      four_second_late_split L M N hLate (h.one_case ho).2.1 }

end B581DPhaseFortyOneZeroSixLateSplit
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DPhaseFortyOneZeroSixLateSplit.phase41_zero_phase49_split
