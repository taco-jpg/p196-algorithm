import P196.UniformCapLeftTailDynamics.RootEightB581DThirteenOneFortyFiveCut
import P196.UniformCapLeftTailDynamics.RootEightB581DSixLateCoupling

/-! SAME-word phase46/48 continuation of the beta1 / positive41 arm.
The reusable SixLateData input is retained in full. Its second45=5
specialization fixes phase49 head9 and actual reverse-inlet0 carry0;
it does not invoke an exclusion for another phase49 coefficient.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DThirteenOneFortyFiveCut B581DSixLateCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DThirteenOneFortyNineCut

private theorem head_word (X : List Nat) (hX : X≠[]) :
    X=X.headD 0::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => rfl

structure SixFiveLateData (L M N : List Nat) : Prop where
  earlier : SixLateData L M N
  word45 : L=6::5::L.tail.tail
  following45_zero : exitCarry L.tail.reverse 1=0
  following45_tail_bit : exitCarry L.tail.tail.reverse 1≤1
  image46_following_bit : exitCarry (aligned L.tail.tail 0 1).reverse 1≤1
  image46_tail_word : aligned L.tail 0 1=
    (10+exitCarry L.tail.tail.reverse 1)::aligned L.tail.tail 0 1
  image46_tail_reverse : exitCarry (aligned L.tail 0 1).reverse 1=1
  phase46_tail : paddedScan (aligned L.tail 0 1) 1 1 4 4=M.tail
  following47_nonempty : M.tail≠[]
  word47 : M=10::(5+exitCarry L.tail.tail.reverse 1)::M.tail.tail
  following47_zero : exitCarry M.tail.reverse 1=0
  following47_tail_bit : exitCarry M.tail.tail.reverse 1≤1
  image48_following_bit : exitCarry (aligned M.tail.tail 0 1).reverse 0≤1
  image48_tail_word : aligned M.tail 1 1=
    (11+2*exitCarry L.tail.tail.reverse 1+exitCarry M.tail.tail.reverse 1)::
      aligned M.tail.tail 0 1
  image48_tail_reverse : exitCarry (aligned M.tail 1 1).reverse 0=1
  following49_nonempty : N.tail≠[]
  word49 : N=9::
    (2+2*exitCarry L.tail.tail.reverse 1+exitCarry M.tail.tail.reverse 1)::
      N.tail.tail
  phase49_head : N.headD 0=9
  following49_zero : exitCarry N.tail.reverse 0=0
  phase49_reverse_zero : exitCarry N.reverse 0=0
  phase47_tail_nonempty : M.tail.tail≠[]
  phase49_tail_nonempty : N.tail.tail≠[]
  phase47_tail_state : Terminal16State (M.tail.tail++[13])
    (1+exitCarry L.tail.tail.reverse 1)
  phase49_tail_state : Terminal16State (N.tail.tail++[4,10])
    (2+2*exitCarry L.tail.tail.reverse 1+exitCarry M.tail.tail.reverse 1)
  phase46_residual : paddedScan (aligned L.tail.tail 0 1) 1 1
    (exitCarry L.tail.tail.reverse 1+
      exitCarry (aligned L.tail.tail 0 1).reverse 1) 4=M.tail.tail
  phase48_residual : paddedScan (aligned M.tail.tail 0 1) 1 0
    (1+2*exitCarry L.tail.tail.reverse 1+exitCarry M.tail.tail.reverse 1+
      exitCarry (aligned M.tail.tail 0 1).reverse 0) 2=N.tail.tail++[4]

/-- The existing complete46/48 carrier plus actual second45=5 fixes both
later reverse ports and preserves the complete new residuals. -/
theorem six_second_five_phase49_nine_zero
    (L M N : List Nat) (h : SixLateData L M N)
    (hFive : L.tail.headD 0=5) : SixFiveLateData L M N := by
  have hLTailNe : L.tail≠[] := by
    intro hNil
    have hBad : (0 : Nat)=5 := by
      simpa only [hNil,List.headD_nil] using hFive
    omega
  have hLTailWord : L.tail=5::L.tail.tail :=
    (head_word L.tail hLTailNe).trans
      (congrArg (fun n : Nat => n::L.tail.tail) hFive)
  have hLTailTail : bounded L.tail.tail := fun n hn =>
    h.bounded45 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let chi := exitCarry L.tail.tail.reverse 1
  have hChi : chi≤1 := exit_bound L.tail.tail.reverse 1 (by decide)
    (fun n hn => hLTailTail n (List.mem_reverse.mp hn))
  have hDeltaZero : exitCarry L.tail.reverse 1=0 := by
    rw [hLTailWord,List.reverse_cons,exit_append]
    change (5+chi)/10=0
    omega
  let H := aligned L.tail.tail 0 1
  have hModFive : (5+chi)%10=5+chi := by omega
  have hSumFive : 5+(5+chi)=10+chi := by omega
  have hLImage : aligned L.tail 0 1=(10+chi)::H := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hLTailWord).trans
      (aligned_cons 5 L.tail.tail 0 1)
    change aligned L.tail 0 1=((5+0)%10+(5+chi)%10)::
      aligned L.tail.tail ((5+0)/10) 1 at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hModFive,hSumFive,H]
      using hh
  have hLImageBound : bounded (aligned L.tail 0 1) := fun n hn =>
    h.image46_bounded n
      (by rw [h.image46_word];
          exact List.mem_cons_of_mem (13+exitCarry L.tail.reverse 1) hn)
  have hH : bounded H := fun n hn =>
    hLImageBound n (by rw [hLImage]; exact List.mem_cons_of_mem (10+chi) hn)
  let q := exitCarry H.reverse 1
  have hq : q≤1 := exit_bound H.reverse 1 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hLImageReverse : exitCarry (aligned L.tail 0 1).reverse 1=1 := by
    rw [hLImage,List.reverse_cons,exit_append]
    change (10+chi+q)/10=1
    omega
  have hMap46 : paddedScan (aligned L.tail 0 1) 1 1 4 4=M.tail := by
    simpa only [hDeltaZero,hLImageReverse,Nat.reduceAdd] using h.residual46
  have hHead46 : (10+chi+1)%10+4=5+chi := by omega
  have hDiv46 : (10+chi+1)/10=1 := by omega
  have hPad46 : (10+chi+q)%10=chi+q := by omega
  have hFull46 : (5+chi)::paddedScan H 1 1 (chi+q) 4=M.tail := by
    have hh := hMap46
    rw [hLImage,padded_scan_cons] at hh
    change ((10+chi+1)%10+4)::paddedScan H ((10+chi+1)/10) 1
      ((10+chi+q)%10) 4=M.tail at hh
    simpa only [hHead46,hDiv46,hPad46] using hh
  have hResidual46 : paddedScan H 1 1 (chi+q) 4=M.tail.tail :=
    congrArg (fun X : List Nat => X.tail) hFull46
  have hMTailWord : M.tail=(5+chi)::M.tail.tail :=
    hFull46.symm.trans (congrArg (fun X : List Nat => (5+chi)::X) hResidual46)
  have hMTailNe : M.tail≠[] := by
    intro hNil
    have hh := hMTailWord
    rw [hNil] at hh
    cases hh
  have hMTailTail : bounded M.tail.tail := fun n hn =>
    h.bounded47 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let psi := exitCarry M.tail.tail.reverse 1
  have hPsi : psi≤1 := exit_bound M.tail.tail.reverse 1 (by decide)
    (fun n hn => hMTailTail n (List.mem_reverse.mp hn))
  have hEpsilonZero : exitCarry M.tail.reverse 1=0 := by
    rw [hMTailWord,List.reverse_cons,exit_append]
    change (5+chi+psi)/10=0
    omega
  have hMWord : M=10::M.tail := by
    simpa only [hDeltaZero,Nat.reduceAdd] using h.word47
  have hNWord : N=9::N.tail := by
    simpa only [hDeltaZero,hEpsilonZero,Nat.reduceMul,Nat.reduceAdd] using h.word49
  let F := aligned M.tail.tail 0 1
  have hForwardM : (5+chi+1)/10=0 := by omega
  have hLeftM : (5+chi+1)%10=6+chi := by omega
  have hRightM : (5+chi+psi)%10=5+chi+psi := by omega
  have hSumM : (6+chi)+(5+chi+psi)=11+2*chi+psi := by omega
  have hMImage : aligned M.tail 1 1=(11+2*chi+psi)::F := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 1) hMTailWord).trans
      (aligned_cons (5+chi) M.tail.tail 1 1)
    change aligned M.tail 1 1=((5+chi+1)%10+(5+chi+psi)%10)::
      aligned M.tail.tail ((5+chi+1)/10) 1 at hh
    simpa only [hForwardM,hLeftM,hRightM,hSumM,F] using hh
  have hMImageBound : bounded (aligned M.tail 1 1) := fun n hn =>
    h.image48_bounded n
      (by rw [h.image48_word];
          exact List.mem_cons_of_mem
            (2*exitCarry L.tail.reverse 1+exitCarry M.tail.reverse 1) hn)
  have hF : bounded F := fun n hn =>
    hMImageBound n
      (by rw [hMImage]; exact List.mem_cons_of_mem (11+2*chi+psi) hn)
  let kappa := exitCarry F.reverse 0
  have hKappa : kappa≤1 := exit_bound F.reverse 0 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hMImageReverse : exitCarry (aligned M.tail 1 1).reverse 0=1 := by
    rw [hMImage,List.reverse_cons,exit_append]
    change (11+2*chi+psi+kappa)/10=1
    omega
  have hMap48 : paddedScan (aligned M.tail 1 1) 0 0 1 2=N.tail++[4] := by
    simpa only [hDeltaZero,hEpsilonZero,hMImageReverse,Nat.reduceMul,Nat.reduceAdd]
      using h.residual48
  have hNTailNe : N.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hMap48
    simp only [padded_scan_length,aligned_length,hNil,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add] at hh
    have hLength : M.tail.length=0 := by omega
    exact hMTailNe (List.length_eq_zero_iff.mp hLength)
  have hHead48 : (11+2*chi+psi+0)%10+1=2+2*chi+psi := by omega
  have hDiv48 : (11+2*chi+psi+0)/10=1 := by omega
  have hPad48 : (11+2*chi+psi+kappa)%10=1+2*chi+psi+kappa := by omega
  have hFull48 :
      (2+2*chi+psi)::paddedScan F 1 0 (1+2*chi+psi+kappa) 2=N.tail++[4] := by
    have hh := hMap48
    rw [hMImage,padded_scan_cons] at hh
    change ((11+2*chi+psi+0)%10+1)::paddedScan F ((11+2*chi+psi+0)/10) 0
      ((11+2*chi+psi+kappa)%10) 2=N.tail++[4] at hh
    simpa only [hHead48,hDiv48,hPad48] using hh
  have hNSecond : N.tail.headD 0=2+2*chi+psi := by
    obtain ⟨n,R,hNR⟩ := List.exists_cons_of_ne_nil hNTailNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull48
    simpa only [hNR,List.cons_append,List.headD_cons] using hh.symm
  have hNTailWord : N.tail=(2+2*chi+psi)::N.tail.tail :=
    (head_word N.tail hNTailNe).trans
      (congrArg (fun n : Nat => n::N.tail.tail) hNSecond)
  have hNTailTail : bounded N.tail.tail := fun n hn =>
    h.bounded49 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let xi := exitCarry N.tail.tail.reverse 0
  have hXi : xi≤1 := exit_bound N.tail.tail.reverse 0 (by decide)
    (fun n hn => hNTailTail n (List.mem_reverse.mp hn))
  have hNFollowingZero : exitCarry N.tail.reverse 0=0 := by
    rw [hNTailWord,List.reverse_cons,exit_append]
    change (2+2*chi+psi+xi)/10=0
    omega
  have hNReverseZero : exitCarry N.reverse 0=0 := by
    have hh := congrArg (fun X : List Nat => exitCarry X.reverse 0) hNWord
    have hCarry : exitCarry N.reverse 0=(9+exitCarry N.tail.reverse 0)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hh
    simpa only [hNFollowingZero,Nat.reduceAdd,Nat.reduceDiv] using hCarry
  have hResidual48 :
      paddedScan F 1 0 (1+2*chi+psi+kappa) 2=N.tail.tail++[4] := by
    have hh := hFull48
    rw [hNTailWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  have hMTailTailNe : M.tail.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hResidual46
    simp only [padded_scan_length,hNil,List.length_nil] at hh
    omega
  have hNTailTailNe : N.tail.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hResidual48
    simp only [padded_scan_length,F,aligned_length,hNil,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add] at hh
    have hLength : M.tail.tail.length=0 := by omega
    exact hMTailTailNe (List.length_eq_zero_iff.mp hLength)
  have hState47 := padded_terminal16_state H M.tail.tail 1 1 (chi+q) 4
    (1+chi) hH (by decide) (by decide) (by decide)
    (by change chi+q+1=1+chi+q; omega) hResidual46.symm
  have hState49 := padded_terminal16_state F (N.tail.tail++[4]) 1 0
    (1+2*chi+psi+kappa) 2 (2+2*chi+psi) hF
    (by decide) (by decide) (by decide)
    (by change 1+2*chi+psi+kappa+1=2+2*chi+psi+kappa; omega) hResidual48.symm
  exact {
    earlier := h
    word45 := h.word45.trans (congrArg (fun X : List Nat => 6::X) hLTailWord)
    following45_zero := hDeltaZero
    following45_tail_bit := hChi
    image46_following_bit := hq
    image46_tail_word := hLImage
    image46_tail_reverse := hLImageReverse
    phase46_tail := hMap46
    following47_nonempty := hMTailNe
    word47 := hMWord.trans (congrArg (fun X : List Nat => 10::X) hMTailWord)
    following47_zero := hEpsilonZero
    following47_tail_bit := hPsi
    image48_following_bit := hKappa
    image48_tail_word := hMImage
    image48_tail_reverse := hMImageReverse
    following49_nonempty := hNTailNe
    word49 := hNWord.trans (congrArg (fun X : List Nat => 9::X) hNTailWord)
    phase49_head := by
      simpa only [List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hNWord
    following49_zero := hNFollowingZero
    phase49_reverse_zero := hNReverseZero
    phase47_tail_nonempty := hMTailTailNe
    phase49_tail_nonempty := hNTailTailNe
    phase47_tail_state := by simpa only [Nat.reduceAdd] using hState47
    phase49_tail_state := by
      simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
        using hState49
    phase46_residual := hResidual46
    phase48_residual := hResidual48 }

structure ThirteenOneFortyNineData
    (W V P Z U T S L M N : List Nat) (a : Nat) : Prop where
  earlier : ThirteenOnePositiveFortyFiveData W V P Z U T S L a
  late : SixFiveLateData L M N

/-- Compose only on the identical L word; retain both complete carriers.
No additional original-caller guard or phase49 exclusion is introduced. -/
theorem phase35_thirteen_one_positive_phase49
    (W V P Z U T S L M N : List Nat) (a : Nat)
    (hEarly : ThirteenOnePositiveFortyFiveData W V P Z U T S L a)
    (hLate : SixLateData L M N) :
    ThirteenOneFortyNineData W V P Z U T S L M N a := by
  have hFive : L.tail.headD 0=5 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.tail.headD 0) hEarly.word45_fixed
  exact {
    earlier := hEarly
    late := six_second_five_phase49_nine_zero L M N hLate hFive }

end B581DThirteenOneFortyNineCut
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DThirteenOneFortyNineCut.six_second_five_phase49_nine_zero
#print axioms UniformCapLeftTailDynamics.B581DThirteenOneFortyNineCut.phase35_thirteen_one_positive_phase49
