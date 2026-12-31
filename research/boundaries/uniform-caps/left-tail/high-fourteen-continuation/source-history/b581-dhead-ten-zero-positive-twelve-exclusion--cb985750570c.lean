import P196.UniformCapLeftTailDynamics.RootEightB581DZeroPositiveTwelveThreeMapObstruction
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenZeroPositivePredecessor

/-! The complete retained head10 zero/positive cut excludes its twelve row.
The three-map obstruction is applied to the SAME canonical following words.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B581DHeadTenZeroPositivePredecessor
open B581DZeroPositiveTwelveThreeMapObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadTenZeroPositiveTwelveExclusion

private theorem nonzero_head_word (X : List Nat) (n : Nat)
    (hn : n≠0) (hHead : X.headD 0=n) : X=n::X.tail := by
  cases X with
  | nil => exact False.elim (hn hHead.symm)
  | cons x R => exact congrArg (fun k : Nat => k::R) hHead

private theorem thirteen_decimal (u : Nat) (hu : u≤1) :
    (13+u)/10=1 ∧ (13+u)%10=3+u := by
  constructor <;> omega

private theorem fifteen_decimal (u : Nat) (hu : u≤1) :
    (15+u)/10=1 ∧ (15+u)%10=5+u := by
  constructor <;> omega

private theorem nine_zero (u : Nat) (h : (9+u)/10=0) : u=0 := by omega

/-- The last correlated row is impossible, with the entire original cut retained
as the input. No additional source-word or carry premise is introduced. -/
theorem phase35_second_twelve_excluded
    (W V P Z U T S L : List Nat) (a : Nat)
    (hCut : ZeroPositivePredecessorData W V P Z U T S L a) :
    P.tail.headD 0≠12 := by
  intro hTwelve
  have hRow :
      W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
      V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=1 ∧
      P.tail.headD 0=12 ∧ exitCarry P.tail.tail.reverse 1=0 ∧
      Z.tail.headD 0=9 := by
    rcases hCut.correlated_predecessors with hFirst | hSecond | hThird
    · have hh := hFirst.2.2.2.2.1
      omega
    · have hh := hSecond.2.2.2.2.1
      omega
    · exact hThird
  obtain ⟨hW16,hAZero,hV7,hBOne,hP12,hCZero,hZ9⟩ := hRow
  have hEarly := hCut.earlier.earlier.earlier
  have hVZero := hCut.earlier.earlier.target33_reverse
  let A := W.tail.tail
  let B := V.tail.tail
  let C := P.tail.tail
  let D := Z.tail.tail
  have hAR : exitCarry A.reverse 0=0 := hAZero
  have hBR : exitCarry B.reverse 1=1 := hBOne
  have hCR : exitCarry C.reverse 1=0 := hCZero
  have hWWord : W.tail=16::A :=
    nonzero_head_word W.tail 16 (by decide) hW16
  have hVWord : V.tail=7::B :=
    nonzero_head_word V.tail 7 (by decide) hV7
  have hPWord : P.tail=12::C :=
    nonzero_head_word P.tail 12 (by decide) hP12
  have hZWord : Z.tail=9::D :=
    nonzero_head_word Z.tail 9 (by decide) hZ9
  have hA : bounded A := fun n hn =>
    hEarly.tail31_bounded n (List.mem_of_mem_tail hn)
  have hB : bounded B := fun n hn =>
    hEarly.tail33_bounded n (List.mem_of_mem_tail hn)
  have hC : bounded C := fun n hn =>
    hEarly.tail35_bounded n (List.mem_of_mem_tail hn)
  have hD : bounded D := fun n hn =>
    hEarly.tail37_bounded n (List.mem_of_mem_tail hn)
  have hStateA : Terminal16State (A++[10]) 8 := by
    simpa only [hW16,Nat.reduceSub,A] using hCut.state31
  have hDQuot : (9+exitCarry D.reverse 0)/10=0 := by
    have hh := hCut.tail37_reverse
    simpa only [hZWord,List.reverse_cons,exit_append,exitCarry] using hh
  have hDZero : exitCarry D.reverse 0=0 := nine_zero _ hDQuot

  have hImage32 : aligned W.tail 1 0=13::aligned A 1 0 := by
    simpa only [hAR,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using (congrArg (fun X : List Nat => aligned X 1 0) hWWord).trans
        (aligned_cons 16 A 1 0)
  have hImageA : bounded (aligned A 1 0) := fun n hn =>
    hEarly.image32_tail_bounded n
      (by rw [hImage32]; exact List.mem_cons_of_mem 13 hn)
  let u := exitCarry (aligned A 1 0).reverse 0
  have hu : u≤1 := exit_bound (aligned A 1 0).reverse 0 (by decide)
    (fun n hn => hImageA n (List.mem_reverse.mp hn))
  obtain ⟨hQ32,hR32⟩ := thirteen_decimal u hu
  have hImage32Reverse : exitCarry (aligned W.tail 1 0).reverse 0=1 := by
    simpa only [hImage32,List.reverse_cons,exit_append,exitCarry,u] using hQ32
  have hMap32 : paddedScan (aligned A 1 0) 1 0 (3+u) 8=B++[16] := by
    have hh := congrArg List.tail hEarly.phase32_tail_map
    rw [hImage32Reverse,hImage32,padded_scan_cons,hVWord] at hh
    change paddedScan (aligned A 1 0) (13/10) 0 ((13+u)%10) 8=B++[16] at hh
    simpa only [Nat.reduceDiv,hR32] using hh

  have hImage34 : aligned V.tail 0 1=15::aligned B 0 1 := by
    simpa only [hBR,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using (congrArg (fun X : List Nat => aligned X 0 1) hVWord).trans
        (aligned_cons 7 B 0 1)
  have hImageB : bounded (aligned B 0 1) := fun n hn =>
    hEarly.image34_tail_bounded n
      (by rw [hImage34]; exact List.mem_cons_of_mem 15 hn)
  let v := exitCarry (aligned B 0 1).reverse 1
  have hv : v≤1 := exit_bound (aligned B 0 1).reverse 1 (by decide)
    (fun n hn => hImageB n (List.mem_reverse.mp hn))
  obtain ⟨hQ34,hR34⟩ := fifteen_decimal v hv
  have hImage34Reverse : exitCarry (aligned V.tail 0 1).reverse 1=1 := by
    simpa only [hImage34,List.reverse_cons,exit_append,exitCarry,v] using hQ34
  have hMap34 : paddedScan (aligned B 0 1) 1 1 (5+v) 4=C++[10] := by
    have hh := congrArg List.tail hEarly.phase34_tail_map
    rw [hVZero,hImage34Reverse,hImage34,padded_scan_cons,hPWord] at hh
    change paddedScan (aligned B 0 1) ((15+1)/10) 1 ((15+v)%10) 4=C++[10] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hR34] using hh

  have hImage36 : aligned P.tail 1 1=5::aligned C 1 1 := by
    simpa only [hZ9,Nat.reduceSub,C] using hCut.image36
  have hImageC : bounded (aligned C 1 1) := fun n hn =>
    hEarly.image36_tail_bounded n
      (by rw [hImage36]; exact List.mem_cons_of_mem 5 hn)
  obtain ⟨w,hwDef,hwBit,hResidual36⟩ := hCut.phase36_residual
  have hMap36 : paddedScan (aligned C 1 1) 0 0
      (5+exitCarry (aligned C 1 1).reverse 0) 2=D++[4] := by
    simpa only [hZ9,Nat.reduceSub,hwDef,C,D] using hResidual36
  exact phase32_phase34_phase36_twelve_tail_impossible
    A B C D hA hB hC hD hImageA hImageB hImageC hStateA
    hAR hBR hCR hDZero hMap32 hMap34 hMap36

end B581DHeadTenZeroPositiveTwelveExclusion
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHeadTenZeroPositiveTwelveExclusion.phase35_second_twelve_excluded
