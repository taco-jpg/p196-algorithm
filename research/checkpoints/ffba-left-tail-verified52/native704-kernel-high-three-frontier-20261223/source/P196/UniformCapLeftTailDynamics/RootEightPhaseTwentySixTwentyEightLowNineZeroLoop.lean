import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightLowNineLateStates

/-! The exact coupled zero-cell state preserves both complete residual maps.
Each surviving low-nine arm has a local late-map witness at every length
at least six. This does not construct an actual physical return or an
earlier phase20/22/24 predecessor. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightLowNineSuffix
open PhaseTwentyFourLowNineActualRestriction
open PhaseTwentySixTwentyEightLowNineLateStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightLowNineZeroLoop

def zeroPad : Nat → List Nat → List Nat
  | 0, A => A
  | n+1, A => 0::zeroPad n A

abbrev ZeroLateTail (A N D K E : List Nat) : Prop :=
  bounded A ∧ bounded N ∧ bounded D ∧ bounded K ∧ bounded E ∧
  exitCarry A 0=0 ∧ exitCarry A.reverse 0=0 ∧
  N=N152CarrySeparation.NeutralRunInverse.aligned A 0 0 ∧
  exitCarry N 0=0 ∧ exitCarry N.reverse 0=0 ∧
  D++[16]=phase38Scan N 0 0 ∧
  exitCarry D 0=1 ∧ exitCarry D.reverse 1=0 ∧
  K=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 ∧
  exitCarry K 0=0 ∧ exitCarry K.reverse 1=0 ∧
  E++[10]=paddedScan K 0 1 0 4 ∧ exitCarry E 0=1

private theorem bounded_two (a b : Nat)
    (ha : a≤18) (hb : b≤18) : bounded [a,b] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact ha
  · exact hb

private theorem bounded_zero (A : List Nat) (hA : bounded A) : bounded (0::A) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · decide
  · exact hA x hx

private theorem bounded_four_cons (a b c d : Nat) (A : List Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hA : bounded A) :
    bounded (a::b::c::d::A) := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|rfl|hx
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact hA x hx

theorem zero_late_tail_step
    (A N D K E : List Nat) (h : ZeroLateTail A N D K E) :
    ZeroLateTail (0::A) (0::N) (0::D) (0::K) (0::E) := by
  obtain ⟨hA,hN,hD,hK,hE,hAf,hAr,hNword,hNf,hNr,hDmap,
    hDf,hDr,hKword,hKf,hKr,hEmap,hEf⟩ := h
  have hAf0 : exitCarry (0::A) 0=0 := by
    simpa only [exitCarry,Nat.zero_add,Nat.zero_div] using hAf
  have hAr0 : exitCarry (0::A).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hAr,Nat.zero_add,Nat.zero_div]
  have hNword0 : 0::N=N152CarrySeparation.NeutralRunInverse.aligned (0::A) 0 0 := by
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,hAr,
      Nat.zero_add,Nat.zero_mod,Nat.zero_div] using congrArg (List.cons 0) hNword
  have hNf0 : exitCarry (0::N) 0=0 := by
    simpa only [exitCarry,Nat.zero_add,Nat.zero_div] using hNf
  have hNr0 : exitCarry (0::N).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hNr,Nat.zero_add,Nat.zero_div]
  have hDmap0 : (0::D)++[16]=phase38Scan (0::N) 0 0 := by
    simpa only [List.cons_append,phase38_scan_cons,hNr,
      Nat.zero_add,Nat.zero_mod,Nat.zero_div] using congrArg (List.cons 0) hDmap
  have hDf0 : exitCarry (0::D) 0=1 := by
    simpa only [exitCarry,Nat.zero_add,Nat.zero_div] using hDf
  have hDr0 : exitCarry (0::D).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hDr,Nat.zero_add,Nat.zero_div]
  have hKword0 : 0::K=N152CarrySeparation.NeutralRunInverse.aligned (0::D) 0 1 := by
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,hDr,
      Nat.zero_add,Nat.zero_mod,Nat.zero_div] using congrArg (List.cons 0) hKword
  have hKf0 : exitCarry (0::K) 0=0 := by
    simpa only [exitCarry,Nat.zero_add,Nat.zero_div] using hKf
  have hKr0 : exitCarry (0::K).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hKr,Nat.zero_add,Nat.zero_div]
  have hEmap0 : (0::E)++[10]=paddedScan (0::K) 0 1 0 4 := by
    simpa only [List.cons_append,padded_scan_cons,hKr,
      Nat.zero_add,Nat.zero_mod,Nat.zero_div] using congrArg (List.cons 0) hEmap
  have hEf0 : exitCarry (0::E) 0=1 := by
    simpa only [exitCarry,Nat.zero_add,Nat.zero_div] using hEf
  exact ⟨bounded_zero A hA,bounded_zero N hN,bounded_zero D hD,
    bounded_zero K hK,bounded_zero E hE,hAf0,hAr0,hNword0,hNf0,hNr0,hDmap0,
    hDf0,hDr0,hKword0,hKf0,hKr0,hEmap0,hEf0⟩

theorem zero_late_tail_state (n : Nat) :
    ZeroLateTail (zeroPad n [2,4]) (zeroPad n [4,8])
      (zeroPad n [4,12]) (zeroPad n [9,5]) (zeroPad n [9,14]) := by
  induction n with
  | zero =>
    exact ⟨bounded_two 2 4 (by decide) (by decide),
      bounded_two 4 8 (by decide) (by decide),
      bounded_two 4 12 (by decide) (by decide),
      bounded_two 9 5 (by decide) (by decide),
      bounded_two 9 14 (by decide) (by decide),
      by decide +kernel,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  | succ n ih =>
    exact zero_late_tail_step (zeroPad n [2,4]) (zeroPad n [4,8])
      (zeroPad n [4,12]) (zeroPad n [9,5]) (zeroPad n [9,14]) ih

theorem zero_pad_length (n : Nat) (A : List Nat) :
    (zeroPad n A).length=n+A.length := by
  induction n with
  | zero => simp only [zeroPad,Nat.zero_add]
  | succ n ih =>
    simp only [zeroPad,List.length_cons,ih]
    omega

def loopSource (n : Nat) : List Nat := 10::0::0::0::zeroPad n [2,4]

def loopMiddle : Nat → Nat → List Nat
  | 2,n => 8::2::1::0::zeroPad n [4,12]
  | _,n => 7::1::1::0::zeroPad n [4,12]

def loopOutput : Nat → Nat → List Nat
  | 2,n => 16::11::6::2::zeroPad n [9,14]
  | _,n => 14::7::4::2::zeroPad n [9,14]

theorem low_three_late_loop_0 (n : Nat) :
    LowThreeLateState (loopSource n) (loopMiddle 0 n) (loopOutput 0 n) 0 := by
  obtain ⟨hA,hN0,hD,hK0,hE,hAf,hAr,hNword,hNf,hNr,hDmap,
    hDf,hDr,hKword,hKf,hKr,hEmap,hEf⟩ := zero_late_tail_state n
  have hW : bounded (loopSource n) := by
    change bounded (10::0::0::0::zeroPad n [2,4])
    exact bounded_four_cons 10 0 0 0 _ (by decide) (by decide) (by decide) (by decide) hA
  have hY : bounded (loopMiddle 0 n) := by
    change bounded (7::1::1::0::zeroPad n [4,12])
    exact bounded_four_cons 7 1 1 0 _ (by decide) (by decide) (by decide) (by decide) hD
  have hR : bounded (loopOutput 0 n) := by
    change bounded (14::7::4::2::zeroPad n [9,14])
    exact bounded_four_cons 14 7 4 2 _ (by decide) (by decide) (by decide) (by decide) hE
  have hWf : exitCarry (loopSource n) (lowFourInlet 0)=0 := by
    simp only [loopSource,lowFourInlet,exitCarry,hAf,Nat.reduceAdd,Nat.reduceDiv]
  have hWr : exitCarry (loopSource n).reverse 0=1 := by
    simp only [loopSource,List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hYf : exitCarry (loopMiddle 0 n) 0=1 := by
    simp only [loopMiddle,exitCarry,hDf,Nat.reduceAdd,Nat.reduceDiv]
  have hYr : exitCarry (loopMiddle 0 n).reverse 1=0 := by
    simp only [loopMiddle,List.reverse_cons,exit_append,exitCarry,hDr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hRf : exitCarry (loopOutput 0 n) 1=1 := by
    simp only [loopOutput,exitCarry,hEf,Nat.reduceAdd,Nat.reduceDiv]
  have hNfull :
      N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) 0 0=
      0::1::0::0::zeroPad n [4,8] := by
    simp only [loopSource,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hAr,←hNword,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,Nat.zero_add]
  have hKfull :
      N152CarrySeparation.NeutralRunInverse.aligned (loopMiddle 0 n) 0 1=
      14::2::2::0::zeroPad n [9,5] := by
    simp only [loopMiddle,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hDr,←hKword,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,Nat.zero_add]
  have hN : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) (lowFourInlet 0) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) 0 0)
    rw [hNfull]
    exact bounded_four_cons 0 1 0 0 _ (by decide) (by decide) (by decide) (by decide) hN0
  have hK : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (loopMiddle 0 n) 0 1) := by
    rw [hKfull]
    exact bounded_four_cons 14 2 2 0 _ (by decide) (by decide) (by decide) (by decide) hK0
  have hDscan : paddedScan (zeroPad n [4,8]) 0 0 0 8=zeroPad n [4,12]++[16] :=
    hDmap.symm
  have h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (lowFourPrefix 0++loopSource n) 0 0)
      0 0 0 8=(5::11::10::15::1::6::6::9::loopMiddle 0 n)++[16] := by
    simp only [lowFourPrefix,List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hWr,hNfull,hNr,padded_scan_cons,
      loopSource,hAr,←hNword,loopMiddle,hDscan,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add]
  have h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::loopMiddle 0 n) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          (5::11::10::15::1::6::6::9::loopMiddle 0 n) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::loopOutput 0 n)++[10] := by
    simp only [List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hYr,hKfull,hKr,padded_scan_cons,
      loopMiddle,hDr,←hKword,loopOutput,←hEmap,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add]
  have hCut := phase26_phase28_low_four_complete_suffix
    (loopSource n) (loopMiddle 0 n) (loopOutput 0 n) 0
    (by decide) hW hY hN hK h26 h28
  have hHeads : LowThreeHeadRows 0 ((loopSource n).headD 0) := by
    change LowThreeHeadRows 0 10
    decide
  exact ⟨hHeads,hW,hY,hR,hN,hK,hWf,hYf,hRf,hCut⟩


theorem low_three_late_loop_2 (n : Nat) :
    LowThreeLateState (loopSource n) (loopMiddle 2 n) (loopOutput 2 n) 2 := by
  obtain ⟨hA,hN0,hD,hK0,hE,hAf,hAr,hNword,hNf,hNr,hDmap,
    hDf,hDr,hKword,hKf,hKr,hEmap,hEf⟩ := zero_late_tail_state n
  have hW : bounded (loopSource n) := by
    change bounded (10::0::0::0::zeroPad n [2,4])
    exact bounded_four_cons 10 0 0 0 _ (by decide) (by decide) (by decide) (by decide) hA
  have hY : bounded (loopMiddle 2 n) := by
    change bounded (8::2::1::0::zeroPad n [4,12])
    exact bounded_four_cons 8 2 1 0 _ (by decide) (by decide) (by decide) (by decide) hD
  have hR : bounded (loopOutput 2 n) := by
    change bounded (16::11::6::2::zeroPad n [9,14])
    exact bounded_four_cons 16 11 6 2 _ (by decide) (by decide) (by decide) (by decide) hE
  have hWf : exitCarry (loopSource n) (lowFourInlet 2)=0 := by
    simp only [loopSource,lowFourInlet,exitCarry,hAf,Nat.reduceAdd,Nat.reduceDiv]
  have hWr : exitCarry (loopSource n).reverse 0=1 := by
    simp only [loopSource,List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hYf : exitCarry (loopMiddle 2 n) 0=1 := by
    simp only [loopMiddle,exitCarry,hDf,Nat.reduceAdd,Nat.reduceDiv]
  have hYr : exitCarry (loopMiddle 2 n).reverse 1=0 := by
    simp only [loopMiddle,List.reverse_cons,exit_append,exitCarry,hDr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hRf : exitCarry (loopOutput 2 n) 1=1 := by
    simp only [loopOutput,exitCarry,hEf,Nat.reduceAdd,Nat.reduceDiv]
  have hNfull :
      N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) 1 0=
      1::1::0::0::zeroPad n [4,8] := by
    simp only [loopSource,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hAr,←hNword,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,Nat.zero_add]
  have hKfull :
      N152CarrySeparation.NeutralRunInverse.aligned (loopMiddle 2 n) 0 1=
      16::4::2::0::zeroPad n [9,5] := by
    simp only [loopMiddle,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hDr,←hKword,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,Nat.zero_add]
  have hN : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) (lowFourInlet 2) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) 1 0)
    rw [hNfull]
    exact bounded_four_cons 1 1 0 0 _ (by decide) (by decide) (by decide) (by decide) hN0
  have hK : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (loopMiddle 2 n) 0 1) := by
    rw [hKfull]
    exact bounded_four_cons 16 4 2 0 _ (by decide) (by decide) (by decide) (by decide) hK0
  have hDscan : paddedScan (zeroPad n [4,8]) 0 0 0 8=zeroPad n [4,12]++[16] :=
    hDmap.symm
  have h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (lowFourPrefix 2++loopSource n) 0 0)
      0 0 0 8=(5::11::10::15::1::6::6::9::loopMiddle 2 n)++[16] := by
    simp only [lowFourPrefix,List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hWr,hNfull,hNr,padded_scan_cons,
      loopSource,hAr,←hNword,loopMiddle,hDscan,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add]
  have h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::loopMiddle 2 n) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          (5::11::10::15::1::6::6::9::loopMiddle 2 n) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::loopOutput 2 n)++[10] := by
    simp only [List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hYr,hKfull,hKr,padded_scan_cons,
      loopMiddle,hDr,←hKword,loopOutput,←hEmap,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add]
  have hCut := phase26_phase28_low_four_complete_suffix
    (loopSource n) (loopMiddle 2 n) (loopOutput 2 n) 2
    (by decide) hW hY hN hK h26 h28
  have hHeads : LowThreeHeadRows 2 ((loopSource n).headD 0) := by
    change LowThreeHeadRows 2 10
    decide
  exact ⟨hHeads,hW,hY,hR,hN,hK,hWf,hYf,hRf,hCut⟩


theorem low_three_late_loop_3 (n : Nat) :
    LowThreeLateState (loopSource n) (loopMiddle 3 n) (loopOutput 3 n) 3 := by
  obtain ⟨hA,hN0,hD,hK0,hE,hAf,hAr,hNword,hNf,hNr,hDmap,
    hDf,hDr,hKword,hKf,hKr,hEmap,hEf⟩ := zero_late_tail_state n
  have hW : bounded (loopSource n) := by
    change bounded (10::0::0::0::zeroPad n [2,4])
    exact bounded_four_cons 10 0 0 0 _ (by decide) (by decide) (by decide) (by decide) hA
  have hY : bounded (loopMiddle 3 n) := by
    change bounded (7::1::1::0::zeroPad n [4,12])
    exact bounded_four_cons 7 1 1 0 _ (by decide) (by decide) (by decide) (by decide) hD
  have hR : bounded (loopOutput 3 n) := by
    change bounded (14::7::4::2::zeroPad n [9,14])
    exact bounded_four_cons 14 7 4 2 _ (by decide) (by decide) (by decide) (by decide) hE
  have hWf : exitCarry (loopSource n) (lowFourInlet 3)=0 := by
    simp only [loopSource,lowFourInlet,exitCarry,hAf,Nat.reduceAdd,Nat.reduceDiv]
  have hWr : exitCarry (loopSource n).reverse 0=1 := by
    simp only [loopSource,List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hYf : exitCarry (loopMiddle 3 n) 0=1 := by
    simp only [loopMiddle,exitCarry,hDf,Nat.reduceAdd,Nat.reduceDiv]
  have hYr : exitCarry (loopMiddle 3 n).reverse 1=0 := by
    simp only [loopMiddle,List.reverse_cons,exit_append,exitCarry,hDr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hRf : exitCarry (loopOutput 3 n) 1=1 := by
    simp only [loopOutput,exitCarry,hEf,Nat.reduceAdd,Nat.reduceDiv]
  have hNfull :
      N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) 0 0=
      0::1::0::0::zeroPad n [4,8] := by
    simp only [loopSource,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hAr,←hNword,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,Nat.zero_add]
  have hKfull :
      N152CarrySeparation.NeutralRunInverse.aligned (loopMiddle 3 n) 0 1=
      14::2::2::0::zeroPad n [9,5] := by
    simp only [loopMiddle,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hDr,←hKword,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,Nat.zero_add]
  have hN : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) (lowFourInlet 3) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned (loopSource n) 0 0)
    rw [hNfull]
    exact bounded_four_cons 0 1 0 0 _ (by decide) (by decide) (by decide) (by decide) hN0
  have hK : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (loopMiddle 3 n) 0 1) := by
    rw [hKfull]
    exact bounded_four_cons 14 2 2 0 _ (by decide) (by decide) (by decide) (by decide) hK0
  have hDscan : paddedScan (zeroPad n [4,8]) 0 0 0 8=zeroPad n [4,12]++[16] :=
    hDmap.symm
  have h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (lowFourPrefix 3++loopSource n) 0 0)
      0 0 0 8=(5::11::10::15::1::6::6::9::loopMiddle 3 n)++[16] := by
    simp only [lowFourPrefix,List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hWr,hNfull,hNr,padded_scan_cons,
      loopSource,hAr,←hNword,loopMiddle,hDscan,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add]
  have h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::loopMiddle 3 n) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          (5::11::10::15::1::6::6::9::loopMiddle 3 n) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::loopOutput 3 n)++[10] := by
    simp only [List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,hYr,hKfull,hKr,padded_scan_cons,
      loopMiddle,hDr,←hKword,loopOutput,←hEmap,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add]
  have hCut := phase26_phase28_low_four_complete_suffix
    (loopSource n) (loopMiddle 3 n) (loopOutput 3 n) 3
    (by decide) hW hY hN hK h26 h28
  have hHeads : LowThreeHeadRows 3 ((loopSource n).headD 0) := by
    change LowThreeHeadRows 3 10
    decide
  exact ⟨hHeads,hW,hY,hR,hN,hK,hWf,hYf,hRf,hCut⟩

theorem low_three_late_each_length (m k : Nat)
    (hm : 6≤m) (hk : k=0 ∨ k=2 ∨ k=3) :
    ∃ W Y R, LowThreeLateState W Y R k ∧
      W.length=m ∧ Y.length=m ∧ R.length=m := by
  have hn : m-6+6=m := by omega
  have hState : LowThreeLateState (loopSource (m-6))
      (loopMiddle k (m-6)) (loopOutput k (m-6)) k := by
    rcases hk with rfl|rfl|rfl
    · exact low_three_late_loop_0 (m-6)
    · exact low_three_late_loop_2 (m-6)
    · exact low_three_late_loop_3 (m-6)
  refine ⟨loopSource (m-6),loopMiddle k (m-6),loopOutput k (m-6),hState,?_,?_,?_⟩
  · simp only [loopSource,List.length_cons,zero_pad_length,List.length_nil]
    omega
  · rcases hk with rfl|rfl|rfl <;>
      simp only [loopMiddle,List.length_cons,zero_pad_length,List.length_nil] <;> omega
  · rcases hk with rfl|rfl|rfl <;>
      simp only [loopOutput,List.length_cons,zero_pad_length,List.length_nil] <;> omega

#print axioms bounded_two
#print axioms bounded_zero
#print axioms bounded_four_cons
#print axioms zero_late_tail_step
#print axioms zero_late_tail_state
#print axioms zero_pad_length
#print axioms low_three_late_loop_0
#print axioms low_three_late_loop_2
#print axioms low_three_late_loop_3
#print axioms low_three_late_each_length
end PhaseTwentySixTwentyEightLowNineZeroLoop
end UniformCapLeftTailDynamics
