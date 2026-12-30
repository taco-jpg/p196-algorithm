import P196.Direct196Nongrowth.KFourUnitFourYHighDownstreamCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourYHighDownstreamCore

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hCut : TripleLowCut q L i) (hSeven : q i = 7) :
    7 ≤ q (i + 1) :=
  @seven_low_exit_next_lower q L i hC hroom hCut hSeven

example (Y A B G E : Nat → Nat) (V U i : Nat) : Prop :=
  FourteenSevenNext Y A B G E V U i

example (Y A B G E : Nat → Nat) (V U i : Nat)
    (incoming_current : A i = 8)
    (source_current : B i = 18)
    (middle_current : G i = 16)
    (source_back_next : backCarry B U (i + 1) = 0)
    (y_low_next : carry Y (i + 1) = 1)
    (y_back_next : backCarry Y V (i + 1) = 0)
    (source_next : B (i + 1) = 9)
    (middle_next : G (i + 1) = 9)
    (output_next : E (i + 1) = 7)
    (source_low_after : carry B (i + 1 + 1) = 1)
    (source_back_after : backCarry B U (i + 1 + 1) = 0)
    (middle_low_after : carry G (i + 1 + 1) = 1)
    (middle_back_next : backCarry G U (i + 1) = 1)
    (middle_back_after : backCarry G U (i + 1 + 1) = 1)
    (y_low_after : carry Y (i + 1 + 1) = 0)
    (alternatives :
      (Y (i + 1) = 0 ∧ A (i + 1) = 1 ∧
        carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0 ∧
        backCarry Y V (i + 1 + 1) = 0) ∨
      (Y (i + 1) = 4 ∧ A (i + 1) = 10 ∧
        carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1 ∧
        backCarry Y V (i + 1 + 1) = 1)) :
    FourteenSevenNext Y A B G E V U i :=
  @FourteenSevenNext.mk Y A B G E V U i incoming_current source_current
    middle_current source_back_next y_low_next y_back_next source_next
    middle_next output_next source_low_after source_back_after middle_low_after
    middle_back_next middle_back_after y_low_after alternatives

example
    (Y A B G E : Nat → Nat) (V U i : Nat)
    (hY : Admissible V Y) (hYng : carry Y V = 0)
    (hYA : ∀ k, k < V → nextColumns Y V k = A k)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V)
    (hYLow : carry Y i = 0) (hYBack : backCarry Y V i = 1)
    (hY14 : Y i = 14) (hE7 : E i = 7) :
    FourteenSevenNext Y A B G E V U i :=
  @fourteen_seven_next Y A B G E V U i hY hYng hYA hC hD hroom hYLow hYBack hY14 hE7

example (Y A B G E : Nat → Nat) (V U i : Nat) : Prop :=
  YHighDepartureCases Y A B G E V U i

example
    (Y A B G E : Nat → Nat) (V U i : Nat)
    (hY : Admissible V Y) (hYng : carry Y V = 0)
    (hYA : ∀ k, k < V → nextColumns Y V k = A k)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V)
    (hYLow : carry Y i = 0) (hYBack : backCarry Y V i = 1)
    (hLarge : 10 ≤ Y i) (hNotSix : E i ≠ 6) :
    YHighDepartureCases Y A B G E V U i :=
  @first_y_high_departure_downstream Y A B G E V U i hY hYng hYA hC hD hroom hYLow hYBack hLarge hNotSix

#print axioms seven_low_exit_next_lower
#print axioms FourteenSevenNext
#print axioms FourteenSevenNext.mk
#print axioms fourteen_seven_next
#print axioms YHighDepartureCases
#print axioms first_y_high_departure_downstream

example (q : Nat → Nat) (L i : Nat) : Prop :=
  @SevenStartCut q L i

example (q : Nat → Nat) (L i : Nat) : Prop :=
  @SevenStableCut q L i

example
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hCut : TripleLowCut q L i)
    (hSeven : q i = 7) (hNext : q (i + 1) = 7) :
    SevenStartCut q L (i + 1) ∧
      row1 q L i = 14 ∧ row2 q L i = 9 ∧ row3 q L i = 9 ∧
      ¬ TripleLowCut q L (i + 1) :=
  @seven_pair_start q L i hC hroom hCut hSeven hNext

example (q : Nat → Nat) (L i : Nat) : Prop :=
  @SevenStableCell q L i

example
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hs : SevenStableCut q L i) :
    q i ≠ 1 ∧ q i ≠ 6 ∧ q i ≠ 11 ∧ q i ≠ 16 :=
  @seven_stable_forbidden q L i hC hi hs

example
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hs : SevenStableCut q L i) (hZero : q i = 0) :
    TripleLowCut q L (i + 1) :=
  @seven_stable_zero_reset q L i hC hi hs hZero

example (q : Nat → Nat) (L i : Nat) : Prop :=
  @SevenEarlyEscape q L i

example
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hs : SevenStartCut q L i) (hSeven : q i = 7) :
    SevenEarlyEscape q L (i + 1) ∨ SevenStableCut q L (i + 1) :=
  @seven_start_successor q L i hC hroom hs hSeven

example (q : Nat → Nat) (L j k : Nat) : Prop :=
  @SevenRunToHigh q L j k

example
    (q : Nat → Nat) (L j k : Nat)
    (hC : LowWordContext q L) (hCut : TripleLowCut q L j)
    (hSeven : q j = 7) (hNext : q (j + 1) = 7)
    (hjk : j + 1 ≤ k) (hk : 2 * k < L) (hHigh : 10 ≤ q k) :
    SevenRunToHigh q L j k :=
  @seven_run_to_high q L j k hC hCut hSeven hNext hjk hk hHigh

#print axioms SevenStartCut
#print axioms SevenStableCut
#print axioms seven_pair_start
#print axioms SevenStableCell
#print axioms seven_stable_forbidden
#print axioms seven_stable_zero_reset
#print axioms SevenEarlyEscape
#print axioms seven_start_successor
#print axioms SevenRunToHigh
#print axioms seven_run_to_high

example
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi4 : 4 ≤ i) (hi : i < U)
    (hOne : E (i - 1) = 7) (hTwo : E (i - 2) = 7)
    (hThree : E (i - 3) = 7) : E i ≠ 18 :=
  @growing_seven_triple_not_eighteen G E U i hG hGrow hMap hi4 hi hOne hTwo hThree

example (q : Nat → Nat) (L j k : Nat) : Prop :=
  @SevenRunWithoutEighteen q L j k

example
    (A B G E : Nat → Nat) (V U j k : Nat)
    (hC : CoupledRows A B G E V U) (hj : 3 ≤ j)
    (hStart : E j = 7) (hGStart : G j = 16)
    (hRun : SevenRunToHigh E (U + 1) j k) :
    SevenRunWithoutEighteen E (U + 1) j k :=
  @seven_run_without_eighteen A B G E V U j k hC hj hStart hGStart hRun

#print axioms growing_seven_triple_not_eighteen
#print axioms SevenRunWithoutEighteen
#print axioms seven_run_without_eighteen

example
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hE : Admissible (U + 1) E)
    (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi4 : 4 ≤ i) (hiU : i < U)
    (hOne : E (i - 1) = 7) (hTwo : E (i - 2) = 7)
    (hThree : E (i - 3) = 7) (hSeventeen : E i = 17) :
    G (i - 2) = 0 ∧ G (i - 1) = 7 ∧ G i = 9 ∧
      carry G (i - 1) = 0 ∧ backCarry G U (i - 1) = 0 ∧
      carry G i = 0 ∧ backCarry G U i = 1 ∧
      carry G (i + 1) = 0 ∧ backCarry G U (i + 1) = 1 ∧
      carry E (i + 1) = 1 ∧ backCarry E (U + 1) (i + 1) = 0 :=
  @growing_seven_triple_seventeen_reflected_zero G E U i hG hE hGrow hMap hi4 hiU hOne hTwo hThree hSeventeen

example (B : Nat → Nat) (U i : Nat) : Prop :=
  @SeventeenSourceCases B U i

example (B G E : Nat → Nat) (U i : Nat) : Prop :=
  @SeventeenAncestorCut B G E U i

example
    (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hi4 : 4 ≤ i) (hHalf : 2 * i < U + 1)
    (hOne : E (i - 1) = 7) (hTwo : E (i - 2) = 7)
    (hThree : E (i - 3) = 7) (hSeventeen : E i = 17) :
    SeventeenAncestorCut B G E U i :=
  @seventeen_ancestor_cut A B G E V U i hC hi4 hHalf hOne hTwo hThree hSeventeen

example (B G E : Nat → Nat) (U j k : Nat) : Prop :=
  @SevenRunWithSeventeenPorts B G E U j k

example
    (Y A B G E : Nat → Nat) (V U j k : Nat)
    (hC : CoupledRows A B G E V U) (hj : 3 ≤ j)
    (hStart : E j = 7) (hPorts : FourteenSevenNext Y A B G E V U j)
    (hRun : SevenRunWithoutEighteen E (U + 1) j k) :
    SevenRunWithSeventeenPorts B G E U j k :=
  @seven_run_with_seventeen_ports Y A B G E V U j k hC hj hStart hPorts hRun

#print axioms growing_seven_triple_seventeen_reflected_zero
#print axioms SeventeenSourceCases
#print axioms SeventeenAncestorCut
#print axioms seventeen_ancestor_cut
#print axioms SevenRunWithSeventeenPorts
#print axioms seven_run_with_seventeen_ports
