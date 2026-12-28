import NormalSixteenUpperNineMatchedReturn

namespace P196.Research.NormalSixteenMatchedReturnPositiveNext
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalSixteenExit

open P196.Research.NormalSixteenZeroCutExclusion

open P196.Research.NormalSixteenLowerWrapSuccessor
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NormalSixteenComplementaryEntry

open P196.Research.NormalSixteenEighteenFilter

open P196.Research.NormalSixteenTerminalRoom

open P196.Research.NormalSixteenNineFilter

open P196.Research.NormalSixteenNextAncestor

open P196.Research.NormalSixteenNineReturn
open P196.Research.ComplementaryFutureNineEighteenNine

open P196.Research.NormalSixteenEighteenNineExclusion

open P196.Research.NormalSixteenEighteenAncestors

open P196.Research.NormalSixteenEighteenFutureSupport

open P196.Research.NormalSixteenEighteenFiveExclusion

open P196.Research.NormalSixteenTwelveMatchedReturn

open P196.Research.NormalSixteenZeroFutureReturn

open P196.Research.NormalSixteenZeroReturnRecurrence

open P196.Research.NormalSixteenZeroSuccessorAncestors

open P196.Research.NormalSixteenZeroNextNineExclusion

open P196.Research.NormalSixteenEighteenReturnSuccessor

open P196.Research.NormalSixteenEighteenFiveReturn

open P196.Research.NormalSixteenFiveNextPorts

open P196.Research.NormalSixteenFiveUpperFour

open P196.Research.NormalSixteenUpperFourSuccessor

open P196.Research.NormalSixteenUpperFourTenExclusion

open P196.Research.NormalSixteenUpperFourSixteenExclusion

open P196.Research.NormalSixteenSixRowsFutureCut

open P196.Research.NormalSixteenSixRowsLowCarryPersistence
open P196.Research.ActualAncestorPhaseClosure

open P196.Research.NormalSixteenSixRowsAncestorTransition

open P196.Research.NormalSixteenUpperNineAncestorRun

open P196.Research.NormalSixteenUpperNineMatchedReturn

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi




private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2




private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl




private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc




private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h




private theorem carry_bit_cases (a : Nat) (bound : a ≤ 1) : a = 0 ∨ a = 1 := by
  omega

private theorem small_base_sum (base bit : Nat) (bounded : base ≤ 5) (one : bit ≤ 1) :
    base + bit < 10 := by
  omega

private theorem small_predecessor (base p : Nat) (bounded : base ≤ 5)
    (previous : p + 1 = base) : p < 10 := by
  omega

private theorem exit_div_one (u base : Nat)
    (values : base = 2 ∨ base = 3 ∨ base = 5) (current : u = base + 9) :
    u / 10 = 1 := by
  rcases values with rfl | rfl | rfl
  all_goals subst u
  all_goals decide

private theorem predecessor_sum_value (base p u : Nat)
    (previous : p + 1 = base) (value : u = base + p) :
    u = 2 * base - 1 := by
  omega

private theorem zero_next_rows_impossible
    (base u0 t0 r0 q0 ah bh ch u t r q a b c : Nat)
    (rows : UpperFourSixRows u0 t0 r0 q0 ah bh ch)
    (positive : 1 ≤ base) (current : u0 = base + 9)
    (nextU : u = 2 * base - 1)
    (aBit : a ≤ 1) (bBit : b ≤ 1) (cBit : c ≤ 1)
    (uHigh : (u + a) / 10 = ah)
    (tHigh : (t + b) / 10 = bh)
    (rHigh : (r + c) / 10 = ch)
    (eqT : t = (u + 1) % 10 + (u + a) % 10)
    (eqR : r = (t + (t0 + 1) / 10) % 10 + (t + b) % 10)
    (eqQ : q = (r + (r0 + 1) / 10) % 10 + (r + c) % 10)
    (nextSupport : q0 = 9 → 9 ≤ q) : False := by
  rcases rows with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have fixedBase : base = 0 := Nat.add_right_cancel current.symm
    subst base
    omega
  · have fixedBase : base = 2 := Nat.add_right_cancel current.symm
    subst base
    have fixedU : u = 3 := nextU
    subst u
    rcases carry_bit_cases a aBit with rfl | rfl
    all_goals rcases carry_bit_cases b bBit with rfl | rfl
    all_goals rcases carry_bit_cases c cBit with rfl | rfl
    all_goals
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqT
      subst t
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqR
      subst r
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqQ
      subst q
      simp at uHigh tHigh rHigh nextSupport
  · have fixedBase : base = 2 := Nat.add_right_cancel current.symm
    subst base
    have fixedU : u = 3 := nextU
    subst u
    rcases carry_bit_cases a aBit with rfl | rfl
    all_goals rcases carry_bit_cases b bBit with rfl | rfl
    all_goals rcases carry_bit_cases c cBit with rfl | rfl
    all_goals
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqT
      subst t
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqR
      subst r
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqQ
      subst q
      simp at uHigh tHigh rHigh nextSupport
  · have fixedBase : base = 2 := Nat.add_right_cancel current.symm
    subst base
    have fixedU : u = 3 := nextU
    subst u
    rcases carry_bit_cases a aBit with rfl | rfl
    all_goals rcases carry_bit_cases b bBit with rfl | rfl
    all_goals rcases carry_bit_cases c cBit with rfl | rfl
    all_goals
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqT
      subst t
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqR
      subst r
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqQ
      subst q
      simp at uHigh tHigh rHigh nextSupport
  · have fixedBase : base = 3 := Nat.add_right_cancel current.symm
    subst base
    have fixedU : u = 5 := nextU
    subst u
    rcases carry_bit_cases a aBit with rfl | rfl
    all_goals rcases carry_bit_cases b bBit with rfl | rfl
    all_goals rcases carry_bit_cases c cBit with rfl | rfl
    all_goals
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqT
      subst t
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqR
      subst r
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqQ
      subst q
      simp at uHigh tHigh rHigh nextSupport
  · have fixedBase : base = 5 := Nat.add_right_cancel current.symm
    subst base
    have fixedU : u = 9 := nextU
    subst u
    rcases carry_bit_cases a aBit with rfl | rfl
    all_goals rcases carry_bit_cases b bBit with rfl | rfl
    all_goals rcases carry_bit_cases c cBit with rfl | rfl
    all_goals
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqT
      subst t
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqR
      subst r
      try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eqQ
      subst q
      simp at uHigh tHigh rHigh nextSupport

private theorem same_return_next_predecessor_ne_base
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (returned : MatchedReturn A P U V L i base) :
    P (i + 1) ≠ base := by
  intro pNext
  obtain ⟨_matched,bases,pbase,uCurrent,_aCurrent,_aLow,_aBack,pl,
    ul,tl,rl,_uh,_th,_rh,rows,_nonNine,_ports,room,_nextMatched,futureNext⟩ := returned
  have bounded : base ≤ 5 := by
    rcases bases with rfl | rfl | rfl <;> decide
  have positive : 1 ≤ base := by
    rcases bases with rfl | rfl | rfl <;> decide
  have roomP : i + 1 < W := by omega
  have roomL : i + 1 < L := by omega
  have bitP := row_bit P W (W - ((i + 1) + 1)) hP (Nat.sub_le _ _)
  have smallP : P (i + 1) + carry P (W - ((i + 1) + 1)) < 10 := by
    simpa only [pNext] using small_base_sum base _ bounded bitP
  have backP : carry P (W - (i + 1)) = 0 := by
    have e := row_high P W (i + 1) hP roomP
    rw [Nat.div_eq_of_lt smallP] at e
    exact e
  have smallBase : base < 10 := Nat.lt_of_le_of_lt bounded (by decide)
  have smallPrevious := small_predecessor base (P i) bounded pbase
  have emit := row_grow P W i hP roomP hGrowP
  rw [hPU (i + 1) (by omega)] at emit
  simp only [pl,pNext,backP,Nat.add_zero,
    Nat.mod_eq_of_lt smallBase,Nat.mod_eq_of_lt smallPrevious] at emit
  have nextU := predecessor_sum_value base (P i) (U (i + 1)) pbase emit
  have lowU : carry U (i + 1) = 1 := by
    have e := row_low U i
    simpa only [ul,Nat.add_zero,exit_div_one (U i) base bases uCurrent] using e
  have lowT : carry (T U L) (i + 1) = (T U L i + 1) / 10 := by
    simpa only [tl] using row_low (T U L) i
  have lowR : carry (R U L) (i + 1) = (R U L i + 1) / 10 := by
    simpa only [rl] using row_low (R U L) i
  have eqT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - ((i + 1) + 1))) % 10 := by
    have e := row_ng U L (i + 1) hU roomL hcU
    change T U L (i + 1) = _ at e
    simpa only [lowU] using e
  have eqR : R U L (i + 1) =
      (T U L (i + 1) + (T U L i + 1) / 10) % 10 +
      (T U L (i + 1) + carry (T U L) (L - ((i + 1) + 1))) % 10 := by
    have e := row_ng (T U L) L (i + 1) hT roomL hcT
    change R U L (i + 1) = _ at e
    simpa only [lowT] using e
  have eqQ : Q U L (i + 1) =
      (R U L (i + 1) + (R U L i + 1) / 10) % 10 +
      (R U L (i + 1) + carry (R U L) (L - ((i + 1) + 1))) % 10 := by
    have e := row_ng (R U L) L (i + 1) hR roomL hcR
    change Q U L (i + 1) = _ at e
    simpa only [lowR] using e
  have nextSupport : Q U L i = 9 → 9 ≤ Q U L (i + 1) := by
    intro nine
    have ports := futureNext nine
    rcases ports.2.2.2.2.2.2 with h | h | h | h | h | h <;> omega
  exact zero_next_rows_impossible base (U i) (T U L i) (R U L i) (Q U L i)
    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1)))
    (carry (R U L) (L - (i + 1)))
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - ((i + 1) + 1)))
    (carry (T U L) (L - ((i + 1) + 1)))
    (carry (R U L) (L - ((i + 1) + 1)))
    rows positive uCurrent nextU
    (row_bit U L _ hU (Nat.sub_le _ _))
    (row_bit (T U L) L _ hT (Nat.sub_le _ _))
    (row_bit (R U L) L _ hR (Nat.sub_le _ _))
    (row_high U L (i + 1) hU roomL).symm
    (row_high (T U L) L (i + 1) hT roomL).symm
    (row_high (R U L) L (i + 1) hR roomL).symm
    eqT eqR eqQ nextSupport

theorem same_matched_return_next_base_positive
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (returned : MatchedReturn A P U V L i base) :
    ∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
      Matched A V (i + 1) nextBase ∧ P (i + 1) = base + nextBase := by
  have noEqual := same_return_next_predecessor_ne_base A P U V W L i base
    hP hU hT hR hWV hLW hGrowP hPU hcU hcT hcR returned
  obtain ⟨_matched,_bases,_pbase,_uCurrent,_aCurrent,_aLow,_aBack,_pl,
    _ul,_tl,_rl,_uh,_th,_rh,_rows,_nonNine,_ports,_room,nextMatched,_futureNext⟩ := returned
  obtain ⟨nextBase,bounded,matched,value⟩ := nextMatched
  have positive : 1 ≤ nextBase := by
    by_cases zero : nextBase = 0
    · have equal : P (i + 1) = base := by
        simpa only [zero,Nat.add_zero] using value
      exact False.elim (noEqual equal)
    · omega
  exact ⟨nextBase,positive,bounded,matched,value⟩

theorem same_upper_matched_arrival_has_positive_next
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i + 1 < V) (hHead : A 0 ≤ 9)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (arrival : MatchedArrival A P U V L i base) :
    MatchedReturn A P U V L i base ∧
    (∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
      Matched A V (i + 1) nextBase ∧ P (i + 1) = base + nextBase) := by
  have returned := same_upper_matched_arrival_returns A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hHead hGrowA hGrowP hAP hPU hcU hcT hcR hcQ hcB hcC hsmall arrival
  have next := same_matched_return_next_base_positive A P U V W L i base
    hP hU hT hR hWV hLW hGrowP hPU hcU hcT hcR returned
  exact ⟨returned,next⟩

theorem same_u26_nine_one_nine_upper_matched_return_positive_next
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    ((    (((
  (
  (
  (
    ((((((((((((((
    (
    (
    (
    (
    (
    (
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        Matched A V 31 (A 31))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → EighteenNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      Matched A V 31 (A 31))) ∧
    (Q U L 30 = 9 → NineNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      (Matched A V 32 (P 32 - A 31) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) ∧
      (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ Matched A V 34 (A 34) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      ZeroFutureReturnRows (U 34) (T U L 34) (R U L 34) (Q U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      ZeroReturnFrame (Q U L) L 34 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34 ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36 ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      AncestorReturnPorts (U 34) (Q U L 34) (U 35) (P 35) (A 34) ∧
      Matched A V 35 (P 35 - A 34) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → ZeroReturnFrame (Q U L) L 38)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ Matched A V 35 5 ∧
        EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ Matched A V 36 5 ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      U 36 = 18 ∧ T U L 36 = 17 ∧ R U L 36 = 14 ∧ Q U L 36 = 9 ∧
      P 36 = 9 ∧ Matched A V 36 4 ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry P 37 = 0 ∧ carry P (W - 36) = 1 ∧ carry P (W - 37) = 1 ∧
      carry U 37 = 1 ∧ carry (T U L) 37 = 1 ∧ carry (R U L) 37 = 1 ∧
      carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 0 ∧ carry (R U L) (L - 37) = 0 ∧
      carry (Q U L) 36 = 0 ∧ carry (Q U L) 37 = 0 ∧
      nextColumns (Q U L) L 36 = 14 + carry (Q U L) (L - 36) ∧
      carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      FiveNextRows (U 37) (T U L 37) (R U L 37) (Q U L 37)
        (carry U (L - 38)) (carry (T U L) (L - 38)) (carry (R U L) (L - 38)) ∧
      (U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9) ∧
      (P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14) ∧
      (P 37 ≤ 11 → Matched A V 37 (P 37 - 4)) ∧
      (P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
        carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry P 38 = P 37 / 10 ∧
      carry (nextColumns (Q U L) L) 37 = 1 ∧
      (Q U L 37 = 9 → carry (Q U L) (L - 37) = 1 ∧
        nextColumns (Q U L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1) ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (Q U L 37 = 9 →
        (Q U L 38 = 9 ∨ Q U L 38 = 10 ∨ Q U L 38 = 11 ∨
          Q U L 38 = 14 ∨ Q U L 38 = 15 ∨ Q U L 38 = 16) ∧
        carry (nextColumns (Q U L) L) 38 = 1 ∧
        (Q U L 38 = 9 → carry (Q U L) (L - 38) = 1 ∧
          nextColumns (Q U L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q U L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q U L) L) ((L + 1) - 39) = 1 →
            P196.Research.FutureNineFrame.Frame (Q U L) L 38))) ∧
      (U 37 = 4 →
        P 37 = 14 ∧ U 38 = 4 ∧ T U L 38 = 9 ∧ R U L 38 = 9 ∧ Q U L 38 = 9 ∧
        carry U 38 = 0 ∧ carry (T U L) 38 = 1 ∧ carry (R U L) 38 = 1 ∧
        carry U (L - 39) = 1 ∧ carry (T U L) (L - 39) = 0 ∧
        carry (R U L) (L - 39) = 0 ∧ P 38 = 9 ∧ A 38 = 9 ∧ carry A 39 = 0 ∧
        carry A (V - 38) = 1 ∧ carry A (V - 39) = 1 ∧ carry P 39 = 1 ∧
        carry P (W - 38) = 0 ∧ carry P (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        U 39 = (P 39 + 1) % 10 + 9 ∧ 9 ≤ U 39))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      UpperFourNextRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40)) ∧
      (U 39 = 9 ∨ U 39 = 10 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 0 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      carry U 39 = 0 ∧ carry (T U L) 39 = 1 ∧ carry (R U L) 39 = 1 ∧
      (U 39 = 9 → A 39 = 9 ∧ P 39 = 9 ∧ carry A 40 = 0 ∧
        carry A (V - 40) = 1 ∧ carry P 40 = 1 ∧ carry P (W - 40) = 0) ∧
      (U 39 ≠ 9 → A 39 = U 39 ∧ P 39 + 10 = U 39 ∧
        Matched A V 39 (U 39 - 9) ∧ carry P 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
      (Q U L 39 = 9 → carry (Q U L) (L - 39) = 1 ∧
        nextColumns (Q U L) L 39 = 9 ∧
        (carry (nextColumns (Q U L) L) ((L + 1) - 40) = 1 →
          P196.Research.FutureNineFrame.Frame (Q U L) L 39))) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      U 39 ≠ 10 ∧ P 39 ≠ 0 ∧ Q U L 39 ≠ 10 ∧
      (U 39 = 9 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      UpperFourSevenRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      Q U L 39 ≠ 16 ∧
      (Q U L 39 = 9 ∨ Q U L 39 = 11 ∨ Q U L 39 = 14 ∨ Q U L 39 = 15) ∧
      UpperFourSixRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → Q U L 39 = 9 →
      carry (nextColumns (Q U L) L) ((L + 1) - 40) = 0 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 39 = 9 ∧
      carry (nextColumns (Q U L) L) 40 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 40 =
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 ∧
      (carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 0 →
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 40) = 1)) 
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      carry (nextColumns (Q U L) L) ((L + 1) - 38) = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 39) = 0 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 37 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 38 = 9 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 1 ∧
      (Q U L 39 = 9 →
        carry (nextColumns (Q U L) L) ((L + 1) - 40) = 0 ∧
        nextColumns (nextColumns (Q U L) L) (L + 1) 39 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 40 = 1))
  ) ∧ (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      42 ≤ V ∧ 44 ≤ L ∧ ¬ LowerMismatch A V 40 ∧
      (U 39 ≠ 9 →
        ∃ base, base ≤ 9 ∧ Matched A V 40 base ∧ P 40 = (U 39 - 9) + base) ∧
      (U 39 = 9 →
        (∃ base, 1 ≤ base ∧ base ≤ 9 ∧ Matched A V 40 base ∧ P 40 + 1 = base) ∨
        (UpperMismatch A V 40 ∧ P 40 = 9 ∧ carry A (V - 41) = 1)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ j + 1 < V ∧ 1 ≤ base ∧ base ≤ 9 ∧
        Matched A V j base ∧ P j + 1 = base ∧ U j = base + 9 ∧
        carry P (j + 1) = 0 ∧ FutureEntry (Q U L) L j ∧
        (∀ k, 39 ≤ k → k < j → UpperNineState A P U V W L k) ∧
        (UpperMismatch A V 40 → 40 < j))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ MatchedReturn A P U V L j base ∧
        (∀ k, 39 ≤ k → k < j → UpperNineState A P U V W L k) ∧
        (UpperMismatch A V 40 → 40 < j))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ MatchedReturn A P U V L j base ∧
        (∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
          Matched A V (j + 1) nextBase ∧ P (j + 1) = base + nextBase) ∧
        (∀ k, 39 ≤ k → k < j → UpperNineState A P U V W L k) ∧
        (UpperMismatch A V 40 → 40 < j)) := by
  have previous := P196.Research.NormalSixteenUpperNineMatchedReturn.same_u26_nine_one_nine_upper_matched_returns A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨previous,?_⟩
  intro q30 u31 q32 u33 q34 q35 u37 u39
  obtain ⟨j,base,after,returned,run,later⟩ := previous.2 q30 u31 q32 u33 q34 q35 u37 u39
  have next := same_matched_return_next_base_positive A P U V W L j base
    hP hU hT hR hWV hLW hGrowP hPU hcU hcT hcR returned
  exact ⟨j,base,after,returned,next,run,later⟩

#print axioms same_matched_return_next_base_positive
#print axioms same_upper_matched_arrival_has_positive_next
#print axioms same_u26_nine_one_nine_upper_matched_return_positive_next

end P196.Research.NormalSixteenMatchedReturnPositiveNext
