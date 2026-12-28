import NormalSixteenMatchedReturnPositiveNext

namespace P196.Research.NormalSixteenMatchedReturnHighBoundary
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

open P196.Research.NormalSixteenMatchedReturnPositiveNext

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




def HighMatchedBoundary (A P U : Nat → Nat) (V W L i base : Nat) : Prop :=
  base = 2 ∧ P i = 1 ∧ A i = 11 ∧ i + 2 < V ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧
  carry (R U L) (i + 1) = 0 ∧
  carry (Q U L) (i + 1) = 1 ∧
  carry (nextColumns (Q U L) L) (i + 1) = 0 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 1 ∧
  nextColumns (nextColumns (Q U L) L) (L + 1) i =
    2 * (Q U L i % 10) + 1 + carry (nextColumns (Q U L) L) ((L + 1) - (i + 1)) ∧
  nextColumns (Q U L) L (i + 1) =
    (Q U L (i + 1) + 1) % 10 + Q U L i % 10 + carry (Q U L) (L - (i + 1)) ∧
  P (i + 1) ≤ 9 ∧ carry P (i + 2) = 0 ∧
  ∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
    Matched A V (i + 1) nextBase ∧ P (i + 1) = 2 + nextBase ∧
    (Q U L i = 14 →
      nextBase ≤ 6 ∧ nextBase ≠ 2 ∧ U (i + 1) = nextBase + 3 ∧
      carry P (W - (i + 1)) = 0) ∧
    (Q U L i = 15 →
      (nextBase = 6 ∧ U (i + 1) = 9 ∧ P (i + 1) = 8 ∧ carry P (W - (i + 1)) = 0) ∨
      (nextBase = 7 ∧ U (i + 1) = 10 ∧ P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 0) ∨
      (nextBase = 7 ∧ U (i + 1) = 11 ∧ P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 1))

private theorem high_eleven_row (u t r q a b c : Nat)
    (rows : UpperFourSixRows u t r q a b c) (eleven : q = 11) :
    u = 11 ∧ t = 2 ∧ r = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases rows with h | h | h | h | h | h
  all_goals obtain ⟨hu,ht,hr,hq,ha,hb,hc⟩ := h
  all_goals omega

private theorem high_fourteen_row (u t r q a b c : Nat)
    (rows : UpperFourSixRows u t r q a b c) (fourteen : q = 14) :
    u = 11 ∧ t = 2 ∧ r = 6 ∧ a = 0 ∧ b = 1 ∧ c = 1 := by
  rcases rows with h | h | h | h | h | h
  all_goals obtain ⟨hu,ht,hr,hq,ha,hb,hc⟩ := h
  all_goals omega

private theorem high_fifteen_row (u t r q a b c : Nat)
    (rows : UpperFourSixRows u t r q a b c) (fifteen : q = 15) :
    u = 11 ∧ t = 3 ∧ r = 7 ∧ a = 1 ∧ b = 0 ∧ c = 0 := by
  rcases rows with h | h | h | h | h | h
  all_goals obtain ⟨hu,ht,hr,hq,ha,hb,hc⟩ := h
  all_goals omega

private theorem next_two_sum_bounds (p n : Nat)
    (positive : 1 ≤ n) (bounded : n ≤ 9) (value : p = 2 + n) :
    3 ≤ p ∧ p ≤ 11 := by
  omega

private theorem predecessor_one_next_scalar (p u b a : Nat)
    (low : 3 ≤ p) (high : p ≤ 11) (bb : b ≤ 1) (ab : a ≤ 1)
    (back : b = (p + a) / 10)
    (value : u = p % 10 + (1 + b) % 10) :
    2 ≤ u ∧
    ((3 ≤ p ∧ p ≤ 8 ∧ u = p + 1 ∧ b = 0) ∨
     (p = 9 ∧ u = 10 + b) ∨
     (p = 10 ∧ u = 2 ∧ b = 1) ∨
     (p = 11 ∧ u = 3 ∧ b = 1)) := by
  have oneMod : (1 + b) % 10 = 1 + b :=
    Nat.mod_eq_of_lt (by omega)
  rw [oneMod] at value
  by_cases small : p < 10
  · rw [Nat.mod_eq_of_lt small] at value
    by_cases edge : p = 9
    · omega
    · have backZero : b = 0 := by omega
      omega
  · have residue : p % 10 = p - 10 := by omega
    rw [residue] at value
    have backOne : b = 1 := by omega
    omega

private theorem trailing_zero_small_t (t r b c : Nat)
    (th : 0 = (t + b) / 10) (rh : 0 = (r + c) / 10)
    (rv : r = t % 10 + (t + b) % 10) : t ≤ 4 := by
  have tSmall : t < 10 := by omega
  have sumSmall : t + b < 10 := by omega
  rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt sumSmall] at rv
  omega

private theorem eleven_next_scalar (u t r a b c : Nat)
    (uh : 0 = (u + a) / 10)
    (th : 0 = (t + b) / 10) (rh : 0 = (r + c) / 10)
    (tv : t = (u + 1) % 10 + (u + a) % 10)
    (rv : r = t % 10 + (t + b) % 10) : u ≤ 1 := by
  have tBound := trailing_zero_small_t t r b c th rh rv
  have sumSmall : u + a < 10 := by omega
  rw [Nat.mod_eq_of_lt sumSmall] at tv
  by_cases nine : u = 9
  · have zero : a = 0 := by omega
    rw [nine,zero] at tv
    simp only [Nat.reduceAdd,Nat.reduceMod] at tv
    omega
  · have nextSmall : u + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt nextSmall] at tv
    omega

private theorem fourteen_next_scalar (u t r a b c : Nat)
    (ab : a ≤ 1) (bb : b ≤ 1) (cb : c ≤ 1)
    (uh : 0 = (u + a) / 10)
    (th : 1 = (t + b) / 10) (rh : 1 = (r + c) / 10)
    (tv : t = (u + 1) % 10 + (u + a) % 10)
    (rv : r = t % 10 + (t + b) % 10) :
    4 ≤ u ∧ u ≤ 9 ∧ u ≠ 5 := by
  have uBound : u ≤ 9 := by omega
  have lower : 4 ≤ u := by
    by_cases small : u ≤ 3
    · have m1 : (u + 1) % 10 = u + 1 := Nat.mod_eq_of_lt (by omega)
      have m2 : (u + a) % 10 = u + a := Nat.mod_eq_of_lt (by omega)
      rw [m1,m2] at tv
      omega
    · omega
  refine ⟨lower,uBound,?_⟩
  intro five
  have aCases : a = 0 ∨ a = 1 := by omega
  have bCases : b = 0 ∨ b = 1 := by omega
  rw [five] at tv
  rcases aCases with rfl | rfl <;> rcases bCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at tv
  all_goals rw [tv] at rv
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at rv
  all_goals omega

private theorem fifteen_next_scalar (u t r a b c : Nat)
    (ub : u ≤ 18) (ab : a ≤ 1)
    (uh : 1 = (u + a) / 10)
    (th : 0 = (t + b) / 10) (rh : 0 = (r + c) / 10)
    (tv : t = (u + 1) % 10 + (u + a) % 10)
    (rv : r = t % 10 + (t + b) % 10) :
    u = 9 ∨ u = 10 ∨ u = 11 := by
  have tBound := trailing_zero_small_t t r b c th rh rv
  have lower : 9 ≤ u := by omega
  by_cases nine : u = 9
  · exact Or.inl nine
  · have uLower : 10 ≤ u := by omega
    have m1 : (u + 1) % 10 = u + 1 - 10 := by omega
    have m2 : (u + a) % 10 = u + a - 10 := by omega
    rw [m1,m2] at tv
    omega

private theorem high_digit_mod (q b : Nat)
    (high : q = 11 ∨ q = 14 ∨ q = 15) (bit : b ≤ 1) :
    (q + b) % 10 = q % 10 + b := by
  have bc : b = 0 ∨ b = 1 := by omega
  rcases high with rfl | rfl | rfl <;> rcases bc with rfl | rfl <;> decide

private theorem next_triple_equations
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (room : i + 1 < L)
    (ul : carry U (i + 1) = 1) (tl : carry (T U L) (i + 1) = 0)
    (a b c : Nat)
    (uh : carry U (L - (i + 1)) = a)
    (th : carry (T U L) (L - (i + 1)) = b)
    (rh : carry (R U L) (L - (i + 1)) = c) :
    a = (U (i + 1) + carry U (L - (i + 2))) / 10 ∧
    b = (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 ∧
    c = (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 ∧
    T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 ∧
    R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
  have uHigh := row_high U L (i + 1) hU room
  have tHigh := row_high (T U L) L (i + 1) hT room
  have rHigh := row_high (R U L) L (i + 1) hR room
  simp only [Nat.add_assoc,Nat.reduceAdd,uh] at uHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,th] at tHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,rh] at rHigh
  have tValue := row_ng U L (i + 1) hU room hcU
  have rValue := row_ng (T U L) L (i + 1) hT room hcT
  change T U L (i + 1) = _ at tValue
  change R U L (i + 1) = _ at rValue
  simp only [Nat.add_assoc,Nat.reduceAdd,ul] at tValue
  simp only [Nat.add_assoc,Nat.reduceAdd,tl,Nat.add_zero] at rValue
  exact ⟨uHigh,tHigh,rHigh,tValue,rValue⟩

theorem same_matched_return_excludes_eleven
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (returned : MatchedReturn A P U V L i base) :
    Q U L i ≠ 11 := by
  intro qEleven
  obtain ⟨nextBase,positive,bounded,_nextMatch,nextP⟩ :=
    same_matched_return_next_base_positive A P U V W L i base
      hP hU hT hR hWV hLW hGrowP hPU hcU hcT hcR returned
  obtain ⟨_matched,_bases,pBase,uExit,_aCurrent,_aLow,_aBack,pLow,
    ul,tl,_rl,_uh,_th,_rh,rows,_nonNine,_future,room,_next,_futureNext⟩ := returned
  obtain ⟨u11,t2,_r5,uh0,th0,rh0⟩ := high_eleven_row _ _ _ _ _ _ _ rows qEleven
  have baseTwo : base = 2 :=
    Nat.add_right_cancel (show base + 9 = 2 + 9 from uExit.symm.trans u11)
  have pOne : P i = 1 :=
    Nat.add_right_cancel (show P i + 1 = 1 + 1 from pBase.trans baseTwo)
  have pBounds := next_two_sum_bounds (P (i + 1)) nextBase positive bounded
    (by simpa only [baseTwo] using nextP)
  have ulNext : carry U (i + 1) = 1 := by
    simpa only [u11,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have tlNext : carry (T U L) (i + 1) = 0 := by
    simpa only [t2,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low (T U L) i
  obtain ⟨uHigh,tHigh,rHigh,tValue,rValue⟩ :=
    next_triple_equations U L i hU hT hR hcU hcT (by omega)
      ulNext tlNext 0 0 0 uh0 th0 rh0
  have small := eleven_next_scalar _ _ _ _ _ _ uHigh tHigh rHigh tValue rValue
  have pBackBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pAfterBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pHigh := row_high P W (i + 1) hP (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at pHigh
  have emission := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),pOne,pLow] at emission
  simp only [Nat.add_zero] at emission
  have large := (predecessor_one_next_scalar _ _ _ _ pBounds.1 pBounds.2
    pBackBit pAfterBit pHigh emission).1
  omega

theorem future_entry_high_carry_transition
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (room : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (entry : FutureEntry q L i) (high : q i = 11 ∨ q i = 14 ∨ q i = 15) :
    carry q (i + 1) = 1 ∧ carry (nextColumns q L) (i + 1) = 0 ∧
    nextColumns (nextColumns q L) (L + 1) i =
      2 * (q i % 10) + 1 + carry (nextColumns q L) ((L + 1) - (i + 1)) ∧
    (q i = 11 → carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 0) ∧
    ((q i = 14 ∨ q i = 15) →
      carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 1) ∧
    nextColumns q L (i + 1) =
      (q (i + 1) + 1) % 10 + q i % 10 + carry q (L - (i + 1)) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry q i = 0 ∧ carry q (L - i) = 1 ∧ B i = q i % 10 ∧
    carry B i = 1 ∧ carry C i = 1 ∧ carry B ((L + 1) - i) = 0 ∧
    (q i = 9 ∨ q i = 10 ∨ q i = 11 ∨ q i = 14 ∨ q i = 15 ∨ q i = 16) at entry
  obtain ⟨ql,_qh,bi,bl,cl,_bh,_values⟩ := entry
  have qlNext : carry q (i + 1) = 1 := by
    have equation := row_low q i
    rcases high with eleven | fourteen | fifteen
    · simpa only [eleven,ql,Nat.reduceAdd,Nat.reduceDiv] using equation
    · simpa only [fourteen,ql,Nat.reduceAdd,Nat.reduceDiv] using equation
    · simpa only [fifteen,ql,Nat.reduceAdd,Nat.reduceDiv] using equation
  have blNext : carry B (i + 1) = 0 := by
    have equation := row_low B i
    rcases high with eleven | fourteen | fifteen
    · simpa only [bi,eleven,bl,Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using equation
    · simpa only [bi,fourteen,bl,Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using equation
    · simpa only [bi,fifteen,bl,Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using equation
  have bit := row_bit B (L + 1) ((L + 1) - (i + 1)) hB (Nat.sub_le _ _)
  have digit : q i % 10 ≤ 5 := by
    rcases high with eleven | fourteen | fifteen
    · simpa only [eleven,Nat.reduceMod] using (by decide : (1 : Nat) ≤ 5)
    · simpa only [fourteen,Nat.reduceMod] using (by decide : (4 : Nat) ≤ 5)
    · simpa only [fifteen,Nat.reduceMod] using (by decide : (5 : Nat) ≤ 5)
  have cValue : C i = 2 * (q i % 10) + 1 + carry B ((L + 1) - (i + 1)) := by
    have equation := row_ng B (L + 1) i hB (by omega) hB0
    change C i = _ at equation
    rw [bi,bl] at equation
    have first : q i % 10 + 1 < 10 := by omega
    have second : q i % 10 + carry B ((L + 1) - (i + 1)) < 10 := by omega
    rw [Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt second] at equation
    omega
  have cLow := row_low C i
  rw [cValue,cl] at cLow
  have cZero : q i = 11 → carry C (i + 1) = 0 := by
    intro eleven
    simp only [eleven,Nat.reduceMod] at cLow
    omega
  have cOne : (q i = 14 ∨ q i = 15) → carry C (i + 1) = 1 := by
    intro highTwo
    rcases highTwo with fourteen | fifteen
    · simp only [fourteen,Nat.reduceMod] at cLow
      omega
    · simp only [fifteen,Nat.reduceMod] at cLow
      omega
  have bNext := row_grow q L i hq room hg
  have qBit := row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _)
  rw [qlNext,high_digit_mod _ _ high qBit] at bNext
  change B (i + 1) = _ at bNext
  refine ⟨qlNext,blNext,cValue,cZero,cOne,?_⟩
  simpa only [Nat.add_assoc] using bNext

theorem same_matched_return_high_boundary
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (returned : MatchedReturn A P U V L i base) :
    Q U L i ≠ 11 ∧
    ((Q U L i = 14 ∨ Q U L i = 15) → HighMatchedBoundary A P U V W L i base) := by
  have noEleven := same_matched_return_excludes_eleven A P U V W L i base
    hP hU hT hR hWV hLW hGrowP hPU hcU hcT hcR returned
  refine ⟨noEleven,?_⟩
  intro high
  obtain ⟨nextBase,positive,bounded,nextMatch,nextP⟩ :=
    same_matched_return_next_base_positive A P U V W L i base
      hP hU hT hR hWV hLW hGrowP hPU hcU hcT hcR returned
  obtain ⟨_matched,_bases,pBase,uExit,aCurrent,_aLow,_aBack,pLow,
    ul,tl,rl,_uh,_th,_rh,rows,_nonNine,entry,room,_next,_futureNext⟩ := returned
  have rowBounds : U i = 11 ∧ T U L i ≤ 3 ∧ R U L i ≤ 7 := by
    rcases high with fourteen | fifteen
    · obtain ⟨u11,t2,r6,_a,_b,_c⟩ := high_fourteen_row _ _ _ _ _ _ _ rows fourteen
      exact ⟨u11,by omega,by omega⟩
    · obtain ⟨u11,t3,r7,_a,_b,_c⟩ := high_fifteen_row _ _ _ _ _ _ _ rows fifteen
      exact ⟨u11,by omega,by omega⟩
  have baseTwo : base = 2 :=
    Nat.add_right_cancel (show base + 9 = 2 + 9 from uExit.symm.trans rowBounds.1)
  have pOne : P i = 1 :=
    Nat.add_right_cancel (show P i + 1 = 1 + 1 from pBase.trans baseTwo)
  have nextValue : P (i + 1) = 2 + nextBase := by
    simpa only [baseTwo] using nextP
  have pBounds := next_two_sum_bounds (P (i + 1)) nextBase positive bounded nextValue
  have ulNext : carry U (i + 1) = 1 := by
    simpa only [rowBounds.1,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have tlNext : carry (T U L) (i + 1) = 0 := by
    have equation := row_low (T U L) i
    rw [tl] at equation
    exact equation.trans (Nat.div_eq_of_lt (by omega))
  have rlNext : carry (R U L) (i + 1) = 0 := by
    have equation := row_low (R U L) i
    rw [rl] at equation
    exact equation.trans (Nat.div_eq_of_lt (by omega))
  have pBackBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pAfterBit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pHigh := row_high P W (i + 1) hP (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at pHigh
  have emission := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),pOne,pLow] at emission
  simp only [Nat.add_zero] at emission
  have pPorts := (predecessor_one_next_scalar _ _ _ _ pBounds.1 pBounds.2
    pBackBit pAfterBit pHigh emission).2
  have ue := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have te := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have re := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  have fourteenth : Q U L i = 14 →
      nextBase ≤ 6 ∧ nextBase ≠ 2 ∧ U (i + 1) = nextBase + 3 ∧
      carry P (W - (i + 1)) = 0 := by
    intro fourteen
    obtain ⟨_u11,_t2,_r6,uh0,th1,rh1⟩ := high_fourteen_row _ _ _ _ _ _ _ rows fourteen
    obtain ⟨uHigh,tHigh,rHigh,tValue,rValue⟩ :=
      next_triple_equations U L i hU hT hR hcU hcT (by omega)
        ulNext tlNext 0 1 1 uh0 th1 rh1
    have uSupport := fourteen_next_scalar _ _ _ _ _ _ ue te re uHigh tHigh rHigh tValue rValue
    rcases pPorts with normal | nine | ten | eleven
    · obtain ⟨_lower,_upper,value,backZero⟩ := normal
      exact ⟨by omega,by omega,by omega,backZero⟩
    · omega
    · omega
    · omega
  have fifteenth : Q U L i = 15 →
      (nextBase = 6 ∧ U (i + 1) = 9 ∧ P (i + 1) = 8 ∧ carry P (W - (i + 1)) = 0) ∨
      (nextBase = 7 ∧ U (i + 1) = 10 ∧ P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 0) ∨
      (nextBase = 7 ∧ U (i + 1) = 11 ∧ P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 1) := by
    intro fifteen
    obtain ⟨_u11,_t3,_r7,uh1,th0,rh0⟩ := high_fifteen_row _ _ _ _ _ _ _ rows fifteen
    obtain ⟨uHigh,tHigh,rHigh,tValue,rValue⟩ :=
      next_triple_equations U L i hU hT hR hcU hcT (by omega)
        ulNext tlNext 1 0 0 uh1 th0 rh0
    have uBound := hU.2.2.1 (i + 1) (by omega)
    have uSupport := fifteen_next_scalar _ _ _ _ _ _ uBound ue uHigh tHigh rHigh tValue rValue
    rcases pPorts with normal | nine | ten | eleven
    · obtain ⟨_lower,_upper,value,backZero⟩ := normal
      exact Or.inl ⟨by omega,by omega,by omega,backZero⟩
    · obtain ⟨pNine,value⟩ := nine
      have bitCases : carry P (W - (i + 1)) = 0 ∨ carry P (W - (i + 1)) = 1 := by omega
      rcases bitCases with backZero | backOne
      · exact Or.inr (Or.inl ⟨by omega,by omega,pNine,backZero⟩)
      · exact Or.inr (Or.inr ⟨by omega,by omega,pNine,backOne⟩)
    · omega
    · omega
  have pSmall : P (i + 1) ≤ 9 := by
    rcases high with fourteen | fifteen
    · have nBound := (fourteenth fourteen).1
      omega
    · rcases fifteenth fifteen with first | second | third
      · omega
      · omega
      · omega
  have lowAfter : carry P (i + 2) = 0 := by
    have equation := row_low P (i + 1)
    simp only [Nat.add_assoc,Nat.reduceAdd,pLow,Nat.add_zero] at equation
    exact equation.trans (Nat.div_eq_of_lt (by omega))
  obtain ⟨qLow,bLow,cValue,_cZero,cOne,bValue⟩ :=
    future_entry_high_carry_transition (Q U L) L i hQ hB (by omega)
      hcQ hcB entry (Or.inr high)
  exact ⟨baseTwo,pOne,aCurrent.trans rowBounds.1,room,ulNext,tlNext,rlNext,
    qLow,bLow,cOne high,cValue,bValue,pSmall,lowAfter,
    nextBase,positive,bounded,nextMatch,nextValue,fourteenth,fifteenth⟩

theorem same_u26_nine_one_nine_upper_matched_high_boundary
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((    (((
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
        (UpperMismatch A V 40 → 40 < j))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →
      ∃ j base, 39 < j ∧ MatchedReturn A P U V L j base ∧
        (∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧
          Matched A V (j + 1) nextBase ∧ P (j + 1) = base + nextBase) ∧
        Q U L j ≠ 11 ∧
        ((Q U L j = 14 ∨ Q U L j = 15) → HighMatchedBoundary A P U V W L j base) ∧
        (∀ k, 39 ≤ k → k < j → UpperNineState A P U V W L k) ∧
        (UpperMismatch A V 40 → 40 < j)) := by
  have previous := P196.Research.NormalSixteenMatchedReturnPositiveNext.same_u26_nine_one_nine_upper_matched_return_positive_next A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨previous,?_⟩
  intro q30 u31 q32 u33 q34 q35 u37 u39
  obtain ⟨j,base,after,returned,next,run,later⟩ := previous.2 q30 u31 q32 u33 q34 q35 u37 u39
  have boundary := same_matched_return_high_boundary A P U V W L j base
    hP hU hT hR hQ hB hWV hLW hGrowP hPU hcU hcT hcR hcQ hcB returned
  exact ⟨j,base,after,returned,next,boundary.1,boundary.2,run,later⟩

#print axioms same_matched_return_excludes_eleven
#print axioms future_entry_high_carry_transition
#print axioms same_matched_return_high_boundary
#print axioms same_u26_nine_one_nine_upper_matched_high_boundary

end P196.Research.NormalSixteenMatchedReturnHighBoundary
