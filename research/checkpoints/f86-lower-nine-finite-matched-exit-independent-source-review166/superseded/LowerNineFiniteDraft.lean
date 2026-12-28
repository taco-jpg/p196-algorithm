import LowerNineReflectedZeroExclusion

namespace P196.Research.LowerNineFiniteMatchedExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.UpperTenLowerNineSuccessor
open P196.Research.LowerNineReflectedZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have index : N - 1 - i = N - (i + 1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have index : N - 1 - i = N - (i + 1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

theorem one_zero_head_forces_eight
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (room : 1 < L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (head : U 0 = 1) (next : U 1 = 0) : Q U L 0 = 8 := by
  have uBit := row_bit U L (L - 2) hU (Nat.sub_le _ _)
  have tBit := row_bit (T U L) L (L - 2) hT (Nat.sub_le _ _)
  have rBit := row_bit (R U L) L (L - 2) hR (Nat.sub_le _ _)
  have uHigh : carry U (L - 1) = 0 := by
    have e := row_high U L 1 hU room
    simp only [Nat.reduceAdd,next,Nat.zero_add] at e
    omega
  have uLow : carry U 1 = 0 := by
    change (U 0 + 0) / 10 = 0
    rw [head]
  have zeroU : carry U 0 = 0 := rfl
  have zeroT : carry (T U L) 0 = 0 := rfl
  have zeroR : carry (R U L) 0 = 0 := rfl
  have tHead : T U L 0 = 2 := by
    have e := row_ng U L 0 hU (by omega) hcU
    change T U L 0 = _ at e
    simpa only [Nat.zero_add,head,zeroU,uHigh,Nat.add_zero,Nat.reduceMod] using e
  have tNext : T U L 1 ≤ 1 := by
    have e := row_ng U L 1 hU room hcU
    change T U L 1 = _ at e
    have small : carry U (L - 2) < 10 := by omega
    simp only [Nat.reduceAdd,next,uLow,Nat.zero_add,Nat.reduceMod,
      Nat.mod_eq_of_lt small] at e
    omega
  have tHigh : carry (T U L) (L - 1) = 0 := by
    have e := row_high (T U L) L 1 hT room
    simp only [Nat.reduceAdd] at e
    omega
  have tLow : carry (T U L) 1 = 0 := by
    change (T U L 0 + 0) / 10 = 0
    rw [tHead]
  have rHead : R U L 0 = 4 := by
    have e := row_ng (T U L) L 0 hT (by omega) hcT
    change R U L 0 = _ at e
    simpa only [Nat.zero_add,tHead,zeroT,tHigh,Nat.add_zero,Nat.reduceMod] using e
  have rNext : R U L 1 ≤ 3 := by
    have e := row_ng (T U L) L 1 hT room hcT
    change R U L 1 = _ at e
    have small : T U L 1 < 10 := by omega
    have sumSmall : T U L 1 + carry (T U L) (L - 2) < 10 := by omega
    simp only [Nat.reduceAdd,tLow,Nat.add_zero,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt sumSmall] at e
    omega
  have rHigh : carry (R U L) (L - 1) = 0 := by
    have e := row_high (R U L) L 1 hR room
    simp only [Nat.reduceAdd] at e
    omega
  have e := row_ng (R U L) L 0 hR (by omega) hcR
  change Q U L 0 = _ at e
  simpa only [Nat.zero_add,rHead,zeroR,rHigh,Nat.add_zero,Nat.reduceMod] using e

theorem same_lower_nine_has_finite_matched_exit
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hHead : Q U L 0 ≠ 8)
    (hCurrent : P i = 9) (hLow : carry P (i + 1) = 0)
    (hLower : LowerMismatch A V i) :
    ∃ j base, i < j ∧ j + 1 < V ∧ base ≤ 8 ∧
      Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
      carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
      (∀ k, i ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
        carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
      (∀ k, i < k → k < j → U k = 9) := by
  have lowA1 : carry A 1 = 0 := by
    change (A 0 + 0) / 10 = 0
    rw [hA0]
  have outerA := next_column_overflow_outer A V hA.1 hGrowA
  rw [hAP 0 (by omega),lowA1,hA0] at outerA
  have pHead : P 0 = 10 := by omega
  have lowP1 : carry P 1 = 1 := by
    change (P 0 + 0) / 10 = 1
    rw [pHead]
  have outerP := next_column_overflow_outer P W hP.1 hGrowP
  rw [hPU 0 (by omega),lowP1,pHead] at outerP
  have uHead : U 0 = 1 := by omega
  have loop : ∀ n, ∀ k, V - k = n → k < V → P k = 9 →
      carry P (k + 1) = 0 → LowerMismatch A V k →
      ∃ j base, k < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ r, k ≤ r → r < j → LowerMismatch A V r ∧ P r = 9 ∧
          carry P (r + 1) = 0 ∧ carry P (W - r) = 1) ∧
        (∀ r, k < r → r < j → U r = 9) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k distance hk pNine lowZero lower
      have backOne := same_lower_nine_reflected_carry_one A P U V W L k
        hA hP hWV hLW hk hA0 hGrowA hGrowP hAP hPU pNine lowZero lower
      have next := same_lower_nine_low_zero_successor A P U V W L k
        hA hP hWV hLW hk hA0 hGrowA hGrowP hAP hPU pNine lowZero lower
      rcases next with terminal | matched | continuing
      · obtain ⟨atEnd,_pTen,uZero,_backOne,_lowOne⟩ := terminal
        have reflect := hU.2.2.2.1 (k + 1) (by omega)
        have index : L - 1 - (k + 1) = 1 := by omega
        rw [index,uZero] at reflect
        have firstZero : U 1 = 0 := reflect.symm
        exact False.elim (hHead (one_zero_head_forces_eight U L hU hT hR
          (by omega) hcU hcT hcR uHead firstZero))
      · obtain ⟨_room,base,bound,matchAt,pBase,uBase,backAt,lowAfter,inner,word⟩ := matched
        refine ⟨k + 1,base,by omega,by omega,bound,matchAt,pBase,uBase,backAt,
          by simpa only [Nat.add_assoc] using lowAfter,by omega,?_,?_⟩
        · intro r start finish
          have eq : r = k := by omega
          subst r
          exact ⟨lower,pNine,lowZero,backOne⟩
        · intro r start finish
          omega
      · obtain ⟨room,nextLower,nextNine,values,nextLow,_nextA⟩ := continuing
        have nextBack := same_lower_nine_reflected_carry_one A P U V W L (k+1)
          hA hP hWV hLW room hA0 hGrowA hGrowP hAP hPU nextNine
          (by simpa only [Nat.add_assoc] using nextLow) nextLower
        have uNine : U (k + 1) = 9 := by
          rcases values with ⟨uNine,_⟩ | ⟨_uEighteen,backZero⟩
          · exact uNine
          · omega
        have smaller : V - (k + 1) < n := by omega
        obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU⟩ :=
          ih (V - (k + 1)) smaller (k + 1) rfl room nextNine
            (by simpa only [Nat.add_assoc] using nextLow) nextLower
        refine ⟨j,base,by omega,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,?_,?_⟩
        · intro r start finish
          by_cases first : r = k
          · subst r
            exact ⟨lower,pNine,lowZero,backOne⟩
          · exact run r (by omega) finish
        · intro r start finish
          by_cases first : r = k + 1
          · simpa only [first] using uNine
          · exact runU r (by omega) finish
  exact loop (V-i) i rfl hi hCurrent hLow hLower

#print axioms one_zero_head_forces_eight
#print axioms same_lower_nine_has_finite_matched_exit
end P196.Research.LowerNineFiniteMatchedExit
