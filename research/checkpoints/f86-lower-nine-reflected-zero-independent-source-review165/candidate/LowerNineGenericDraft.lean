import UpperTenLowerNineSuccessor

namespace P196.Research.LowerNineReflectedZeroExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.UpperTenLowerNineSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem reflected_step (P : Nat → Nat) (W k : Nat)
    (hP : Admissible W P) (hk : k < W) :
    carry P (W - k) = (P k + carry P (W - (k + 1))) / 10 := by
  have index : W - 1 - k = W - (k + 1) := by omega
  simpa only [index] using (folded_carry_transition P W k hk hP.2.2.2.1).2

theorem same_lower_nine_reflected_carry_one
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hCurrent : P i = 9) (hLow : carry P (i + 1) = 0)
    (hLower : LowerMismatch A V i) :
    carry P (W - i) = 1 := by
  have impossible : ∀ n, ∀ k, V - k = n → k < V →
      P k = 9 → carry P (k + 1) = 0 → LowerMismatch A V k →
      carry P (W - k) = 0 → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k distance hk pNine lowZero lower backZero
      have high := reflected_step P W k hP (by omega)
      rw [backZero,pNine] at high
      have nextBackZero : carry P (W - (k + 1)) = 0 := by omega
      have next := same_lower_nine_low_zero_successor A P U V W L k
        hA hP hWV hLW hk hA0 hGrowA hGrowP hAP hPU pNine lowZero lower
      rcases next with terminal | matched | continuing
      · obtain ⟨_terminal,_pTen,_uZero,backOne,_lowOne⟩ := terminal
        omega
      · obtain ⟨_room,_base,_bound,_matched,_pBase,_uBase,backOne,_lowOne,_inner,_word⟩ := matched
        omega
      · obtain ⟨room,nextLower,nextNine,_values,nextLow,_nextA⟩ := continuing
        have smaller : V - (k + 1) < n := by omega
        exact ih (V - (k + 1)) smaller (k + 1) rfl room nextNine
          (by simpa only [Nat.add_assoc] using nextLow) nextLower nextBackZero
  have bit := carry_bounded P W hP.2.2.1 (W-i) (Nat.sub_le _ _)
  by_cases zero : carry P (W-i) = 0
  · exact False.elim (impossible (V-i) i rfl hi hCurrent hLow hLower zero)
  · omega

theorem same_lower_nine_next_eighteen_impossible
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hCurrent : P i = 9) (hLow : carry P (i + 1) = 0)
    (hLower : LowerMismatch A V i) : U (i + 1) ≠ 18 := by
  intro eighteen
  have next := same_lower_nine_low_zero_successor A P U V W L i
    hA hP hWV hLW hi hA0 hGrowA hGrowP hAP hPU hCurrent hLow hLower
  rcases next with terminal | matched | continuing
  · obtain ⟨_terminal,_pTen,uZero,_backOne,_lowOne⟩ := terminal
    omega
  · obtain ⟨_room,base,bound,_matched,_pBase,uBase,_backOne,_lowOne,_inner,_word⟩ := matched
    omega
  · obtain ⟨room,nextLower,nextNine,values,nextLow,_nextA⟩ := continuing
    have backOne := same_lower_nine_reflected_carry_one A P U V W L (i+1)
      hA hP hWV hLW room hA0 hGrowA hGrowP hAP hPU nextNine
      (by simpa only [Nat.add_assoc] using nextLow) nextLower
    rcases values with ⟨uNine,_back⟩ | ⟨_uEighteen,backZero⟩ <;> omega

#print axioms same_lower_nine_reflected_carry_one
#print axioms same_lower_nine_next_eighteen_impossible
end P196.Research.LowerNineReflectedZeroExclusion
