import P196.OriginalArithmeticGuard.EvenCollarFamily
import P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer

/-!
Exact original continuation of the two even head-one caps.
The source retains the same original words and physical final carries.
No orbit search, cofinal entry, cap cycle, or source execution is asserted.
-/
namespace P196.OriginalArithmeticGuard.EvenHeadOneContinuation

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.CollaredNine (collarWord)
open P196.OriginalArithmeticGuard.GrowingCollarTwoStep (nearFullWord collar_flat)
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
  (stockWord stockState stock_transfer)
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Positive-stock third image, indexed by its remaining eighteen stock. -/
def thirdWord (h n : Nat) : Word :=
  stockWord [5, 17] [4 * h - 13] (some (8 * h - 38)) n

def fourthWord (h n : Nat) : Word :=
  stockWord [11, 15] [8 * h - 44] (some (16 * h - 94)) n

/-- The fifth image has two fewer stock cells than the original even collar. -/
def exitWord (h n : Nat) : Word :=
  stockWord [2, 8, 15] (if h = 6 then [13, 6] else [12, 12]) none n

def zeroThirdWord (h : Nat) : Word :=
  ⟨[5, 4 * h - 14], some (8 * h - 38)⟩

def zeroFourthWord (h : Nat) : Word :=
  ⟨[11, 8 * h - 47], some (16 * h - 94)⟩

def zeroExitWord (h : Nat) : Word :=
  if h = 6 then ⟨[2, 3, 3], none⟩ else ⟨[2, 2, 9], none⟩

private def flat01 : State := ⟨0, 0, 1, -1, true⟩
private def flat10 : State := ⟨0, 1, 0, -1, true⟩
private def growing (low high : Nat) (delay : Int) : State :=
  ⟨1, low, high, delay, true⟩

private theorem path_cons_eq {s t u : State} {q y : Nat}
    {xs ys : List Nat}
    (he : Transition s q t) (hy : emit s q t.high = y)
    (ht : PairPath t xs ys u) :
    PairPath s (q :: xs) (y :: ys) u := by
  rw [← hy]
  exact PairPath.cons he ht

/-- One stock cell is consumed. This is an all-size literal original path. -/
theorem nearFull_positive_step (h n : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (nearFullWord 1 (h + 1) h (n + 1)) ∧
      stepWord (nearFullWord 1 (h + 1) h (n + 1)) = thirdWord h n := by
  have hp : PairPath (initial 0) ([2] ++ List.replicate 1 18)
      [5, 17] (stockState 0) := by
    exact path_cons_eq (t := flat01) (by decide) (by decide)
      (path_cons_eq (t := stockState 0) (by decide) (by decide)
        (PairPath.nil _))
  have hn : 1 + n = n + 1 := by omega
  rcases hh with rfl | rfl
  · have hq : PairPath (stockState 0) [15] [11] flat10 := by
      exact path_cons_eq (by decide) (by decide) (PairPath.nil _)
    have hs := stock_transfer 0 1 n (by decide)
      [2] [15] [5, 17] [11] (some 4) flat10 hp hq (by decide)
    rw [hn] at hs
    simpa [nearFullWord, thirdWord, stockWord, terminalExtra,
      terminalCenter, flat10] using hs
  · have hq : PairPath (stockState 0) [17] [15] flat10 := by
      exact path_cons_eq (by decide) (by decide) (PairPath.nil _)
    have hs := stock_transfer 0 1 n (by decide)
      [2] [17] [5, 17] [15] (some 8) flat10 hp hq (by decide)
    rw [hn] at hs
    simpa [nearFullWord, thirdWord, stockWord, terminalExtra,
      terminalCenter, flat10] using hs

/-- Empty stock uses its own two-edge path; no truncated subtraction is used. -/
theorem nearFull_zero_step (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (nearFullWord 1 (h + 1) h 0) ∧
      stepWord (nearFullWord 1 (h + 1) h 0) = zeroThirdWord h := by
  rcases hh with rfl | rfl
  · have hp : PairPath (initial 0) [2, 15] [5, 10] flat10 := by
      exact path_cons_eq (t := flat01) (by decide) (by decide)
        (path_cons_eq (t := flat10) (by decide) (by decide) (PairPath.nil _))
    have hs := pairPath_semantics 0 (by decide) _ _ _ (some 4) hp (by decide)
    simpa [nearFullWord, zeroThirdWord, terminalExtra, terminalCenter,
      flat10] using hs
  · have hp : PairPath (initial 0) [2, 17] [5, 14] flat10 := by
      exact path_cons_eq (t := flat01) (by decide) (by decide)
        (path_cons_eq (t := flat10) (by decide) (by decide) (PairPath.nil _))
    have hs := pairPath_semantics 0 (by decide) _ _ _ (some 8) hp (by decide)
    simpa [nearFullWord, zeroThirdWord, terminalExtra, terminalCenter,
      flat10] using hs

theorem nearFull_flat (h n : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (nearFullWord 1 (h + 1) h n))
      (width (nearFullWord 1 (h + 1) h n)) = 0 := by
  have hr : Ready (nearFullWord 1 (h + 1) h n) := by
    cases n with
    | zero => exact (nearFull_zero_step h hh).1
    | succ n => exact (nearFull_positive_step h n hh).1
  exact NormalizationBridge.outer_small_no_overflow _ _
    (ready_admissible hr) (by change 2 ≤ 8; decide)

/-- The fourth edge preserves every remaining stock cell, including zero. -/
theorem third_ready_step (h n : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (thirdWord h n) ∧ stepWord (thirdWord h n) = fourthWord h n := by
  have hp : PairPath (initial 0) ([5, 17] ++ List.replicate 0 18)
      [11, 15] (stockState 0) := by
    exact path_cons_eq (t := flat01) (by decide) (by decide)
      (path_cons_eq (t := stockState 0) (by decide) (by decide) (PairPath.nil _))
  rcases hh with rfl | rfl
  · have hq : PairPath (stockState 0) [11] [4] (stockState 0) := by
      exact path_cons_eq (by decide) (by decide) (PairPath.nil _)
    have hs := stock_transfer 0 0 n (by decide)
      [5, 17] [11] [11, 15] [4] (some 10) (stockState 0) hp hq (by decide)
    simpa [thirdWord, fourthWord, stockWord, terminalExtra,
      terminalCenter, stockState] using hs
  · have hq : PairPath (stockState 0) [15] [12] (stockState 0) := by
      exact path_cons_eq (by decide) (by decide) (PairPath.nil _)
    have hs := stock_transfer 0 0 n (by decide)
      [5, 17] [15] [11, 15] [12] (some 18) (stockState 0) hp hq (by decide)
    simpa [thirdWord, fourthWord, stockWord, terminalExtra,
      terminalCenter, stockState] using hs

theorem third_flat (h n : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (thirdWord h n)) (width (thirdWord h n)) = 0 := by
  exact NormalizationBridge.outer_small_no_overflow _ _
    (ready_admissible (third_ready_step h n hh).1)
    (by change 5 ≤ 8; decide)

theorem zero_third_step (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (zeroThirdWord h) ∧ stepWord (zeroThirdWord h) = zeroFourthWord h := by
  rcases hh with rfl | rfl
  · have hp : PairPath (initial 0) [5, 10] [11, 1] (stockState 0) := by
      exact path_cons_eq (t := flat01) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide) (PairPath.nil _))
    have hs := pairPath_semantics 0 (by decide) _ _ _ (some 10) hp (by decide)
    simpa [zeroThirdWord, zeroFourthWord, terminalExtra, terminalCenter,
      stockState] using hs
  · have hp : PairPath (initial 0) [5, 14] [11, 9] (stockState 0) := by
      exact path_cons_eq (t := flat01) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide) (PairPath.nil _))
    have hs := pairPath_semantics 0 (by decide) _ _ _ (some 18) hp (by decide)
    simpa [zeroThirdWord, zeroFourthWord, terminalExtra, terminalCenter,
      stockState] using hs


private theorem fourth_six_one_stock :
    Ready (fourthWord 6 1) ∧
      stepWord (fourthWord 6 1) = exitWord 6 0 := by
  have hp : PairPath (initial 1) [11, 15, 18, 4] [2, 8, 15, 13]
      (growing 0 0 4) := by
    exact path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
        (path_cons_eq (t := growing 1 0 8) (by decide) (by decide)
          (path_cons_eq (t := growing 0 0 4) (by decide) (by decide)
            (PairPath.nil _))))
  have hs := pairPath_semantics 1 (by decide) _ _ _ (some 2) hp (by decide)
  simpa [fourthWord, exitWord, stockWord, terminalExtra, terminalCenter,
    growing] using hs

private theorem fourth_six_two_plus (n : Nat) :
    Ready (fourthWord 6 (n + 2)) ∧
      stepWord (fourthWord 6 (n + 2)) = exitWord 6 (n + 1) := by
  have hp : PairPath (initial 1) ([11, 15] ++ List.replicate 1 18)
      [2, 8, 15] (stockState 1) := by
    exact path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
        (path_cons_eq (t := stockState 1) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 1) [18, 4] [18, 13] (growing 0 0 4) := by
    exact path_cons_eq (t := growing 1 0 8) (by decide) (by decide)
      (path_cons_eq (t := growing 0 0 4) (by decide) (by decide)
        (PairPath.nil _))
  have hs := stock_transfer 1 1 n (by decide)
    [11, 15] [18, 4] [2, 8, 15] [18, 13]
    (some 2) (growing 0 0 4) hp hq (by decide)
  have hn : 1 + n = n + 1 := by omega
  rw [hn] at hs
  simpa [fourthWord, exitWord, stockWord, terminalExtra, terminalCenter,
    growing, ← List.replicate_append_replicate, List.append_assoc] using hs

private theorem fourth_seven_positive (n : Nat) :
    Ready (fourthWord 7 (n + 1)) ∧
      stepWord (fourthWord 7 (n + 1)) = exitWord 7 n := by
  have hp : PairPath (initial 1) ([11, 15] ++ List.replicate 1 18)
      [2, 8, 15] (stockState 1) := by
    exact path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
        (path_cons_eq (t := stockState 1) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 1) [12] [12] (growing 1 1 3) := by
    exact path_cons_eq (by decide) (by decide) (PairPath.nil _)
  have hs := stock_transfer 1 1 n (by decide)
    [11, 15] [12] [2, 8, 15] [12] (some 18) (growing 1 1 3)
    hp hq (by decide)
  have hn : 1 + n = n + 1 := by omega
  rw [hn] at hs
  simpa [fourthWord, exitWord, stockWord, terminalExtra, terminalCenter,
    growing] using hs

/-- The growing fifth edge consumes precisely one more stock cell.
The one-cell input is included and is not inferred from a negative stock. -/
theorem fourth_positive_step (h n : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (fourthWord h (n + 1)) ∧
      stepWord (fourthWord h (n + 1)) = exitWord h n := by
  rcases hh with rfl | rfl
  · cases n with
    | zero => exact fourth_six_one_stock
    | succ n => simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
        fourth_six_two_plus n
  · exact fourth_seven_positive n

private theorem ready_next {w : Word} (hr : Ready w) : Ready (stepWord w) := by
  exact ready_foldPrefix
    (NormalizationBridge.admissible_next (columns w) (width w)
      (ready_admissible hr))

theorem fourth_growing (h n : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (fourthWord h n)) (width (fourthWord h n)) = 1 := by
  have hs := third_ready_step h n hh
  have hr := ready_next hs.1
  rw [hs.2] at hr
  exact OverflowNormalizationNine.outer_large_overflow _ _
    (ready_admissible hr) (by change 10 ≤ 11; decide)

/-- The original zero-stock history has a distinct fifth image. -/
theorem zero_fourth_step (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (zeroFourthWord h) ∧ stepWord (zeroFourthWord h) = zeroExitWord h := by
  rcases hh with rfl | rfl
  · have hp : PairPath (initial 1) [11, 1] [2, 3] (growing 0 0 1) := by
      exact path_cons_eq (t := growing 1 0 1) (by decide) (by decide)
        (path_cons_eq (t := growing 0 0 1) (by decide) (by decide)
          (PairPath.nil _))
    have hs := pairPath_semantics 1 (by decide) _ _ _ (some 2) hp (by decide)
    simpa [zeroFourthWord, zeroExitWord, terminalExtra, terminalCenter,
      growing] using hs
  · have hp : PairPath (initial 1) [11, 9] [2, 2] (growing 1 1 0) := by
      exact path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
        (path_cons_eq (t := growing 1 1 0) (by decide) (by decide)
          (PairPath.nil _))
    have hs := pairPath_semantics 1 (by decide) _ _ _ (some 18) hp (by decide)
    simpa [zeroFourthWord, zeroExitWord, terminalExtra, terminalCenter,
      growing] using hs

private theorem same_two_step_start (h k : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (EvenCollarFamily.sourceWord 1 h k) ∧
      G (EvenCollarFamily.sourceWord 1 h k) ∧
      carry (columns (EvenCollarFamily.sourceWord 1 h k))
        (width (EvenCollarFamily.sourceWord 1 h k)) = 1 ∧
      stepWord (stepWord (EvenCollarFamily.sourceWord 1 h k)) =
        nearFullWord 1 (h + 1) h (2 * k) ∧
      G (nearFullWord 1 (h + 1) h (2 * k)) := by
  have hc : OddNearFullAllParity.EvenGrowingCaps 1 (h + 1) (2 * h) := by
    rcases hh with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  have he := EvenCollarFamily.even_growing_caps_two_steps 1 (h + 1) (2 * h) k hc
  have hh2 : 2 * h / 2 = h := by omega
  dsimp only at he
  rw [hh2] at he
  rcases he with ⟨hr, hg, hlo, hhi, hfirst, hcr, hcg, hcf, hstep, htwo, hng, hw⟩
  exact ⟨hr, hg, hfirst, htwo, hng⟩

/-- The SAME original source reaches the literal exit cap after five steps.
The original even stock 2*(k+1) becomes exactly 2*k. -/
theorem even_head_one_fifth (h k : Nat) (hh : h = 6 ∨ h = 7) :
    stepWord (stepWord (stepWord (stepWord
      (stepWord (EvenCollarFamily.sourceWord 1 h (k + 1)))))) =
        exitWord h (2 * k) := by
  have hs := same_two_step_start h (k + 1) hh
  have h3 := nearFull_positive_step h (2 * k + 1) hh
  have h4 := third_ready_step h (2 * k + 1) hh
  have h5 := fourth_positive_step h (2 * k) hh
  have hn : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [hs.2.2.2.1, hn, h3.2, h4.2, h5.2]

/-- Every carry belongs to the same displayed intermediate word. -/
theorem even_head_one_carries (h k : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (EvenCollarFamily.sourceWord 1 h (k + 1)))
      (width (EvenCollarFamily.sourceWord 1 h (k + 1))) = 1 ∧
    carry (columns (collarWord 1 (h + 1) (2 * h) (2 * (k + 1))))
      (width (collarWord 1 (h + 1) (2 * h) (2 * (k + 1)))) = 0 ∧
    carry (columns (nearFullWord 1 (h + 1) h (2 * (k + 1))))
      (width (nearFullWord 1 (h + 1) h (2 * (k + 1)))) = 0 ∧
    carry (columns (thirdWord h (2 * k + 1)))
      (width (thirdWord h (2 * k + 1))) = 0 ∧
    carry (columns (fourthWord h (2 * k + 1)))
      (width (fourthWord h (2 * k + 1))) = 1 := by
  exact ⟨(same_two_step_start h (k + 1) hh).2.2.1,
    collar_flat 1 (h + 1) h (2 * (k + 1)) (by decide) (by decide)
      (by omega) (by omega) (by omega),
    nearFull_flat h (2 * (k + 1)) hh,
    third_flat h (2 * k + 1) hh,
    fourth_growing h (2 * k + 1) hh⟩

/-- The retained arithmetic guard follows along the actual displayed edges. -/
theorem exit_ready_guarded (h k : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (exitWord h (2 * k)) ∧ G (exitWord h (2 * k)) := by
  have hs := same_two_step_start h (k + 1) hh
  have h3 := nearFull_positive_step h (2 * k + 1) hh
  have h4 := third_ready_step h (2 * k + 1) hh
  have h5 := fourth_positive_step h (2 * k) hh
  have hn : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have hg2 := hs.2.2.2.2
  rw [hn] at hg2
  have hg3 := G_stepWord _ h3.1 hg2
  rw [h3.2] at hg3
  have hg4 := G_stepWord _ h4.1 hg3
  rw [h4.2] at hg4
  have hg5 := G_stepWord _ h5.1 hg4
  rw [h5.2] at hg5
  have hr5 := ready_next h5.1
  rw [h5.2] at hr5
  exact ⟨hr5, hg5⟩


theorem exit_width (h n : Nat) :
    width (exitWord h n) = 2 * n + 10 := by
  by_cases he : h = 6 <;>
    simp only [exitWord, stockWord, he, if_true, if_false, width,
      fullCoefficients, Option.toList_none, List.length_append,
      List.length_reverse, List.length_cons, List.length_nil,
      List.length_replicate] <;> omega

/-- Signed stock is exact, with no natural-subtraction convention. -/
theorem signed_stock_update (k : Nat) :
    (Int.ofNat (2 * k)) = (Int.ofNat (2 * (k + 1))) - 2 := by
  rw [Nat.mul_add, Nat.mul_one]
  change Int.ofNat (2 * k) = (Int.ofNat (2 * k) + 2) - 2
  exact (Int.add_sub_cancel (Int.ofNat (2 * k)) 2).symm

theorem zero_stock_fifth (h : Nat) (hh : h = 6 ∨ h = 7) :
    stepWord (stepWord (stepWord (stepWord
      (stepWord (EvenCollarFamily.sourceWord 1 h 0))))) = zeroExitWord h := by
  have hs := same_two_step_start h 0 hh
  have h3 := nearFull_zero_step h hh
  have h4 := zero_third_step h hh
  have h5 := zero_fourth_step h hh
  rw [hs.2.2.2.1, h3.2, h4.2, h5.2]

theorem zero_exit_bad (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (zeroExitWord h) ∧ FiniteBad (zeroExitWord h) := by
  rcases hh with rfl | rfl <;> decide


/-- Safe closed languages reject the exact zero-stock original sources.
This transports acceptance along the five proved edges, without a replay. -/
theorem zero_stock_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (h : Nat) (hh : h = 6 ∨ h = 7) :
    ¬ M.accepts (EvenCollarFamily.sourceWord 1 h 0) := by
  intro ha0
  have hr0 := (same_two_step_start h 0 hh).1
  have ha1 := ready_step_accepted M hc hr0 ha0
  have hr1 := ready_next hr0
  have ha2 := ready_step_accepted M hc hr1 ha1
  have hr2 := ready_next hr1
  have ha3 := ready_step_accepted M hc hr2 ha2
  have hr3 := ready_next hr2
  have ha4 := ready_step_accepted M hc hr3 ha3
  have hr4 := ready_next hr3
  have ha5 := ready_step_accepted M hc hr4 ha4
  rw [zero_stock_fifth h hh] at ha5
  exact ready_bad_rejected M hs (zero_exit_bad h hh).1
    (zero_exit_bad h hh).2 ha5

/-- Any accepted source in either of these exact even families has positive stock. -/
theorem positive_stock_of_accepted {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (h k : Nat) (hh : h = 6 ∨ h = 7)
    (ha : M.accepts (EvenCollarFamily.sourceWord 1 h k)) : 1 ≤ k := by
  cases k with
  | zero => exact False.elim (zero_stock_rejected M hc hs h hh ha)
  | succ k => omega

#print axioms nearFull_positive_step
#print axioms nearFull_zero_step
#print axioms nearFull_flat
#print axioms third_ready_step
#print axioms third_flat
#print axioms zero_third_step
#print axioms fourth_positive_step
#print axioms fourth_growing
#print axioms zero_fourth_step
#print axioms even_head_one_fifth
#print axioms even_head_one_carries
#print axioms exit_ready_guarded
#print axioms exit_width
#print axioms signed_stock_update
#print axioms zero_stock_fifth
#print axioms zero_exit_bad

#print axioms zero_stock_rejected
#print axioms positive_stock_of_accepted

end P196.OriginalArithmeticGuard.EvenHeadOneContinuation
