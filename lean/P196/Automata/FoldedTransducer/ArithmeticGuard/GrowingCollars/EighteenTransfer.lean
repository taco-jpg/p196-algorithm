import P196.Automata.FoldedTransducer.ArithmeticGuard.GrowingCollars.ThirdStep

/-!
Exact original cap transport through a literal block of eighteens.
This source retains the accepted all-k third edge and supplies an explicit
stock-consumption interface. It makes no cap-cycle or eventual-entry claim.
Source-only: no compiler or transducer execution has occurred.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarFamily
open P196.OriginalArithmeticGuard.GrowingCollarThirdStep
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def stockWord (left right : List Nat) (c : Option Nat) (n : Nat) : Word :=
  ⟨(left ++ List.replicate n 18) ++ right, c⟩

/-- The same physical carry interface for a flat or growing eighteen stock. -/
def stockState (overflow : Nat) : State :=
  ⟨overflow, 1, 1, if overflow = 0 then -1 else 9, true⟩

private theorem path_cons_eq {s t u : State} {q y : Nat}
    {xs ys : List Nat}
    (he : Transition s q t) (hy : emit s q t.high = y)
    (ht : PairPath t xs ys u) :
    PairPath s (q :: xs) (y :: ys) u := by
  rw [← hy]
  exact PairPath.cons he ht

private theorem path_append {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ {u : State} {zs ws : List Nat}, PairPath t zs ws u →
      PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction hp with
  | nil s =>
      intro u zs ws hq
      exact hq
  | cons he ht ih =>
      intro u zs ws hq
      exact PairPath.cons he (ih hq)

theorem stock_loop (b : Nat) :
    Transition (stockState b) 18 (stockState b) ∧
      emit (stockState b) 18 1 = 18 := by
  by_cases hb : b = 0
  · subst b
    decide
  · simp [Transition, stockState, nextState, emit, hb]

theorem stock_path (b n : Nat) :
    PairPath (stockState b) (List.replicate n 18)
      (List.replicate n 18) (stockState b) := by
  induction n with
  | zero => exact PairPath.nil _
  | succ n ih =>
      simpa only [List.replicate_succ] using
        path_cons_eq (stock_loop b).1 (stock_loop b).2 ih

/-- A literal stock transfer, including n=0. The consumed block d is part
of the actual incoming cap path; the residual n is unchanged at its same
carry interface. This can be composed only when the next cap path matches. -/
theorem stock_transfer (b d n : Nat) (hb : b ≤ 1)
    (left right left' right' : List Nat) (c : Option Nat) (t : State)
    (hp : PairPath (initial b) (left ++ List.replicate d 18)
      left' (stockState b))
    (hq : PairPath (stockState b) right right' t)
    (ht : Terminal t c) :
    Ready (stockWord left right c (d + n)) ∧
      stepWord (stockWord left right c (d + n)) =
        stockWord left' (right' ++ (terminalExtra t c).toList)
          (terminalCenter t c) n := by
  have hp' := path_append hp (path_append (stock_path b n) hq)
  have hs := pairPath_semantics b hb
    ((left ++ List.replicate d 18) ++ (List.replicate n 18 ++ right))
    (left' ++ (List.replicate n 18 ++ right')) t c hp' ht
  simpa only [stockWord, ← List.replicate_append_replicate, List.append_assoc] using hs

def fourthWord (a b n : Nat) : Word :=
  stockWord [4 * a - 17, 4 * a - 19] [4 * b - 17, 4 * b - 15] none n

private def flatHead : State := ⟨0, 0, 1, -1, true⟩
private def flatTail : State := ⟨0, 1, 0, -1, true⟩
private def flatEnd : State := ⟨0, 0, 0, -1, true⟩

private theorem fourth_head (a : Nat) (ha6 : 6 ≤ a) (ha8 : a ≤ 8) :
    Transition (initial 0) (2 * a - 9) flatHead ∧
      emit (initial 0) (2 * a - 9) 1 = 4 * a - 17 := by
  have hd0 : (2 * a - 9) / 10 = 0 := by omega
  have hd1 : (2 * a - 9 + 1) / 10 = 0 := by omega
  have hm0 : (2 * a - 9) % 10 = 2 * a - 9 := by omega
  have hm1 : (2 * a - 9 + 1) % 10 = 2 * a - 8 := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.le_refl 1, ?_, ?_⟩
    · intro _
      omega
    · simpa only [initial, flatHead] using hd1
    · simp [initial, flatHead, nextState, hd0]
  · change (2 * a - 9 + 0) % 10 + (2 * a - 9 + 1) % 10 =
      4 * a - 17
    omega

private theorem fourth_second (a : Nat) (ha6 : 6 ≤ a) (ha8 : a ≤ 8) :
    Transition flatHead (2 * a) (stockState 0) ∧
      emit flatHead (2 * a) 1 = 4 * a - 19 := by
  have hd0 : (2 * a) / 10 = 1 := by omega
  have hd1 : (2 * a + 1) / 10 = 1 := by omega
  have hm0 : (2 * a) % 10 = 2 * a - 10 := by omega
  have hm1 : (2 * a + 1) % 10 = 2 * a - 9 := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.le_refl 1, ?_, ?_⟩
    · simp [flatHead]
    · simpa only [flatHead, stockState] using hd1
    · simp [flatHead, stockState, nextState, hd0]
  · change (2 * a + 0) % 10 + (2 * a + 1) % 10 = 4 * a - 19
    omega

private theorem fourth_tail (b : Nat) (hb6 : 6 ≤ b) (hb8 : b ≤ 8) :
    PairPath (stockState 0) [2 * b + 1, 2 * b - 8]
      [4 * b - 17, 4 * b - 15] flatEnd := by
  have hd : (2 * b + 1) / 10 = 1 := by omega
  have hd' : (2 * b + 1 + 1) / 10 = 1 := by omega
  have hm : (2 * b + 1) % 10 = 2 * b - 9 := by omega
  have hm' : (2 * b + 1 + 1) % 10 = 2 * b - 8 := by omega
  have he : Transition (stockState 0) (2 * b + 1) flatTail := by
    refine ⟨by omega, ?_, Nat.zero_le 1, ?_, ?_⟩
    · simp [stockState]
    · simpa only [stockState, flatTail, Nat.add_zero] using hd
    · simp [stockState, flatTail, nextState, hd']
  have hy : emit (stockState 0) (2 * b + 1) 0 = 4 * b - 17 := by
    change (2 * b + 1 + 1) % 10 + (2 * b + 1 + 0) % 10 =
      4 * b - 17
    omega
  have hf0 : (2 * b - 8) / 10 = 0 := by omega
  have hf1 : (2 * b - 8 + 1) / 10 = 0 := by omega
  have hmf0 : (2 * b - 8) % 10 = 2 * b - 8 := by omega
  have hmf1 : (2 * b - 8 + 1) % 10 = 2 * b - 7 := by omega
  have hf : Transition flatTail (2 * b - 8) flatEnd := by
    refine ⟨by omega, ?_, Nat.zero_le 1, ?_, ?_⟩
    · simp [flatTail]
    · simpa only [flatTail, flatEnd, Nat.add_zero] using hf0
    · simp [flatTail, flatEnd, nextState, hf1]
  have hz : emit flatTail (2 * b - 8) 0 = 4 * b - 15 := by
    change (2 * b - 8 + 1) % 10 + (2 * b - 8 + 0) % 10 =
      4 * b - 15
    omega
  exact path_cons_eq he hy (path_cons_eq hf hz (PairPath.nil _))

/-- The proposed fourth image is the actual flat original step for every
stock n, including n=0. The cap relation a+b=14 is not needed for this edge. -/
theorem fourth_ready_step (a b n : Nat)
    (ha6 : 6 ≤ a) (ha8 : a ≤ 8) (hb6 : 6 ≤ b) (hb8 : b ≤ 8) :
    Ready (afterNearFullWord a b 5 n) ∧
      stepWord (afterNearFullWord a b 5 n) = fourthWord a b n := by
  have ea := fourth_head a ha6 ha8
  have es := fourth_second a ha6 ha8
  have hp : PairPath (initial 0) ([2 * a - 9, 2 * a] ++ List.replicate 0 18)
      [4 * a - 17, 4 * a - 19] (stockState 0) := by
    exact path_cons_eq ea.1 ea.2
      (path_cons_eq es.1 es.2 (PairPath.nil _))
  have hs := stock_transfer 0 0 n (by decide)
    [2 * a - 9, 2 * a] [2 * b + 1, 2 * b - 8]
    [4 * a - 17, 4 * a - 19] [4 * b - 17, 4 * b - 15]
    none flatEnd hp (fourth_tail b hb6 hb8)
    (by decide : Terminal flatEnd none)
  simpa [afterNearFullWord, lateCap, fourthWord, stockWord,
    terminalExtra, terminalCenter, flatEnd] using hs

theorem fourth_flat (a b n : Nat)
    (ha6 : 6 ≤ a) (ha8 : a ≤ 8) (hb6 : 6 ≤ b) (hb8 : b ≤ 8) :
    carry (columns (afterNearFullWord a b 5 n))
      (width (afterNearFullWord a b 5 n)) = 0 := by
  have hr := (fourth_ready_step a b n ha6 ha8 hb6 hb8).1
  have ha := ready_admissible hr
  have hpos := ha.1
  have he := column_equation (columns (afterNearFullWord a b 5 n))
    (width (afterNearFullWord a b 5 n) - 1)
  have hi : width (afterNearFullWord a b 5 n) - 1 + 1 =
      width (afterNearFullWord a b 5 n) := by omega
  rw [hi] at he
  have hb := carry_bounded (columns (afterNearFullWord a b 5 n))
    (width (afterNearFullWord a b 5 n)) ha.2.2.1
    (width (afterNearFullWord a b 5 n) - 1) (by omega)
  have hsym := ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero, afterNearFull_head] at hsym
  omega

/-- The fourth edge is attached to the exact same accepted third image. -/
theorem h5_fourth_step (a k : Nat) (ha6 : 6 ≤ a) (ha8 : a ≤ 8) :
    stepWord (stepWord (stepWord (stepWord (sourceWord a 5 k)))) =
      fourthWord a (14 - a) (2 * k) ∧
    carry (columns (afterNearFullWord a (14 - a) 5 (2 * k)))
      (width (afterNearFullWord a (14 - a) 5 (2 * k))) = 0 := by
  have hthird := upper_three_steps a 5 k (Or.inl rfl) (by omega) (by omega)
  have hb6 : 6 ≤ 14 - a := by omega
  have hb8 : 14 - a ≤ 8 := by omega
  have hb : 9 - a + 5 = 14 - a := by omega
  rw [hb] at hthird
  have hfourth := fourth_ready_step a (14 - a) (2 * k) ha6 ha8 hb6 hb8
  exact ⟨by rw [hthird.2.2.1, hfourth.2],
    fourth_flat a (14 - a) (2 * k) ha6 ha8 hb6 hb8⟩


private def growing (low high : Nat) (delay : Int) : State :=
  ⟨1, low, high, delay, true⟩

/-- One eighteen is consumed at the incoming a=6 cap. The remaining stock
is transported through the same flat carry interface. -/
theorem fifth_six_positive (n : Nat) :
    Ready (fourthWord 6 8 (n + 1)) ∧
      stepWord (fourthWord 6 8 (n + 1)) =
        stockWord [14, 11, 17] [12, 16] none n := by
  have hp : PairPath (initial 0) ([7, 5] ++ List.replicate 1 18)
      [14, 11, 17] (stockState 0) := by
    exact path_cons_eq (t := flatEnd) (by decide) (by decide)
      (path_cons_eq (t := flatHead) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 0) [15, 17] [12, 16] (stockState 0) := by
    exact path_cons_eq (t := stockState 0) (by decide) (by decide)
      (path_cons_eq (t := stockState 0) (by decide) (by decide)
        (PairPath.nil _))
  have hs := stock_transfer 0 1 n (by decide)
    [7, 5] [15, 17] [14, 11, 17] [12, 16] none (stockState 0)
    hp hq (by decide)
  have hn : 1 + n = n + 1 := by omega
  rw [hn] at hs
  simpa [fourthWord, stockWord, terminalExtra, terminalCenter, stockState] using hs

/-- The a=7 cap uses the growing carry interface and exposes the exact
new center eight. The one-eighteen decrement is literal. -/
theorem fifth_seven_positive (n : Nat) :
    Ready (fourthWord 7 7 (n + 1)) ∧
      stepWord (fourthWord 7 7 (n + 1)) =
        stockWord [2, 2, 9] [11, 6] (some 8) n := by
  have hp : PairPath (initial 1) ([11, 9] ++ List.replicate 1 18)
      [2, 2, 9] (stockState 1) := by
    exact path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 0) (by decide) (by decide)
        (path_cons_eq (t := stockState 1) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 1) [11, 13] [11, 6] (growing 1 1 4) := by
    exact path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 4) (by decide) (by decide)
        (PairPath.nil _))
  have hs := stock_transfer 1 1 n (by decide)
    [11, 9] [11, 13] [2, 2, 9] [11, 6] none (growing 1 1 4)
    hp hq (by decide)
  have hn : 1 + n = n + 1 := by omega
  rw [hn] at hs
  simpa [fourthWord, stockWord, terminalExtra, terminalCenter, growing] using hs

/-- The a=8 terminal cap requires its own last-eighteen edge. The two
exposed eighteens consume one net stock cell: n+2 becomes n+1. -/
theorem fifth_eight_positive (n : Nat) :
    Ready (fourthWord 8 6 (n + 2)) ∧
      stepWord (fourthWord 8 6 (n + 2)) =
        stockWord [6, 10, 13] [16, 16] (some 18) (n + 1) := by
  have hp : PairPath (initial 1) ([15, 13] ++ List.replicate 1 18)
      [6, 10, 13] (stockState 1) := by
    exact path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 4) (by decide) (by decide)
        (path_cons_eq (t := stockState 1) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 1) [18, 7, 9] [18, 16, 16]
      (growing 0 0 9) := by
    exact path_cons_eq (t := growing 1 0 8) (by decide) (by decide)
      (path_cons_eq (t := growing 0 0 7) (by decide) (by decide)
        (path_cons_eq (t := growing 0 0 9) (by decide) (by decide)
          (PairPath.nil _)))
  have hs := stock_transfer 1 1 n (by decide)
    [15, 13] [18, 7, 9] [6, 10, 13] [18, 16, 16]
    none (growing 0 0 9) hp hq (by decide)
  have hn : 1 + n = n + 1 := by omega
  rw [hn] at hs
  simpa [fourthWord, stockWord, terminalExtra, terminalCenter, growing,
    ← List.replicate_append_replicate, List.append_assoc] using hs

/-- Zero stock is retained as three literal boundary paths, not obtained
by subtracting one from a positive-stock formula. -/
theorem fifth_zero_stock :
    stepWord (fourthWord 6 8 0) = (⟨[14, 11, 11, 16], none⟩ : Word) ∧
    stepWord (fourthWord 7 7 0) = (⟨[2, 2, 2, 6], some 8⟩ : Word) ∧
    stepWord (fourthWord 8 6 0) = (⟨[6, 10, 11, 16], some 18⟩ : Word) := by
  have h6 : PairPath (initial 0) [7, 5, 15, 17] [14, 11, 11, 16]
      (stockState 0) := by
    exact path_cons_eq (t := flatEnd) (by decide) (by decide)
      (path_cons_eq (t := flatHead) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (path_cons_eq (t := stockState 0) (by decide) (by decide)
            (PairPath.nil _))))
  have h7 : PairPath (initial 1) [11, 9, 11, 13] [2, 2, 2, 6]
      (growing 1 1 4) := by
    exact path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 0) (by decide) (by decide)
        (path_cons_eq (t := growing 1 1 2) (by decide) (by decide)
          (path_cons_eq (t := growing 1 1 4) (by decide) (by decide)
            (PairPath.nil _))))
  have h8 : PairPath (initial 1) [15, 13, 7, 9] [6, 10, 11, 16]
      (growing 0 0 9) := by
    exact path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
      (path_cons_eq (t := growing 1 0 3) (by decide) (by decide)
        (path_cons_eq (t := growing 0 0 7) (by decide) (by decide)
          (path_cons_eq (t := growing 0 0 9) (by decide) (by decide)
            (PairPath.nil _))))
  have hs6 := (pairPath_semantics 0 (by decide) _ _ _ none h6 (by decide)).2
  have hs7 := (pairPath_semantics 1 (by decide) _ _ _ none h7 (by decide)).2
  have hs8 := (pairPath_semantics 1 (by decide) _ _ _ none h8 (by decide)).2
  exact ⟨by simpa [fourthWord, stockWord, terminalExtra, terminalCenter, stockState]
      using hs6,
    by simpa [fourthWord, stockWord, terminalExtra, terminalCenter, growing]
      using hs7,
    by simpa [fourthWord, stockWord, terminalExtra, terminalCenter, growing]
      using hs8⟩



/-- The SAME original a=6 history loses exactly one stock cell by its
fifth image when the original stock is positive. -/
theorem h5_fifth_six (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 6 5 (k + 1)))))) =
      stockWord [14, 11, 17] [12, 16] none (2 * k + 1) := by
  have h4 := (h5_fourth_step 6 (k + 1) (by decide) (by decide)).1
  have h5 := (fifth_six_positive (2 * k + 1)).2
  have hn : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h4, hn]
  exact h5

theorem h5_fifth_seven (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 7 5 (k + 1)))))) =
      stockWord [2, 2, 9] [11, 6] (some 8) (2 * k + 1) := by
  have h4 := (h5_fourth_step 7 (k + 1) (by decide) (by decide)).1
  have h5 := (fifth_seven_positive (2 * k + 1)).2
  have hn : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h4, hn]
  exact h5

theorem h5_fifth_eight (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 8 5 (k + 1)))))) =
      stockWord [6, 10, 13] [16, 16] (some 18) (2 * k + 1) := by
  have h4 := (h5_fourth_step 8 (k + 1) (by decide) (by decide)).1
  have h5 := (fifth_eight_positive (2 * k)).2
  have hn : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h4, hn]
  exact h5


#print axioms stock_loop
#print axioms stock_path
#print axioms stock_transfer
#print axioms fourth_ready_step
#print axioms fourth_flat
#print axioms h5_fourth_step
#print axioms fifth_six_positive
#print axioms fifth_seven_positive
#print axioms fifth_eight_positive
#print axioms fifth_zero_stock
#print axioms h5_fifth_six
#print axioms h5_fifth_seven
#print axioms h5_fifth_eight

end P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
