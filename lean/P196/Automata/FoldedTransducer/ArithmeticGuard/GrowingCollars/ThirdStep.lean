import P196.Automata.FoldedTransducer.ArithmeticGuard.GrowingCollars.TwoStep

/-!
The next exact original edge of the all-k growing-collar family.
This is an analytic path construction, not a forward search or an orbit
arrival assertion. Earlier source packets remain unchanged.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarThirdStep

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.CollaredNine
open P196.OriginalArithmeticGuard.GrowingCollarFamily
open P196.OriginalArithmeticGuard.GrowingCollarTwoStep
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def lateCap (b h : Nat) : Nat :=
  if h = 5 then 2 * b - 8 else if h = 7 then 2 * b else 2 * b - 5

def afterNearFullWord (a b h n : Nat) : Word :=
  ⟨([2 * a - 9, 2 * a] ++ List.replicate n 18) ++
    [2 * b + 1, lateCap b h], none⟩

private def centerCarry (h : Nat) : Nat := if h = 8 then 1 else 0

private def afterHead (a : Nat) : State :=
  ⟨1, 1, 1, Int.ofNat (2 * a - 9), true⟩

private def stock : State := ⟨1, 1, 1, 9, true⟩

private def centerState (b h : Nat) : State :=
  ⟨1, 1, centerCarry h, Int.ofNat (2 * b + centerCarry h - 9), true⟩

private theorem path_cons_eq {s t u : State} {q y : Nat}
    {xs ys : List Nat}
    (he : Transition s q t) (hy : emit s q t.high = y)
    (ht : PairPath t xs ys u) :
    PairPath s (q :: xs) (y :: ys) u := by
  rw [← hy]
  exact PairPath.cons he ht

private theorem head_edge (a : Nat) (ha5 : 5 ≤ a) (ha9 : a ≤ 9) :
    Transition (initial 1) (2 * a) (afterHead a) ∧
      emit (initial 1) (2 * a) 1 = 2 * a - 9 := by
  have hd0 : (2 * a) / 10 = 1 := by omega
  have hd1 : (2 * a + 1) / 10 = 1 := by omega
  have hm1 : (2 * a + 1) % 10 = 2 * a - 9 := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.le_refl 1, ?_, ?_⟩
    · intro _
      omega
    · simpa only [initial, afterHead] using hd1
    · simp [initial, afterHead, nextState, hd0, hm1]
  · change (2 * a) % 10 + 1 = 2 * a - 9
    omega

private theorem first_stock_edge (a : Nat) (ha5 : 5 ≤ a) :
    Transition (afterHead a) 18 stock ∧
      emit (afterHead a) 18 1 = 2 * a := by
  constructor
  · refine ⟨by decide, ?_, Nat.le_refl 1, ?_, ?_⟩
    · simp [afterHead]
    · change (18 + 1) / 10 = 1
      decide
    · simp [afterHead, stock, nextState]
  · change (18 + 1) % 10 + (2 * a - 9) = 2 * a
    omega

private theorem stock_edge :
    Transition stock 18 stock ∧ emit stock 18 1 = 18 := by
  decide

private theorem last_edge (b h : Nat) (hb5 : 5 ≤ b) (hb8 : b ≤ 8) :
    Transition stock (2 * b + 1) (centerState b h) ∧
      emit stock (2 * b + 1) (centerCarry h) = 2 * b + 1 := by
  have hg : centerCarry h ≤ 1 := by
    by_cases he : h = 8 <;> simp [centerCarry, he]
  have hd0 : (2 * b + 1 + 1) / 10 = 1 := by omega
  have hd1 : (2 * b + 1 + centerCarry h) / 10 = 1 := by omega
  have hm : (2 * b + 1 + centerCarry h) % 10 =
      2 * b + centerCarry h - 9 := by omega
  constructor
  · refine ⟨by omega, ?_, hg, ?_, ?_⟩
    · simp [stock]
    · simpa only [stock, centerState] using hd1
    · simp [stock, centerState, nextState, hd0, hm]
  · change (2 * b + 1 + 1) % 10 + 9 = 2 * b + 1
    omega

private theorem stock_tail (b h n : Nat) (hb5 : 5 ≤ b) (hb8 : b ≤ 8) :
    PairPath stock (List.replicate n 18 ++ [2 * b + 1])
      (List.replicate n 18 ++ [2 * b + 1]) (centerState b h) := by
  have eb := last_edge b h hb5 hb8
  induction n with
  | zero =>
      change PairPath stock [2 * b + 1] [2 * b + 1] (centerState b h)
      exact path_cons_eq eb.1 eb.2 (PairPath.nil _)
  | succ n ih =>
      simpa only [List.replicate_succ, List.cons_append] using
        (path_cons_eq stock_edge.1 stock_edge.2 ih)

/-- Exact next original image of the odd nearfull word, retaining its center. -/
theorem nearFull_ready_step (a b h n : Nat)
    (ha5 : 5 ≤ a) (ha9 : a ≤ 9) (hb5 : 5 ≤ b) (hb8 : b ≤ 8)
    (hh : h = 5 ∨ h = 7 ∨ h = 8) :
    Ready (nearFullWord a b h (n + 1)) ∧
      stepWord (nearFullWord a b h (n + 1)) =
        afterNearFullWord a b h n := by
  have ea := head_edge a ha5 ha9
  have e18 := first_stock_edge a ha5
  have hp := path_cons_eq ea.1 ea.2
    (path_cons_eq e18.1 e18.2 (stock_tail b h n hb5 hb8))
  have ht : Terminal (centerState b h) (some (2 * (2 * h - 10))) := by
    refine ⟨Or.inl rfl, by omega, by omega, ?_⟩
    change (2 * (2 * h - 10) + 1) / 10 = centerCarry h
    rcases hh with rfl | rfl | rfl <;> decide
  have hc :
      (2 * (2 * h - 10) + 1) % 10 +
        (2 * b + centerCarry h - 9) = lateCap b h := by
    rcases hh with rfl | rfl | rfl <;>
      simp [centerCarry, lateCap] <;> omega
  have hs := pairPath_semantics 1 (by decide)
    (2 * a :: 18 :: (List.replicate n 18 ++ [2 * b + 1]))
    ((2 * a - 9) :: 2 * a :: (List.replicate n 18 ++ [2 * b + 1]))
    (centerState b h) (some (2 * (2 * h - 10))) hp ht
  simpa [nearFullWord, afterNearFullWord, List.replicate_succ,
    terminalExtra, terminalCenter, centerState, hc, List.append_assoc] using hs

theorem afterNearFull_width (a b h n : Nat) :
    width (afterNearFullWord a b h n) = 2 * n + 8 := by
  simp only [width, fullCoefficients, afterNearFullWord, Option.toList_none,
    List.length_append, List.length_reverse, List.length_cons,
    List.length_nil, List.length_replicate]
  omega

theorem afterNearFull_head (a b h n : Nat) :
    columns (afterNearFullWord a b h n) 0 = 2 * a - 9 := by
  rfl

theorem afterNearFull_second (a b h n : Nat) :
    columns (afterNearFullWord a b h n) 1 = 2 * a := by
  rfl

/-- The third edge grows by the accepted original large-head theorem. -/
theorem nearFull_growth (a b h n : Nat)
    (ha5 : 5 ≤ a) (ha9 : a ≤ 9) (hb5 : 5 ≤ b) (hb8 : b ≤ 8)
    (hh : h = 5 ∨ h = 7 ∨ h = 8) :
    carry (columns (nearFullWord a b h (n + 1)))
      (width (nearFullWord a b h (n + 1))) = 1 := by
  have hr := (nearFull_ready_step a b h n ha5 ha9 hb5 hb8 hh).1
  apply OverflowNormalizationNine.outer_large_overflow _ _ (ready_admissible hr)
  change 10 ≤ 2 * a
  omega

/-- The exact next collar does not satisfy either original finite bad pattern. -/
theorem afterNearFull_not_bad (a b h n : Nat)
    (ha5 : 5 ≤ a) (ha9 : a ≤ 9) :
    ¬ FiniteBad (afterNearFullWord a b h n) := by
  have hi : 1 < width (afterNearFullWord a b h n) := by
    rw [afterNearFull_width]
    omega
  intro hb
  rcases hb with hlow | hmask
  · have hsecond : columns (afterNearFullWord a b h n) 1 ≤ 9 :=
      hlow ⟨1, hi⟩
    rw [afterNearFull_second] at hsecond
    omega
  · have hhead := hmask.1
    rw [afterNearFull_head] at hhead
    omega

/-- This even-center image is not a return to any odd collared-nine word. -/
theorem afterNearFull_ne_collar (a b h n a' b' c' n' : Nat) :
    afterNearFullWord a b h n ≠ collarWord a' b' c' n' := by
  intro he
  have hc := congrArg (fun w : Word => w.center) he
  change (none : Option Nat) = some c' at hc
  cases hc

/-- Its low head also prevents a literal return to the original growing
source family with positive cap a'. This is only an immediate non-return. -/
theorem afterNearFull_ne_source (a b h n a' h' k' : Nat)
    (ha9 : a ≤ 9) (ha' : 1 ≤ a') :
    afterNearFullWord a b h n ≠ sourceWord a' h' k' := by
  intro he
  have hc := congrArg (fun w : Word => columns w 0) he
  change columns (afterNearFullWord a b h n) 0 =
    columns (sourceWord a' h' k') 0 at hc
  rw [afterNearFull_head, source_head] at hc
  omega

/-- The SAME original all-k history has this exact third image. No arbitrary
DFA acceptance or eventual-escape assertion is added. -/
theorem upper_three_steps (a h k : Nat)
    (hh : h = 5 ∨ h = 7 ∨ h = 8)
    (ha : h + 1 ≤ a) (ha9 : a ≤ 9) :
    Ready (sourceWord a h k) ∧ G (sourceWord a h k) ∧
    stepWord (stepWord (stepWord (sourceWord a h k))) =
      afterNearFullWord a (9 - a + h) h (2 * k) ∧
    carry (columns (nearFullWord a (9 - a + h) h (2 * k + 1)))
      (width (nearFullWord a (9 - a + h) h (2 * k + 1))) = 1 ∧
    Ready (afterNearFullWord a (9 - a + h) h (2 * k)) ∧
    G (afterNearFullWord a (9 - a + h) h (2 * k)) ∧
    ¬ FiniteBad (afterNearFullWord a (9 - a + h) h (2 * k)) ∧
    width (afterNearFullWord a (9 - a + h) h (2 * k)) = 4 * k + 8 := by
  have ha0 : 1 ≤ a := by omega
  have ha5 : 5 ≤ a := by omega
  have hh0 : 5 ≤ h := by omega
  have hh9 : h ≤ 9 := by omega
  have hb5 : 5 ≤ 9 - a + h := by omega
  have hb8 : 9 - a + h ≤ 8 := by omega
  have hs := source_ready_step a h k ha0 ha9 hh9
  have hg0 := (upper_collar_realized a h k hh ha ha9).2.1
  have hc := collar_ready_step a (9 - a + h) h (2 * k + 1)
    ha0 ha9 hb8 hh0 hh9
  have hn := nearFull_ready_step a (9 - a + h) h (2 * k)
    ha5 ha9 hb5 hb8 hh
  have hg1 := G_stepWord _ hs.1 hg0
  rw [hs.2] at hg1
  have hg2 := G_stepWord _ hc.1 hg1
  rw [hc.2] at hg2
  have hg3 := G_stepWord _ hn.1 hg2
  rw [hn.2] at hg3
  have hr3 := ready_foldPrefix
    (NormalizationBridge.admissible_next
      (columns (nearFullWord a (9 - a + h) h (2 * k + 1)))
      (width (nearFullWord a (9 - a + h) h (2 * k + 1)))
      (ready_admissible hn.1))
  change Ready (stepWord (nearFullWord a (9 - a + h) h (2 * k + 1))) at hr3
  rw [hn.2] at hr3
  have hthree : stepWord (stepWord (stepWord (sourceWord a h k))) =
      afterNearFullWord a (9 - a + h) h (2 * k) := by
    rw [hs.2, hc.2, hn.2]
  have hw := afterNearFull_width a (9 - a + h) h (2 * k)
  exact ⟨hs.1, hg0, hthree,
    nearFull_growth a (9 - a + h) h (2 * k) ha5 ha9 hb5 hb8 hh,
    hr3, hg3, afterNearFull_not_bad a (9 - a + h) h (2 * k) ha5 ha9,
    by omega⟩

#print axioms nearFull_ready_step
#print axioms afterNearFull_width
#print axioms afterNearFull_head
#print axioms afterNearFull_second
#print axioms nearFull_growth
#print axioms afterNearFull_not_bad
#print axioms afterNearFull_ne_collar
#print axioms afterNearFull_ne_source
#print axioms upper_three_steps

end P196.OriginalArithmeticGuard.GrowingCollarThirdStep
