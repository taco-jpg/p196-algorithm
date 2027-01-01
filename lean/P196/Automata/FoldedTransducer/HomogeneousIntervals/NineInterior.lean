import P196.Automata.FoldedTransducer.HomogeneousIntervals.EighteenInterior

/-!
Exact stabilization and stock insertion for a literal nine in the unchanged
original folded transducer. No actual-orbit entry, recurrent template, or
accepted-language assertion is made. The output stock can be zero, nine,
or eighteen, according to the retained two carry bits.
-/
namespace P196.OriginalArithmeticGuard.OriginalNineInterior

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def nineState (overflow low high : Nat) : State :=
  ⟨overflow, low, high,
    if overflow = 0 then -1 else Int.ofNat (9 * (1 - high)), true⟩

def nineDigit (low high : Nat) : Nat :=
  9 * (1 - low) + 9 * (1 - high)

def blockWord (digit : Nat) (left right : List Nat)
    (c : Option Nat) (n : Nat) : Agent107.FoldedTransducer.Word :=
  ⟨(left ++ List.replicate n digit) ++ right, c⟩

theorem nine_edge_state {s t : State}
    (hs : s.low ≤ 1) (he : Transition s 9 t) :
    t = nineState s.overflow s.low s.high := by
  have ht := he.2.2.1
  have hc := he.2.2.2.1
  have hh : t.high = s.high := by omega
  have hh' : s.high ≤ 1 := by omega
  have hl : (9 + s.low) / 10 = s.low := by omega
  have hm : (9 + s.high) % 10 = 9 * (1 - s.high) := by omega
  calc
    t = nextState s 9 t.high := he.2.2.2.2
    _ = nineState s.overflow s.low s.high := by
      simp only [nextState, nineState, hh, hl, hm]

theorem nine_loop (b low high : Nat) (hl : low ≤ 1) (hh : high ≤ 1) :
    Transition (nineState b low high) 9 (nineState b low high) ∧
      emit (nineState b low high) 9 high = nineDigit low high := by
  have hdl : (9 + low) / 10 = low := by omega
  have hdh : (9 + high) / 10 = high := by omega
  have hml : (9 + low) % 10 = 9 * (1 - low) := by omega
  have hmh : (9 + high) % 10 = 9 * (1 - high) := by omega
  constructor
  · refine ⟨by decide, ?_, hh, ?_, ?_⟩
    · simp [nineState]
    · simpa only [nineState] using hdh
    · simp only [nextState, nineState, hdl, hmh]
  · by_cases hb : b = 0
    · subst b
      simp [nineState, emit, nineDigit, hml, hmh]
    · simp [nineState, emit, nineDigit, hb, hml]
      have hh01 : high = 0 ∨ high = 1 := by omega
      rcases hh01 with rfl | rfl <;> rfl

theorem nine_digit_cases (low high : Nat) (hl : low ≤ 1) (hh : high ≤ 1) :
    (low = 0 ∧ high = 0 ∧ nineDigit low high = 18) ∨
    (low ≠ high ∧ nineDigit low high = 9) ∨
    (low = 1 ∧ high = 1 ∧ nineDigit low high = 0) := by
  unfold nineDigit
  omega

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

theorem nine_path (b low high n : Nat) (hl : low ≤ 1) (hh : high ≤ 1) :
    PairPath (nineState b low high) (List.replicate n 9)
      (List.replicate n (nineDigit low high)) (nineState b low high) := by
  induction n with
  | zero => exact PairPath.nil _
  | succ n ih =>
      have h := PairPath.cons (nine_loop b low high hl hh).1 ih
      change PairPath (nineState b low high) (9 :: List.replicate n 9)
        (emit (nineState b low high) 9 high :: List.replicate n (nineDigit low high))
        (nineState b low high) at h
      rw [(nine_loop b low high hl hh).2] at h
      simpa only [List.replicate_succ] using h

theorem nine_transfer (b low high n : Nat)
    (hb : b ≤ 1) (hl : low ≤ 1) (hh : high ≤ 1)
    (left right left' right' : List Nat) (c : Option Nat) (t : State)
    (hp : PairPath (initial b) left left' (nineState b low high))
    (hq : PairPath (nineState b low high) right right' t)
    (ht : Terminal t c) :
    Ready (blockWord 9 left right c n) ∧
      stepWord (blockWord 9 left right c n) =
        blockWord (nineDigit low high) left'
          (right' ++ (terminalExtra t c).toList) (terminalCenter t c) n := by
  have hp' := path_append hp (path_append (nine_path b low high n hl hh) hq)
  have h := pairPath_semantics b hb
    (left ++ (List.replicate n 9 ++ right))
    (left' ++ (List.replicate n (nineDigit low high) ++ right')) t c hp' ht
  simpa only [blockWord, List.append_assoc] using h

theorem actual_nine_state (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i < L / 2) (hfirst : q i = 9) :
    actualState L q (i + 1) =
      nineState (carry q L) (actualState L q i).low (actualState L q i).high := by
  have hs : (actualState L q i).low ≤ 1 :=
    carry_bounded q L ha.2.2.1 i (by omega)
  have he := actual_transition L q ha i hi
  rw [hfirst] at he
  exact nine_edge_state hs he

theorem ready_nine_state (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (i : Nat) (hi : i < width w / 2) (hfirst : columns w i = 9) :
    actualState (width w) (columns w) (i + 1) =
      nineState (carry (columns w) (width w))
        (actualState (width w) (columns w) i).low
        (actualState (width w) (columns w) i).high :=
  actual_nine_state (width w) (columns w) (ready_admissible hr) i hi hfirst

/-- Insert any number of nines after the supplied actual nine. The output
stock retains both original carry bits; all actual caps and terminal data stay. -/
theorem actual_nine_insertion (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i < L / 2)
    (hfirst : q i = 9) (n : Nat) :
    Ready (blockWord 9 (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) ∧
    stepWord (blockWord 9 (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) =
      blockWord (nineDigit (actualState L q i).low (actualState L q i).high)
        (outputWindow L q 0 (i + 1))
        (outputWindow L q (i + 1) (L / 2 - (i + 1)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
        (terminalCenter (actualState L q (L / 2)) (inputCenter L q)) n := by
  have hb : carry q L ≤ 1 :=
    carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hl : (actualState L q i).low ≤ 1 :=
    carry_bounded q L ha.2.2.1 i (by omega)
  have he := actual_transition L q ha i hi
  rw [hfirst] at he
  have hh : (actualState L q i).high ≤ 1 := by
    have ht := he.2.2.1
    have hc := he.2.2.2.1
    omega
  have hstate := actual_nine_state L q ha i hi hfirst
  have hp : PairPath (initial (carry q L))
      (inputWindow q 0 (i + 1)) (outputWindow L q 0 (i + 1))
      (nineState (carry q L) (actualState L q i).low (actualState L q i).high) := by
    have h := PairPath.ofFn (i + 1) q (actualState L q)
      (fun j hj => actual_transition L q ha j (by omega))
    rw [actual_initial L q ha, hstate] at h
    simpa only [inputWindow, outputWindow, Nat.zero_add] using h
  have hq : PairPath
      (nineState (carry q L) (actualState L q i).low (actualState L q i).high)
      (inputWindow q (i + 1) (L / 2 - (i + 1)))
      (outputWindow L q (i + 1) (L / 2 - (i + 1)))
      (actualState L q (L / 2)) := by
    have h := PairPath.ofFn (L / 2 - (i + 1))
      (fun j => q (i + 1 + j)) (fun j => actualState L q (i + 1 + j))
      (fun j hj => actual_transition L q ha (i + 1 + j) (by omega))
    have hend : i + 1 + (L / 2 - (i + 1)) = L / 2 := by omega
    simp only [Nat.add_zero, hend, hstate] at h
    simpa only [inputWindow, outputWindow, Nat.add_assoc] using h
  exact nine_transfer (carry q L)
    (actualState L q i).low (actualState L q i).high n hb hl hh
    (inputWindow q 0 (i + 1))
    (inputWindow q (i + 1) (L / 2 - (i + 1)))
    (outputWindow L q 0 (i + 1))
    (outputWindow L q (i + 1) (L / 2 - (i + 1)))
    (inputCenter L q) (actualState L q (L / 2)) hp hq
    (actual_terminal L q ha)

#print axioms nine_edge_state
#print axioms nine_loop
#print axioms nine_digit_cases
#print axioms nine_path
#print axioms nine_transfer
#print axioms actual_nine_state
#print axioms ready_nine_state
#print axioms actual_nine_insertion

end P196.OriginalArithmeticGuard.OriginalNineInterior
