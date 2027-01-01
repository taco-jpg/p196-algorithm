import P196.Automata.FoldedTransducer.ArithmeticGuard.GrowingCollars.EighteenTransfer

/-!
A forced interior state of the unchanged original folded transducer.
The low-carry premise is explicit for arbitrary edges and follows from the
accepted carry bound on actual admissible rows. The insertion theorem reuses
the accepted stock transfer and retains the actual prefix, suffix and terminal.
This source makes no recurrent-inventory or eventual-entry assertion.
-/
namespace P196.OriginalArithmeticGuard.OriginalEighteenInterior

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem two_eighteen_state {s t u : State}
    (hs : s.low ≤ 1)
    (hfirst : Transition s 18 t) (hsecond : Transition t 18 u) :
    t = stockState s.overflow := by
  have hh : t.high = 1 := by
    have hu := hsecond.2.2.1
    have he := hsecond.2.2.2.1
    omega
  have hl : (18 + s.low) / 10 = 1 := by omega
  calc
    t = nextState s 18 t.high := hfirst.2.2.2.2
    _ = stockState s.overflow := by
      simp only [nextState, stockState, hh, hl] <;> rfl

theorem actual_two_eighteen (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = 18) (hsecond : q (i + 1) = 18) :
    actualState L q (i + 1) = stockState (carry q L) := by
  have hs : (actualState L q i).low ≤ 1 :=
    carry_bounded q L ha.2.2.1 i (by omega)
  have he := actual_transition L q ha i (by omega)
  have hf := actual_transition L q ha (i + 1) hi
  rw [hfirst] at he
  rw [hsecond] at hf
  exact two_eighteen_state hs he hf

theorem ready_two_eighteen (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (i : Nat) (hi : i + 1 < width w / 2)
    (hfirst : columns w i = 18) (hsecond : columns w (i + 1) = 18) :
    actualState (width w) (columns w) (i + 1) =
      stockState (carry (columns w) (width w)) :=
  actual_two_eighteen (width w) (columns w) (ready_admissible hr)
    i hi hfirst hsecond

def inputWindow (q : Nat → Nat) (start count : Nat) : List Nat :=
  List.ofFn (fun j : Fin count => q (start + j.val))

def outputWindow (L : Nat) (q : Nat → Nat) (start count : Nat) : List Nat :=
  List.ofFn (fun j : Fin count =>
    emit (actualState L q (start + j.val)) (q (start + j.val))
      (actualState L q (start + j.val + 1)).high)

/-- Insert any number of eighteens strictly inside the two supplied actual
eighteens. The unchanged actual suffix includes the second supplied eighteen. -/
theorem actual_stock_insertion (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = 18) (hsecond : q (i + 1) = 18) (n : Nat) :
    Ready (stockWord (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) ∧
    stepWord (stockWord (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) =
      stockWord (outputWindow L q 0 (i + 1))
        (outputWindow L q (i + 1) (L / 2 - (i + 1)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
        (terminalCenter (actualState L q (L / 2)) (inputCenter L q)) n := by
  have hb : carry q L ≤ 1 :=
    carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hstate := actual_two_eighteen L q ha i hi hfirst hsecond
  have hp : PairPath (initial (carry q L))
      (inputWindow q 0 (i + 1)) (outputWindow L q 0 (i + 1))
      (stockState (carry q L)) := by
    have h := PairPath.ofFn (i + 1) q (actualState L q)
      (fun j hj => actual_transition L q ha j (by omega))
    rw [actual_initial L q ha, hstate] at h
    simpa only [inputWindow, outputWindow, Nat.zero_add] using h
  have hq : PairPath (stockState (carry q L))
      (inputWindow q (i + 1) (L / 2 - (i + 1)))
      (outputWindow L q (i + 1) (L / 2 - (i + 1)))
      (actualState L q (L / 2)) := by
    have h := PairPath.ofFn (L / 2 - (i + 1))
      (fun j => q (i + 1 + j)) (fun j => actualState L q (i + 1 + j))
      (fun j hj => actual_transition L q ha (i + 1 + j) (by omega))
    have hend : i + 1 + (L / 2 - (i + 1)) = L / 2 := by omega
    simp only [Nat.add_zero, hend, hstate] at h
    simpa only [inputWindow, outputWindow, Nat.add_assoc] using h
  have hp0 : PairPath (initial (carry q L))
      (inputWindow q 0 (i + 1) ++ List.replicate 0 18)
      (outputWindow L q 0 (i + 1)) (stockState (carry q L)) := by
    simpa only [List.replicate_zero, List.append_nil] using hp
  simpa only [Nat.zero_add] using
    stock_transfer (carry q L) 0 n hb
      (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1)))
      (outputWindow L q 0 (i + 1))
      (outputWindow L q (i + 1) (L / 2 - (i + 1)))
      (inputCenter L q) (actualState L q (L / 2)) hp0 hq
      (actual_terminal L q ha)

#print axioms two_eighteen_state
#print axioms actual_two_eighteen
#print axioms ready_two_eighteen
#print axioms actual_stock_insertion

end P196.OriginalArithmeticGuard.OriginalEighteenInterior
