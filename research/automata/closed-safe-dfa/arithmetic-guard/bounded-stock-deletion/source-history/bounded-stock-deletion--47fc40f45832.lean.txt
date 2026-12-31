import P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

/-!
Bounded deletion inside one designated constant block of the SAME original row.
The chosen DFA period is reused only through its existing multiple-loop theorem.
At least one original coefficient remains on both sides of the removed interval.
No maximal-run, edited-orbit, eventual-Bad or stock-extinction claim is made.
-/
namespace P196.OriginalArithmeticGuard.BoundedStockDeletion

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut
open P196.OriginalArithmeticGuard.ActualStockPump
open P196.OriginalArithmeticGuard.AllLabelStockPump
open P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def removalCopies (R b p : Nat) : Nat := (R - (b + 2)) / p

def removedPairs (R b p : Nat) : Nat := removalCopies R b p * p

def residualStock (R b p : Nat) : Nat := R - removedPairs R b p

def shortenedInput (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat) : Agent107.FoldedTransducer.Word :=
  replacementInput digit L q (a + b + 1) (removedPairs R b p) 0

def shortenedOutput (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat) : Agent107.FoldedTransducer.Word :=
  replacementOutput (pumpOutputDigit digit L q (a + b))
    L q (a + b + 1) (removedPairs R b p) 0

/-- The quotient removes a positive multiple and leaves both anchors. -/
theorem bounded_stock_arithmetic (N R b p : Nat)
    (hp : 0 < p) (hbp : b + p ≤ N) (hR : N + 2 ≤ R) :
    0 < removalCopies R b p ∧
    0 < removedPairs R b p ∧
    b + 2 + removedPairs R b p ≤ R ∧
    residualStock R b p = b + 2 + (R - (b + 2)) % p ∧
    2 ≤ residualStock R b p ∧ residualStock R b p ≤ N + 1 ∧
    residualStock R b p + removedPairs R b p = R := by
  have havail : p ≤ R - (b + 2) := by omega
  have hk := Nat.div_pos havail hp
  have hremoved := Nat.mul_pos hk hp
  have hle := Nat.div_mul_le_self (R - (b + 2)) p
  have hrem := Nat.mod_lt (R - (b + 2)) hp
  have hsum := Nat.div_add_mod (R - (b + 2)) p
  rw [Nat.mul_comm p ((R - (b + 2)) / p)] at hsum
  simp only [removalCopies, removedPairs, residualStock]
  omega

/- The public zero-insertion endpoint already supplies the full-window split.
These projections do not reprove its list or transducer semantics. -/
private theorem window_split (q : Nat → Nat) (start x y : Nat) :
    inputWindow q start (x + y) =
      inputWindow q start x ++ inputWindow q (start + x) y := by
  have hdiv : (2 * (x + y)) / 2 = x + y :=
    Nat.mul_div_cancel_left (x + y) (by decide)
  have htail : x + y - x = y := by omega
  have h := congrArg (fun w : Agent107.FoldedTransducer.Word => w.pairs)
    (cutInput_zero 0 (2 * (x + y)) (fun j => q (start + j)) x (by omega))
  simpa only [cutInput, blockWord, foldPrefix, inputWindow, hdiv, htail,
    List.replicate_zero, List.append_nil, Nat.zero_add, Nat.add_assoc]
    using h.symm

private theorem window_constant (q : Nat → Nat) (start n digit : Nat)
    (hstock : ∀ j : Nat, j < n → q (start + j) = digit) :
    inputWindow q start n = List.replicate n digit := by
  have hdiv : (2 * n) / 2 = n := Nat.mul_div_cancel_left n (by decide)
  have h := congrArg (fun w : Agent107.FoldedTransducer.Word => w.pairs)
    (replacementInput_one digit (2 * n) (fun j => q (start + j)) 0 n
      (by omega) (by
        intro j hj
        simpa only [Nat.zero_add] using hstock j hj))
  simpa only [replacementInput, blockWord, foldPrefix, inputWindow, hdiv,
    Nat.zero_add, Nat.one_mul, Nat.sub_self, List.ofFn_zero,
    List.nil_append, List.append_nil] using h.symm

/-- The entire exterior of the designated original block is literal.
The result is a residual stock in those same outer caps and true center. -/
theorem shortened_input_caps (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat) (hreserve : a + R ≤ L / 2)
    (hroom : b + 2 + removedPairs R b p ≤ R)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit) :
    shortenedInput digit L q a R b p =
      blockWord digit (inputWindow q 0 a)
        (inputWindow q (a + R) (L / 2 - (a + R)))
        (inputCenter L q) (residualStock R b p) := by
  have hleft :
      inputWindow q 0 (a + b + 1) =
        inputWindow q 0 a ++ List.replicate (b + 1) digit := by
    have he : a + b + 1 = a + (b + 1) := by omega
    rw [he, window_split q 0 a (b + 1)]
    simp only [Nat.zero_add]
    rw [window_constant q a (b + 1) digit (by
      intro j hj
      exact hstock j (by omega))]
  have hlen :
      (R - (b + 1 + removedPairs R b p)) + (L / 2 - (a + R)) =
        L / 2 - (a + b + 1 + removedPairs R b p) := by omega
  have hend :
      a + b + 1 + removedPairs R b p +
        (R - (b + 1 + removedPairs R b p)) = a + R := by omega
  have hright :
      inputWindow q (a + b + 1 + removedPairs R b p)
        (L / 2 - (a + b + 1 + removedPairs R b p)) =
      List.replicate (R - (b + 1 + removedPairs R b p)) digit ++
        inputWindow q (a + R) (L / 2 - (a + R)) := by
    rw [← hlen, window_split, hend]
    rw [window_constant q (a + b + 1 + removedPairs R b p)
      (R - (b + 1 + removedPairs R b p)) digit (by
        intro j hj
        have he := hstock (b + 1 + removedPairs R b p + j) (by omega)
        simpa only [Nat.add_assoc] using he)]
  have hcount :
      (b + 1) + (R - (b + 1 + removedPairs R b p)) =
        residualStock R b p := by
    unfold residualStock
    omega
  unfold shortenedInput
  rw [replacementInput_zero, hleft, hright]
  simp only [blockWord, List.append_assoc]
  rw [← List.append_assoc (List.replicate (b + 1) digit)
    (List.replicate (R - (b + 1 + removedPairs R b p)) digit)
    (inputWindow q (a + R) (L / 2 - (a + R))),
    List.replicate_append_replicate, hcount]

/-- All retained output columns and the original terminal are literal. -/
theorem shortened_output_literal (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat) :
    shortenedOutput digit L q a R b p =
      ⟨outputWindow L q 0 (a + b + 1) ++
        (outputWindow L q (a + b + 1 + removedPairs R b p)
          (L / 2 - (a + b + 1 + removedPairs R b p)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩ := by
  exact replacementOutput_zero (pumpOutputDigit digit L q (a + b))
    L q (a + b + 1) (removedPairs R b p)

theorem shortened_pair_count (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat)
    (hbound : a + b + 1 + removedPairs R b p ≤ L / 2) :
    (shortenedInput digit L q a R b p).pairs.length + removedPairs R b p =
      L / 2 := by
  have h := replacement_pair_count digit L q (a + b + 1)
    (removedPairs R b p) 0 hbound
  simpa only [shortenedInput, Nat.zero_mul, Nat.add_zero] using h

/-- Full physical width loses twice the number of removed folded pairs. -/
theorem shortened_width_drop (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat)
    (hbound : a + b + 1 + removedPairs R b p ≤ L / 2) :
    width (shortenedInput digit L q a R b p) + 2 * removedPairs R b p = L := by
  have hp := shortened_pair_count digit L q a R b p hbound
  have hc : (shortenedInput digit L q a R b p).center = inputCenter L q := rfl
  have hw : width (shortenedInput digit L q a R b p) =
      (shortenedInput digit L q a R b p).pairs.length +
        (inputCenter L q).toList.length +
        (shortenedInput digit L q a R b p).pairs.length := by
    simp only [width, fullCoefficients, List.length_append,
      List.length_reverse, hc]
  have hmod := Nat.mod_lt L (by decide : 0 < 2)
  have hdiv := Nat.mod_add_div L 2
  rw [hw]
  by_cases he : L % 2 = 0
  · have hcenter : (inputCenter L q).toList.length = 0 := by
      rw [inputCenter, if_pos he]
      rfl
    rw [hcenter]
    omega
  · have hcenter : (inputCenter L q).toList.length = 1 := by
      rw [inputCenter, if_neg he]
      rfl
    rw [hcenter]
    omega

/-- A designated actual constant block has a bounded representative in the
SAME closed DFA. The selected multiple is deleted inside the block, retaining
its literal caps, its true center, and at least two original stock entries.
The full actual row and selected cut states remain explicit. -/
theorem actual_bounded_stock_deletion {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (a R digit : Nat) (hreserve : a + R ≤ L / 2)
    (hlarge : N + 2 ≤ R)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit) :
    ∃ b p : Nat,
      b < N ∧ 0 < p ∧ b + p ≤ N ∧
      0 < removalCopies R b p ∧ 0 < removedPairs R b p ∧
      b + 2 + removedPairs R b p ≤ R ∧
      residualStock R b p = b + 2 + (R - (b + 2)) % p ∧
      2 ≤ residualStock R b p ∧ residualStock R b p ≤ N + 1 ∧
      actualState L q (a + b + 1 + removedPairs R b p) =
        actualState L q (a + b + 1) ∧
      M.run M.start (inputWindow q 0 (a + b + 1 + removedPairs R b p)) =
        M.run M.start (inputWindow q 0 (a + b + 1)) ∧
      shortenedInput digit L q a R b p =
        blockWord digit (inputWindow q 0 a)
          (inputWindow q (a + R) (L / 2 - (a + R)))
          (inputCenter L q) (residualStock R b p) ∧
      Ready (shortenedInput digit L q a R b p) ∧
      M.accepts (shortenedInput digit L q a R b p) ∧
      stepWord (shortenedInput digit L q a R b p) =
        shortenedOutput digit L q a R b p ∧
      M.accepts (shortenedOutput digit L q a R b p) ∧
      (shortenedInput digit L q a R b p).pairs.length + removedPairs R b p =
        L / 2 ∧
      width (shortenedInput digit L q a R b p) + 2 * removedPairs R b p = L := by
  have hprefix : ∀ j : Nat, j < N + 2 → q (a + j) = digit := by
    intro j hj
    exact hstock j (by omega)
  obtain ⟨b, p, hb, hp, hbp, hloops⟩ :=
    actual_constant_cut_period M digit L q a hprefix
  obtain ⟨hk, hremoved, hroom, hres, hlo, hhi, htotal⟩ :=
    bounded_stock_arithmetic N R b p hp hbp hlarge
  have hlocal : ∀ j : Nat, j < removedPairs R b p + 2 →
      q (a + b + j) = digit := by
    intro j hj
    simpa only [Nat.add_assoc] using hstock (b + j) (by omega)
  have hfirst : q (a + b) = digit := by
    simpa only [Nat.add_zero] using hlocal 0 (by omega)
  have hsegment : ∀ j : Nat, j < removedPairs R b p →
      q (a + b + 1 + j) = digit := by
    intro j hj
    simpa only [Nat.add_assoc] using hlocal (1 + j) (by omega)
  have hend : a + b + 1 + removedPairs R b p < L / 2 := by omega
  have hstate :=
    actual_constant_interval_state L q ha (a + b) (removedPairs R b p)
      digit hend hlocal
  have hloop : CutLoop M digit L q (a + b + 1) (removedPairs R b p) := by
    exact hloops (removalCopies R b p)
  have hrepeat :
      M.run M.start (inputWindow q 0 (a + b + 1 + removedPairs R b p)) =
        M.run M.start (inputWindow q 0 (a + b + 1)) := by
    rw [window_split q 0 (a + b + 1) (removedPairs R b p)]
    simp only [Nat.zero_add]
    rw [window_constant q (a + b + 1) (removedPairs R b p) digit hsegment,
      M.run_append]
    exact hloop
  have hclosed :=
    actual_replacement_closed M hc L q ha haccept
      (a + b) (removedPairs R b p) digit 0 hremoved (by omega)
      hfirst hsegment hstate hrepeat
  exact ⟨b, p, hb, hp, hbp, hk, hremoved, hroom, hres, hlo, hhi,
    hstate, hrepeat,
    shortened_input_caps digit L q a R b p hreserve hroom hstock,
    hclosed.1, hclosed.2.1, hclosed.2.2.1, hclosed.2.2.2,
    shortened_pair_count digit L q a R b p (by omega),
    shortened_width_drop digit L q a R b p (by omega)⟩

#print axioms bounded_stock_arithmetic
#print axioms shortened_input_caps
#print axioms shortened_output_literal
#print axioms shortened_pair_count
#print axioms shortened_width_drop
#print axioms actual_bounded_stock_deletion

end P196.OriginalArithmeticGuard.BoundedStockDeletion
