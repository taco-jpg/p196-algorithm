import P196.Direct196Overflow.AZeroBalanceZeroNext

/-!
One correlated upper reset after UpperOne/G4 cannot survive the next
original binary-D column. This is the low-I (I00) reset only; the
distinct I10 reset is not excluded. No new transition query is used.
-/
namespace Direct196Overflow.AZeroUpperResetExclusion
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroBalanceZeroNext
set_option autoImplicit false
set_option Elab.async false

def LowIReset (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ 0 < (s 1).delay.toNat ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).high = 1 ∧ (s 6).delay.toNat = 0) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).high = 1 ∧ (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

theorem low_I_reset_binary_impossible :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : LowIReset s) (_hbinary : a 10 = 0 ∨ a 10 = 11), False := by
  intro s t a ht he hp hbinary
  rcases hp with ⟨hP,hdelay,hL,hK,hJ,hI,hH,hG,hF,hE⟩
  have hzero := balance_zero_binary_tail_next_cases
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+6) (by omega) (by omega))
    hH.1 (by simpa only [hH.2.1] using (Nat.le_refl 1))
    (by rw [hH.2.1,hH.2.2.1,hH.2.2.2])
    hG hF hE hbinary
  have hHin : a 6 = a 7+9*(s 6).high := hzero.1
  have hGcase : a 7 = 4 ∨ a 7 = 7 := by
    rcases hzero.2.2 with h4 | h7
    · exact Or.inl h4.1
    · exact Or.inr h7.1
  have hHcase : a 6 = 13 ∨ a 6 = 16 := by
    rw [hH.2.2.1] at hHin
    omega
  have bL := (ht 2 (by decide) (by decide)).2.2.1
  have bK := (ht 3 (by decide) (by decide)).2.2.1
  have bJ := (ht 4 (by decide) (by decide)).2.2.1
  have bI := (ht 5 (by decide) (by decide)).2.2.1
  have qL := (ht 2 (by decide) (by decide)).2.2.2.1.trans hL.2.2
  have qK := (ht 3 (by decide) (by decide)).2.2.2.1.trans hK.2.2
  have qJ := (ht 4 (by decide) (by decide)).2.2.2.1.trans hJ.2.2
  have qI := (ht 5 (by decide) (by decide)).2.2.2.1.trans hI.2.2
  have eL : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hL.1,if_true,hL.2.1]
      using he 2 (by decide) (by decide)
  have eK : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,hK.1,if_true,hK.2.1]
      using he 3 (by decide) (by decide)
  have eJ : a 4%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,hJ.1,if_true,hJ.2.1,Nat.add_zero]
      using he 4 (by decide) (by decide)
  have eI : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,hI.1,if_true,hI.2.1,Nat.add_zero]
      using he 5 (by decide) (by decide)
  have hIlt : a 5 < 10 := by omega
  have hIblt : a 5+(t 5).high < 10 := by omega
  have hJlt : a 4 < 10 := by omega
  have hJblt : a 4+(t 4).high < 10 := by omega
  rw [Nat.mod_eq_of_lt hIlt,Nat.mod_eq_of_lt hIblt] at eI
  rw [Nat.mod_eq_of_lt hJlt,Nat.mod_eq_of_lt hJblt] at eJ
  have hIinput : a 5 = 6 ∨ a 5 = 8 := by omega
  have hJinput : a 4 = 3 ∨ a 4 = 4 := by omega
  have hKinput : a 3 = 1 := by
    rcases hJinput with h3 | h4 <;> omega
  have hLinput : a 2 = 0 := by omega
  have eP : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,hP,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  omega

theorem physical_low_I_reset_binary_impossible :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hp : LowIReset (fun r => actualState (W r) (q r) j))
    (_hbinary : q 10 j = 0 ∨ q 10 j = 11), False := by
  intro W q j ha hcols hfit hp hbinary
  apply low_I_reset_binary_impossible
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => q r j) ?_ ?_ hp hbinary
  · intro r hr hrl
    exact actual_transition_full (W r) (q r) (ha r (by omega)) j
      (hfit r hr (by omega))
  · intro r hr hrl
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) j
      (hfit r hr (by omega))).trans
        (hcols r hrl j (hfit (r+1) (by omega) (by omega))).symm

#print axioms low_I_reset_binary_impossible
#print axioms physical_low_I_reset_binary_impossible
end Direct196Overflow.AZeroUpperResetExclusion
