import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
The literal H prefix excludes a fourteen-profile cut near the opposite edge.
All delays and high carries below belong to the same actualState.

This source is pending native compilation. It does not select a FourteenSurvivor
or assert that one occurs on the original orbit.
-/
namespace Direct196Overflow.HPrefixFourteenRoom

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer

set_option autoImplicit false
set_option Elab.async false

private theorem carry_after_sixteen_nines
    (q : Nat → Nat) (m : Nat)
    (hzero : q 0 = 16)
    (hnines : ∀ a, a < m + 2 → q (a + 1) = 9) :
    ∀ a, a ≤ m + 2 → carry q (a + 1) = 1 := by
  intro a
  induction a with
  | zero =>
    intro _
    calc
      carry q (0 + 1) = (q 0 + 0) / 10 := rfl
      _ = (16 + 0) / 10 := by rw [hzero]
      _ = 1 := rfl
  | succ a ih =>
    intro ha
    have hprev : carry q (a + 1) = 1 := ih (by omega)
    have hcol : q (a + 1) = 9 := hnines a (by omega)
    calc
      carry q ((a + 1) + 1) =
          (q (a + 1) + carry q (a + 1)) / 10 := rfl
      _ = (9 + 1) / 10 := by rw [hcol, hprev]
      _ = 1 := rfl

private theorem extended_profile_prefix_room
    (q : Nat → Nat) (W m k : Nat)
    (hk : k ≤ W)
    (hzero : q 0 = 16)
    (hnines : ∀ a, a < m + 2 → q (a + 1) = 9)
    (hprofile : extended q W k + 1 = 4 + carry q k) :
    m + 3 ≤ k := by
  by_cases hroom : m + 3 ≤ k
  · exact hroom
  · have hsmall : k ≤ m + 2 := by omega
    by_cases hinside : k < W
    · rw [extended, if_pos hinside] at hprofile
      by_cases hzeroIndex : k = 0
      · subst k
        have hc : carry q 0 = 0 := rfl
        have ho : output q 0 = 6 := by
          calc
            output q 0 = (q 0 + 0) % 10 := rfl
            _ = (16 + 0) % 10 := by rw [hzero]
            _ = 6 := rfl
        rw [ho, hc] at hprofile
        omega
      · have hindex : k = (k - 1) + 1 := by omega
        have hcol : q k = 9 := by
          rw [hindex]
          exact hnines (k - 1) (by omega)
        have hc : carry q k = 1 := by
          rw [hindex]
          exact carry_after_sixteen_nines q m hzero hnines (k - 1) (by omega)
        have ho : output q k = 0 := by
          calc
            output q k = (q k + carry q k) % 10 := rfl
            _ = (9 + 1) % 10 := by rw [hcol, hc]
            _ = 0 := rfl
        rw [ho, hc] at hprofile
        omega
    · have hboundary : k = W := by omega
      rw [extended, if_neg hinside, hboundary] at hprofile
      omega

/-- The exact delay/high equation excludes every cut whose reflected index
falls within the literal sixteen/nines prefix, including the final-carry
boundary and the no-overflow sentinel. -/
theorem actual_state_fourteen_prefix_room
    (q : Nat → Nat) (W m j : Nat)
    (hzero : q 0 = 16)
    (hnines : ∀ a, a < m + 2 → q (a + 1) = 9)
    (hfourteen : (actualState W q j).delay.toNat + 1 =
      4 + (actualState W q j).high) :
    m + 3 ≤ W - j := by
  change
    (if carry q W = 0 then (-1 : Int)
      else Int.ofNat (extended q W (W - j))).toNat + 1 =
      4 + carry q (W - j) at hfourteen
  by_cases hoverflow : carry q W = 0
  · rw [if_pos hoverflow] at hfourteen
    change 0 + 1 = 4 + carry q (W - j) at hfourteen
    omega
  · rw [if_neg hoverflow] at hfourteen
    change extended q W (W - j) + 1 = 4 + carry q (W - j) at hfourteen
    exact extended_profile_prefix_room q W m (W - j)
      (Nat.sub_le W j) hzero hnines hfourteen

/-- Specialize the same H row to its original EarlierAHistory width LD - 2.
The two conditional conclusions are the existing nine-column and
twelve-column room inequalities, with their exact run-length thresholds. -/
theorem earlier_a_fourteen_prefix_room
    (q : Nat → Nat) (LD m j : Nat)
    (hzero : q 0 = 16)
    (hnines : ∀ a, a < m + 2 → q (a + 1) = 9)
    (hfourteen : (actualState (LD - 2) q j).delay.toNat + 1 =
      4 + (actualState (LD - 2) q j).high) :
    j + m + 4 < LD ∧
      (7 ≤ m → j + 11 < LD) ∧
      (10 ≤ m → j + 14 < LD) := by
  have hroom := actual_state_fourteen_prefix_room q (LD - 2) m j
    hzero hnines hfourteen
  have hsum : j + m + 4 < LD := by omega
  refine ⟨hsum, ?_, ?_⟩
  · intro hm
    omega
  · intro hm
    omega

end Direct196Overflow.HPrefixFourteenRoom

#print axioms Direct196Overflow.HPrefixFourteenRoom.actual_state_fourteen_prefix_room
#print axioms Direct196Overflow.HPrefixFourteenRoom.earlier_a_fourteen_prefix_room
