import P196.Direct196Overflow.AZeroZeroOneNineExit
import P196.Direct196Overflow.AZeroNineRunParity

/-!
The complementary G01 first exit transports the SAME preceding growing-row
balance and its parity. The existing B4 prefix-parity theorem is used after
one original nine step from B5. No F/E suffix persistence or exit value is
inferred here.
-/
namespace Direct196Overflow.AZeroZeroOneNineBalance
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroOneNineExit
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroNineRunParity
set_option autoImplicit false
set_option Elab.async false

/-- The existing balance5 parity argument on a selected full-width nine prefix. -/
theorem actual_nine_prefix_balance_five_parity
    (h : Nat → Nat) (L j k : Nat)
    (ha : Admissible L h) (hjk : j ≤ k) (hk : k ≤ L)
    (hg : (actualState L h j).overflow = 1)
    (hbalance : (actualState L h j).delay.toNat+
      (actualState L h j).low = 5+(actualState L h j).high)
    (hOriginalPrefix : ∀ i, j ≤ i → i < k → nextColumns h L i = 9) :
    ((k-j)%2 = 0 ∧ (actualState L h k).delay.toNat+
        (actualState L h k).low = 5+(actualState L h k).high) ∨
    ((k-j)%2 = 1 ∧ (actualState L h k).delay.toNat+
        (actualState L h k).low = 4+(actualState L h k).high) := by
  by_cases same : k = j
  · apply Or.inl
    constructor
    · simp only [same,Nat.sub_self,Nat.zero_mod]
    · simpa only [same] using hbalance
  · have later : j < k := by omega
    have fit : j < L := by omega
    have hnine : nextColumns h L j = 9 := hOriginalPrefix j (Nat.le_refl _) later
    obtain ⟨_input,_low,next_balance⟩ :=
      actual_growth_nine_complements_balance h L j 5 ha fit hg
        (by decide) (by decide) hbalance hnine
    have b4 : (actualState L h (j+1)).delay.toNat+
        (actualState L h (j+1)).low =
          4+(actualState L h (j+1)).high := by omega
    have carry_one : DecimalDigits.carry h L = 1 := by
      change DecimalDigits.carry h L = 1 at hg
      exact hg
    let n := k-(j+1)
    have ix : j+1+n = k := by dsimp [n]; omega
    have pref : ∀ i, j+1 ≤ i → i < j+1+n → nextColumns h L i = 9 := by
      intro i lower upper
      exact hOriginalPrefix i (by omega) (by omega)
    have result := actual_balance_four_prefix_parity h L (j+1) ha
      carry_one b4 n (by omega) pref
    rcases result with even | odd
    · apply Or.inr
      refine ⟨?_,?_⟩
      · have distance : k-j = n+1 := by dsimp [n]; omega
        omega
      · simpa only [ix] using even.2
    · apply Or.inl
      refine ⟨?_,?_⟩
      · have distance : k-j = n+1 := by dsimp [n]; omega
        omega
      · simpa only [ix] using odd.2


/-- A SAME H/G exit with initial H balance5 retains exact prefix parity.
The complete H-to-G map is supplied on the original target width L+1. -/
theorem actual_first_zero_one_exit_balance_five_parity
    (h g : Nat → Nat) (L j : Nat)
    (ha : Admissible L h) (hga : Admissible (L+1) g)
    (hcols : ∀ i, i < L+1 → g i = nextColumns h L i)
    (hroom : 2*j ≤ L)
    (hg : (actualState L h j).overflow = 1)
    (hbalance : (actualState L h j).delay.toNat+
      (actualState L h j).low = 5+(actualState L h j).high)
    (hl : (actualState (L+1) g j).low = 0)
    (hh : (actualState (L+1) g j).high = 1) :
    ∃ k, j ≤ k ∧ 2*k ≤ L ∧
      (actualState (L+1) g k).low = 0 ∧
      (actualState (L+1) g k).high = 1 ∧
      g k ≠ 9 ∧
      (∀ i, j ≤ i → i < k → g i = 9) ∧
      (((k-j)%2 = 0 ∧ (actualState L h k).delay.toNat+
          (actualState L h k).low = 5+(actualState L h k).high) ∨
       ((k-j)%2 = 1 ∧ (actualState L h k).delay.toNat+
          (actualState L h k).low = 4+(actualState L h k).high)) := by
  obtain ⟨k,hkj,hkr,hkl,hkh,hkn,hOriginalPrefix⟩ :=
    actual_first_non_nine_zero_one_exit g (L+1) j hga (by omega) hl hh
  have room : 2*k ≤ L := by omega
  refine ⟨k,hkj,room,hkl,hkh,hkn,hOriginalPrefix,?_⟩
  have emitted_prefix : ∀ i, j ≤ i → i < k → nextColumns h L i = 9 := by
    intro i lower upper
    exact (hcols i (by omega)).symm.trans (hOriginalPrefix i lower upper)
  exact actual_nine_prefix_balance_five_parity h L j k ha hkj (by omega)
    hg hbalance emitted_prefix

#print axioms actual_first_zero_one_exit_balance_five_parity
#print axioms actual_nine_prefix_balance_five_parity
end Direct196Overflow.AZeroZeroOneNineBalance
