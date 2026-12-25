import P196.Foundations.LychrelDigitSums

/-! Necessary SAME-source entry for an actual successor beginning 9,0,4.
Every low and reflected carry belongs to the supplied admissible source.
Excluded research source: independent review and native verification pending. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def NineZeroFourEntry (b : Nat → Nat) (L : Nat) : Prop :=
  carry b L = 0 ∧
  b 0 = 4 ∧ b 1 = 10 ∧ b 2 = 1 ∧
  carry b 1 = 0 ∧ carry b 2 = 1 ∧ carry b 3 = 0 ∧
  carry b (L-1) = 1 ∧ carry b (L-2) = 0 ∧ carry b (L-3) = 1

private theorem growth_outer_nine (A h l : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 1)
    (he : 9+10*l = A+1) :
    A = 18 ∧ l = 1 := by omega

private theorem growth_nine_zero_impossible (B h : Nat)
    (hh : h ≤ 1)
    (he : (B+1)%10+(18+h)%10 = 0) : False := by omega

private theorem nongrowth_outer_nine (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 9) :
    A = 4 ∧ h = 1 := by omega

private theorem nongrowth_second_zero (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 1)
    (he : A%10+(A+h)%10 = 0) :
    A = 10 ∧ h = 0 := by omega

private theorem nongrowth_third_four (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 0)
    (he : (A+1)%10+(A+h)%10 = 4) :
    A = 1 ∧ h = 1 := by omega

/-- An actual successor beginning 9,0,4 forces a nongrowth source beginning
4,10,1, together with all three literal low and reflected carry cuts.
No predecessor existence or orbit occurrence is asserted. -/
theorem nine_zero_four_predecessor_entry
    (b : Nat → Nat) (L : Nat) (hb : Admissible L b) (hL : 3 ≤ L)
    (h0 : nextColumns b L 0 = 9)
    (h1 : nextColumns b L 1 = 0)
    (h2 : nextColumns b L 2 = 4) :
    NineZeroFourEntry b L := by
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have ix0 : L-1-0 = L-1 := by omega
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have cb := carry_bounded b L hb.2.2.1
  have hcBound := cb L (Nat.le_refl L)
  have hcCases : carry b L = 0 ∨ carry b L = 1 := by omega
  have hc : carry b L = 0 := by
    rcases hcCases with hz | ho
    · exact hz
    · have ht0 : (b 0+carry b (L-1))/10 = 1 := by
        have h := (folded_carry_transition b L 0 hb.1 hb.2.2.2.1).2
        simpa only [Nat.sub_zero, ix0, ho] using h.symm
      have he0 := next_column_overflow_outer b L hb.1 ho
      rw [h0] at he0
      obtain ⟨hb0, hl1⟩ := growth_outer_nine (b 0) (carry b (L-1))
        (carry b 1) (hb.2.2.1 0 hb.1)
        (cb _ (Nat.sub_le _ _)) ht0 he0
      have hdelay :
          extended b L (L-1) = (18+carry b (L-1))%10 := by
        have h := folded_delay_update b L 0 hb.1 hb.2.2.2.1
        simpa only [Nat.zero_add, Nat.sub_zero, hb0] using h
      have he1 : (b 1+1)%10+(18+carry b (L-1))%10 = 0 := by
        have h := (folded_emission_overflow b L 1 hi1 ho).symm.trans h1
        simpa only [hl1, hdelay] using h
      exact False.elim (growth_nine_zero_impossible
        (b 1) (carry b (L-1)) (cb _ (Nat.sub_le _ _)) he1)
  have ht0 : (b 0+carry b (L-1))/10 = 0 := by
    have h := (folded_carry_transition b L 0 hb.1 hb.2.2.2.1).2
    simpa only [Nat.sub_zero, ix0, hc] using h.symm
  have he0 : b 0%10+(b 0+carry b (L-1))%10 = 9 := by
    have h := (folded_emission_no_overflow b L 0 hb.1 hb.2.2.2.1 hc).symm.trans h0
    simpa only [ix0, show carry b 0 = 0 from rfl, Nat.add_zero] using h
  obtain ⟨hb0, hh1⟩ := nongrowth_outer_nine (b 0) (carry b (L-1))
    (hb.2.2.1 0 hb.1) (cb _ (Nat.sub_le _ _)) ht0 he0
  have hl1 : carry b 1 = 0 := by
    change (b 0+0)/10 = 0
    rw [hb0]
  have ht1 : (b 1+carry b (L-2))/10 = 1 := by
    have h := (folded_carry_transition b L 1 hi1 hb.2.2.2.1).2
    simpa only [ix1, hh1] using h.symm
  have he1 : b 1%10+(b 1+carry b (L-2))%10 = 0 := by
    have h := (folded_emission_no_overflow b L 1 hi1 hb.2.2.2.1 hc).symm.trans h1
    simpa only [ix1, hl1, Nat.add_zero] using h
  obtain ⟨hb1, hh2⟩ := nongrowth_second_zero (b 1) (carry b (L-2))
    (hb.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _)) ht1 he1
  have hl2 : carry b 2 = 1 := by
    change (b 1+carry b 1)/10 = 1
    rw [hb1, hl1]
  have ht2 : (b 2+carry b (L-3))/10 = 0 := by
    have h := (folded_carry_transition b L 2 hi2 hb.2.2.2.1).2
    simpa only [ix2, hh2] using h.symm
  have he2 : (b 2+1)%10+(b 2+carry b (L-3))%10 = 4 := by
    have h := (folded_emission_no_overflow b L 2 hi2 hb.2.2.2.1 hc).symm.trans h2
    simpa only [ix2, hl2] using h
  obtain ⟨hb2, hh3⟩ := nongrowth_third_four (b 2) (carry b (L-3))
    (hb.2.2.1 2 hi2) (cb _ (Nat.sub_le _ _)) ht2 he2
  have hl3 : carry b 3 = 0 := by
    change (b 2+carry b 2)/10 = 0
    rw [hb2, hl2]
  exact ⟨hc, hb0, hb1, hb2, hl1, hl2, hl3, hh1, hh2, hh3⟩

#print axioms nine_zero_four_predecessor_entry

end P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor
