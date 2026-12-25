import P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor

/-! Necessary prefix descent along supplied actual finite successor edges.
The eighteen-zero-nine entry declarations are moved without proof changes.
No predecessor existence, final-low-row condition, or orbit occurrence is asserted.
Excluded research source: independent review and native verification pending. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def EighteenZeroNineEntry (a : Nat → Nat) (L : Nat) : Prop :=
  carry a L = 0 ∧
  a 0 = 9 ∧ a 1 = 0 ∧ a 2 = 4 ∧
  carry a 1 = 0 ∧ carry a 2 = 0 ∧ carry a 3 = 0 ∧
  carry a (L-1) = 0 ∧ carry a (L-2) = 0 ∧ carry a (L-3) = 1

private theorem growth_outer_eighteen_impossible (A c : Nat)
    (hA : A ≤ 18) (hc : c = A/10)
    (he : 18+10*c = A+1) : False := by omega

private theorem outer_eighteen (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hc : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 18) :
    A = 9 ∧ h = 0 := by omega

private theorem inner_zero (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hc : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 0) :
    A = 0 ∧ h = 0 := by omega

private theorem inner_nine_from_zero (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hc : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 9) :
    A = 4 ∧ h = 1 := by omega

/-- Target prefix18,0,9 forces source entry9,0,4 with actual carry ports.
The source is supplied; no predecessor is selected. -/
theorem eighteen_zero_nine_predecessor_entry
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a) (hL : 3 ≤ L)
    (h0 : nextColumns a L 0 = 18)
    (h1 : nextColumns a L 1 = 0)
    (h2 : nextColumns a L 2 = 9) :
    EighteenZeroNineEntry a L := by
  have cb := carry_bounded a L ha.2.2.1
  have hcBound := cb L (Nat.le_refl L)
  have hcCases : carry a L = 0 ∨ carry a L = 1 := by omega
  have hc : carry a L = 0 := by
    rcases hcCases with hz | ho
    · exact hz
    · have he := next_column_overflow_outer a L ha.1 ho
      rw [h0] at he
      have hlo : carry a 1 = a 0/10 := by
        change (a 0+carry a 0)/10 = a 0/10
        rfl
      exact False.elim (growth_outer_eighteen_impossible
        (a 0) (carry a 1) (ha.2.2.1 0 ha.1) hlo he)
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have ix0 : L-1-0 = L-1 := by omega
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have ht0 : (a 0+carry a (L-1))/10 = 0 := by
    have h := (folded_carry_transition a L 0 ha.1 ha.2.2.2.1).2
    simpa only [Nat.sub_zero, ix0, hc] using h.symm
  have he0 : a 0%10+(a 0+carry a (L-1))%10 = 18 := by
    have h := (folded_emission_no_overflow a L 0 ha.1 ha.2.2.2.1 hc).symm.trans h0
    simpa only [ix0, show carry a 0 = 0 from rfl, Nat.add_zero] using h
  obtain ⟨ha0, hh1⟩ := outer_eighteen (a 0) (carry a (L-1))
    (ha.2.2.1 0 ha.1) (cb _ (Nat.sub_le _ _)) ht0 he0
  have hl1 : carry a 1 = 0 := by
    change (a 0+0)/10 = 0
    rw [ha0]
  have ht1 : (a 1+carry a (L-2))/10 = 0 := by
    have h := (folded_carry_transition a L 1 hi1 ha.2.2.2.1).2
    simpa only [ix1, hh1] using h.symm
  have he1 : a 1%10+(a 1+carry a (L-2))%10 = 0 := by
    have h := (folded_emission_no_overflow a L 1 hi1 ha.2.2.2.1 hc).symm.trans h1
    simpa only [ix1, hl1, Nat.add_zero] using h
  obtain ⟨ha1, hh2⟩ := inner_zero (a 1) (carry a (L-2))
    (ha.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _)) ht1 he1
  have hl2 : carry a 2 = 0 := by
    change (a 1+carry a 1)/10 = 0
    rw [ha1, hl1]
  have ht2 : (a 2+carry a (L-3))/10 = 0 := by
    have h := (folded_carry_transition a L 2 hi2 ha.2.2.2.1).2
    simpa only [ix2, hh2] using h.symm
  have he2 : a 2%10+(a 2+carry a (L-3))%10 = 9 := by
    have h := (folded_emission_no_overflow a L 2 hi2 ha.2.2.2.1 hc).symm.trans h2
    simpa only [ix2, hl2, Nat.add_zero] using h
  obtain ⟨ha2, hh3⟩ := inner_nine_from_zero (a 2) (carry a (L-3))
    (ha.2.2.1 2 hi2) (cb _ (Nat.sub_le _ _)) ht2 he2
  have hl3 : carry a 3 = 0 := by
    change (a 2+carry a 2)/10 = 0
    rw [ha2, hl2]
  exact ⟨hc, ha0, ha1, ha2, hl1, hl2, hl3, hh1, hh2, hh3⟩

def FourTenOneEntry (a : Nat → Nat) (L : Nat) : Prop :=
  carry a L = 0 ∧
  a 0 = 2 ∧ a 1 = 5 ∧ a 2 = 0 ∧
  carry a 1 = 0 ∧ carry a 2 = 0 ∧ carry a 3 = 0 ∧
  carry a (L-1) = 0 ∧ carry a (L-2) = 0 ∧ carry a (L-3) = 1

def TwoFiveZeroEntry (a : Nat → Nat) (L : Nat) : Prop :=
  carry a L = 0 ∧
  a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 10 ∧
  carry a 1 = 0 ∧ carry a 2 = 0 ∧ carry a 3 = 1 ∧
  carry a (L-1) = 0 ∧ carry a (L-2) = 1 ∧ carry a (L-3) = 0

private theorem growth_small_outer (A h l Y : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1) (hY : Y ≤ 8)
    (hhigh : (A+h)/10 = 1)
    (he : Y+10*l = A+1) :
    A = Y+9 ∧ l = 1 := by omega

private theorem growth_second_ten (B h k : Nat)
    (hB : B ≤ 18) (hh : h ≤ 1) (hk : k ≤ 1)
    (hhigh : (B+k)/10 = h)
    (he : (B+1)%10+(13+h)%10 = 10) :
    B = 6+9*h := by
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hzero | hone <;> omega

private theorem growth_four_ten_one_impossible (R h k : Nat)
    (hh : h ≤ 1) (hk : k ≤ 1)
    (he : R+(6+9*h+k)%10 = 1) : False := by
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hzero | hone <;> omega

private theorem growth_second_five (B h k : Nat)
    (hB : B ≤ 18) (hh : h ≤ 1) (hk : k ≤ 1)
    (hhigh : (B+k)/10 = h)
    (he : (B+1)%10+(11+h)%10 = 5) :
    B = 3+9*h := by
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hzero | hone <;> omega

private theorem growth_two_five_zero_impossible (R h k : Nat)
    (hh : h ≤ 1) (hk : k ≤ 1)
    (he : R+(3+9*h+k)%10 = 0) : False := by
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hzero | hone <;> omega

private theorem nongrowth_outer_four (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 4) :
    A = 2 ∧ h = 0 := by omega

private theorem nongrowth_second_ten (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 10) :
    A = 5 ∧ h = 0 := by omega

private theorem nongrowth_third_one (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 1) :
    A = 0 ∧ h = 1 := by omega

private theorem nongrowth_outer_two (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 2) :
    A = 1 ∧ h = 0 := by omega

private theorem nongrowth_second_five (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 0)
    (he : A%10+(A+h)%10 = 5) :
    A = 2 ∧ h = 1 := by omega

private theorem nongrowth_third_zero (A h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (hhigh : (A+h)/10 = 1)
    (he : A%10+(A+h)%10 = 0) :
    A = 10 ∧ h = 0 := by omega

/-- Target prefix 4,10,1 forces the SAME supplied predecessor's
prefix 2,5,0 and all three low and reflected carry cuts. -/
theorem four_ten_one_predecessor_entry
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a) (hL : 3 ≤ L)
    (h0 : nextColumns a L 0 = 4)
    (h1 : nextColumns a L 1 = 10)
    (h2 : nextColumns a L 2 = 1) :
    FourTenOneEntry a L := by
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have ix0 : L-1-0 = L-1 := by omega
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have cb := carry_bounded a L ha.2.2.1
  have hcBound := cb L (Nat.le_refl L)
  have hcCases : carry a L = 0 ∨ carry a L = 1 := by omega
  have hc : carry a L = 0 := by
    rcases hcCases with hz | ho
    · exact hz
    · have ht0 : (a 0+carry a (L-1))/10 = 1 := by
        have h := (folded_carry_transition a L 0 ha.1 ha.2.2.2.1).2
        simpa only [Nat.sub_zero, ix0, ho] using h.symm
      have he0 := next_column_overflow_outer a L ha.1 ho
      rw [h0] at he0
      obtain ⟨ha0, hl1⟩ := growth_small_outer
        (a 0) (carry a (L-1)) (carry a 1) 4
        (ha.2.2.1 0 ha.1) (cb _ (Nat.sub_le _ _)) (by decide) ht0 he0
      have hdelay0 :
          extended a L (L-1) = (13+carry a (L-1))%10 := by
        have h := folded_delay_update a L 0 ha.1 ha.2.2.2.1
        simpa only [Nat.zero_add, Nat.sub_zero, ha0] using h
      have he1 : (a 1+1)%10+(13+carry a (L-1))%10 = 10 := by
        have h := (folded_emission_overflow a L 1 hi1 ho).symm.trans h1
        simpa only [hl1, hdelay0] using h
      have ht1 : (a 1+carry a (L-2))/10 = carry a (L-1) := by
        have h := (folded_carry_transition a L 1 hi1 ha.2.2.2.1).2
        simpa only [ix1] using h.symm
      have ha1 := growth_second_ten (a 1)
        (carry a (L-1)) (carry a (L-2))
        (ha.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _))
        (cb _ (Nat.sub_le _ _)) ht1 he1
      have hdelay1 :
          extended a L (L-2) = (a 1+carry a (L-2))%10 := by
        have h := folded_delay_update a L 1 hi1 ha.2.2.2.1
        simpa only [ix1] using h
      have he2 : (a 2+carry a 2)%10+(a 1+carry a (L-2))%10 = 1 := by
        have h := (folded_emission_overflow a L 2 hi2 ho).symm.trans h2
        simpa only [hdelay1] using h
      exact False.elim (growth_four_ten_one_impossible
        ((a 2+carry a 2)%10) (carry a (L-1)) (carry a (L-2))
        (cb _ (Nat.sub_le _ _)) (cb _ (Nat.sub_le _ _))
        (by simpa only [ha1] using he2))
  have ht0 : (a 0+carry a (L-1))/10 = 0 := by
    have h := (folded_carry_transition a L 0 ha.1 ha.2.2.2.1).2
    simpa only [Nat.sub_zero, ix0, hc] using h.symm
  have he0 : a 0%10+(a 0+carry a (L-1))%10 = 4 := by
    have h := (folded_emission_no_overflow a L 0 ha.1 ha.2.2.2.1 hc).symm.trans h0
    simpa only [ix0, show carry a 0 = 0 from rfl, Nat.add_zero] using h
  obtain ⟨ha0, hh1⟩ := nongrowth_outer_four (a 0) (carry a (L-1))
    (ha.2.2.1 0 ha.1) (cb _ (Nat.sub_le _ _)) ht0 he0
  have hl1 : carry a 1 = 0 := by
    change (a 0+0)/10 = 0
    rw [ha0]
  have ht1 : (a 1+carry a (L-2))/10 = 0 := by
    have h := (folded_carry_transition a L 1 hi1 ha.2.2.2.1).2
    simpa only [ix1, hh1] using h.symm
  have he1 : a 1%10+(a 1+carry a (L-2))%10 = 10 := by
    have h := (folded_emission_no_overflow a L 1 hi1 ha.2.2.2.1 hc).symm.trans h1
    simpa only [ix1, hl1, Nat.add_zero] using h
  obtain ⟨ha1, hh2⟩ := nongrowth_second_ten (a 1) (carry a (L-2))
    (ha.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _)) ht1 he1
  have hl2 : carry a 2 = 0 := by
    change (a 1+carry a 1)/10 = 0
    rw [ha1, hl1]
  have ht2 : (a 2+carry a (L-3))/10 = 0 := by
    have h := (folded_carry_transition a L 2 hi2 ha.2.2.2.1).2
    simpa only [ix2, hh2] using h.symm
  have he2 : a 2%10+(a 2+carry a (L-3))%10 = 1 := by
    have h := (folded_emission_no_overflow a L 2 hi2 ha.2.2.2.1 hc).symm.trans h2
    simpa only [ix2, hl2, Nat.add_zero] using h
  obtain ⟨ha2, hh3⟩ := nongrowth_third_one (a 2) (carry a (L-3))
    (ha.2.2.1 2 hi2) (cb _ (Nat.sub_le _ _)) ht2 he2
  have hl3 : carry a 3 = 0 := by
    change (a 2+carry a 2)/10 = 0
    rw [ha2, hl2]
  exact ⟨hc, ha0, ha1, ha2, hl1, hl2, hl3, hh1, hh2, hh3⟩

/-- Target prefix 2,5,0 forces the SAME supplied predecessor's
prefix 1,2,10 and all three low and reflected carry cuts. -/
theorem two_five_zero_predecessor_entry
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a) (hL : 3 ≤ L)
    (h0 : nextColumns a L 0 = 2)
    (h1 : nextColumns a L 1 = 5)
    (h2 : nextColumns a L 2 = 0) :
    TwoFiveZeroEntry a L := by
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have ix0 : L-1-0 = L-1 := by omega
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have cb := carry_bounded a L ha.2.2.1
  have hcBound := cb L (Nat.le_refl L)
  have hcCases : carry a L = 0 ∨ carry a L = 1 := by omega
  have hc : carry a L = 0 := by
    rcases hcCases with hz | ho
    · exact hz
    · have ht0 : (a 0+carry a (L-1))/10 = 1 := by
        have h := (folded_carry_transition a L 0 ha.1 ha.2.2.2.1).2
        simpa only [Nat.sub_zero, ix0, ho] using h.symm
      have he0 := next_column_overflow_outer a L ha.1 ho
      rw [h0] at he0
      obtain ⟨ha0, hl1⟩ := growth_small_outer
        (a 0) (carry a (L-1)) (carry a 1) 2
        (ha.2.2.1 0 ha.1) (cb _ (Nat.sub_le _ _)) (by decide) ht0 he0
      have hdelay0 :
          extended a L (L-1) = (11+carry a (L-1))%10 := by
        have h := folded_delay_update a L 0 ha.1 ha.2.2.2.1
        simpa only [Nat.zero_add, Nat.sub_zero, ha0] using h
      have he1 : (a 1+1)%10+(11+carry a (L-1))%10 = 5 := by
        have h := (folded_emission_overflow a L 1 hi1 ho).symm.trans h1
        simpa only [hl1, hdelay0] using h
      have ht1 : (a 1+carry a (L-2))/10 = carry a (L-1) := by
        have h := (folded_carry_transition a L 1 hi1 ha.2.2.2.1).2
        simpa only [ix1] using h.symm
      have ha1 := growth_second_five (a 1)
        (carry a (L-1)) (carry a (L-2))
        (ha.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _))
        (cb _ (Nat.sub_le _ _)) ht1 he1
      have hdelay1 :
          extended a L (L-2) = (a 1+carry a (L-2))%10 := by
        have h := folded_delay_update a L 1 hi1 ha.2.2.2.1
        simpa only [ix1] using h
      have he2 : (a 2+carry a 2)%10+(a 1+carry a (L-2))%10 = 0 := by
        have h := (folded_emission_overflow a L 2 hi2 ho).symm.trans h2
        simpa only [hdelay1] using h
      exact False.elim (growth_two_five_zero_impossible
        ((a 2+carry a 2)%10) (carry a (L-1)) (carry a (L-2))
        (cb _ (Nat.sub_le _ _)) (cb _ (Nat.sub_le _ _))
        (by simpa only [ha1] using he2))
  have ht0 : (a 0+carry a (L-1))/10 = 0 := by
    have h := (folded_carry_transition a L 0 ha.1 ha.2.2.2.1).2
    simpa only [Nat.sub_zero, ix0, hc] using h.symm
  have he0 : a 0%10+(a 0+carry a (L-1))%10 = 2 := by
    have h := (folded_emission_no_overflow a L 0 ha.1 ha.2.2.2.1 hc).symm.trans h0
    simpa only [ix0, show carry a 0 = 0 from rfl, Nat.add_zero] using h
  obtain ⟨ha0, hh1⟩ := nongrowth_outer_two (a 0) (carry a (L-1))
    (ha.2.2.1 0 ha.1) (cb _ (Nat.sub_le _ _)) ht0 he0
  have hl1 : carry a 1 = 0 := by
    change (a 0+0)/10 = 0
    rw [ha0]
  have ht1 : (a 1+carry a (L-2))/10 = 0 := by
    have h := (folded_carry_transition a L 1 hi1 ha.2.2.2.1).2
    simpa only [ix1, hh1] using h.symm
  have he1 : a 1%10+(a 1+carry a (L-2))%10 = 5 := by
    have h := (folded_emission_no_overflow a L 1 hi1 ha.2.2.2.1 hc).symm.trans h1
    simpa only [ix1, hl1, Nat.add_zero] using h
  obtain ⟨ha1, hh2⟩ := nongrowth_second_five (a 1) (carry a (L-2))
    (ha.2.2.1 1 hi1) (cb _ (Nat.sub_le _ _)) ht1 he1
  have hl2 : carry a 2 = 0 := by
    change (a 1+carry a 1)/10 = 0
    rw [ha1, hl1]
  have ht2 : (a 2+carry a (L-3))/10 = 1 := by
    have h := (folded_carry_transition a L 2 hi2 ha.2.2.2.1).2
    simpa only [ix2, hh2] using h.symm
  have he2 : a 2%10+(a 2+carry a (L-3))%10 = 0 := by
    have h := (folded_emission_no_overflow a L 2 hi2 ha.2.2.2.1 hc).symm.trans h2
    simpa only [ix2, hl2, Nat.add_zero] using h
  obtain ⟨ha2, hh3⟩ := nongrowth_third_zero (a 2) (carry a (L-3))
    (ha.2.2.1 2 hi2) (cb _ (Nat.sub_le _ _)) ht2 he2
  have hl3 : carry a 3 = 1 := by
    change (a 2+carry a 2)/10 = 1
    rw [ha2, hl2]
  exact ⟨hc, ha0, ha1, ha2, hl1, hl2, hl3, hh1, hh2, hh3⟩

private theorem source_width_le_next (a : Nat → Nat) (L : Nat) :
    L ≤ nextWidth a L := by
  unfold nextWidth
  split <;> omega

private theorem finite_successor_admissible
    (a b : Nat → Nat) (L W : Nat)
    (ha : Admissible L a) (hw : nextWidth a L = W)
    (he : ∀ i, i < W → nextColumns a L i = b i) :
    Admissible W b := by
  have h : Admissible W (nextColumns a L) := by
    simpa only [hw] using NormalizationBridge.admissible_next a L ha
  exact NormalizationBridge.admissible_congr W (nextColumns a L) b h he

/-- Four supplied complete successor edges ending in prefix18,0,9 are all
nongrowth. The SAME rows retain their necessary entry coefficients and ports.
This conclusion supplies neither a final-low-row premise nor a first-hit claim. -/
theorem four_predecessors_of_eighteen_zero_nine_are_nongrowth
    (a b c d p : Nat → Nat) (A B C D P : Nat)
    (ha : Admissible A a) (hA : 3 ≤ A)
    (hAB : nextWidth a A = B)
    (hBC : nextWidth b B = C)
    (hCD : nextWidth c C = D)
    (hDP : nextWidth d D = P)
    (hab : ∀ i, i < B → nextColumns a A i = b i)
    (hbc : ∀ i, i < C → nextColumns b B i = c i)
    (hcd : ∀ i, i < D → nextColumns c C i = d i)
    (hdp : ∀ i, i < P → nextColumns d D i = p i)
    (hp0 : p 0 = 18) (hp1 : p 1 = 0) (hp2 : p 2 = 9) :
    TwoFiveZeroEntry a A ∧
    FourTenOneEntry b B ∧
    NineZeroFourEntry c C ∧
    EighteenZeroNineEntry d D ∧
    A = B ∧ B = C ∧ C = D ∧ D = P := by
  have hb := finite_successor_admissible a b A B ha hAB hab
  have hc := finite_successor_admissible b c B C hb hBC hbc
  have hd := finite_successor_admissible c d C D hc hCD hcd
  have hABle : A ≤ B := by simpa only [hAB] using source_width_le_next a A
  have hBCle : B ≤ C := by simpa only [hBC] using source_width_le_next b B
  have hCDle : C ≤ D := by simpa only [hCD] using source_width_le_next c C
  have hDPle : D ≤ P := by simpa only [hDP] using source_width_le_next d D
  have hB : 3 ≤ B := Nat.le_trans hA hABle
  have hC : 3 ≤ C := Nat.le_trans hB hBCle
  have hD : 3 ≤ D := Nat.le_trans hC hCDle
  have hP : 3 ≤ P := Nat.le_trans hD hDPle
  have ed := eighteen_zero_nine_predecessor_entry d D hd hD
    ((hdp 0 (by omega)).trans hp0)
    ((hdp 1 (by omega)).trans hp1)
    ((hdp 2 (by omega)).trans hp2)
  have ec := nine_zero_four_predecessor_entry c C hc hC
    ((hcd 0 (by omega)).trans ed.2.1)
    ((hcd 1 (by omega)).trans ed.2.2.1)
    ((hcd 2 (by omega)).trans ed.2.2.2.1)
  have eb := four_ten_one_predecessor_entry b B hb hB
    ((hbc 0 (by omega)).trans ec.2.1)
    ((hbc 1 (by omega)).trans ec.2.2.1)
    ((hbc 2 (by omega)).trans ec.2.2.2.1)
  have ea := two_five_zero_predecessor_entry a A ha hA
    ((hab 0 (by omega)).trans eb.2.1)
    ((hab 1 (by omega)).trans eb.2.2.1)
    ((hab 2 (by omega)).trans eb.2.2.2.1)
  have wAB : A = B := by
    simpa only [nextWidth, ea.1, if_true] using hAB
  have wBC : B = C := by
    simpa only [nextWidth, eb.1, if_true] using hBC
  have wCD : C = D := by
    simpa only [nextWidth, ec.1, if_true] using hCD
  have wDP : D = P := by
    simpa only [nextWidth, ed.1, if_true] using hDP
  exact ⟨ea, eb, ec, ed, wAB, wBC, wCD, wDP⟩

/-- The SAME predecessor of prefix18,0,9 cannot be a complete low row.
This blocks an earlier first-hit use of that row; it is not an orbit exclusion. -/
theorem eighteen_zero_nine_predecessor_not_low
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a)
    (he : EighteenZeroNineEntry a L) :
    ¬ (∀ i, i < L → a i ≤ 9) := by
  intro hlow
  obtain ⟨_, _, _, _, _, _, _, _, _, hcut⟩ := he
  have hzero := (DecimalCarry.small_digit_sums_give_palindrome
    L a (DecimalDigits.carry a) (DecimalDigits.output a)
    ha.2.2.2.1 hlow
    (fun i _ => DecimalDigits.column_equation a i) rfl).1
  exact Nat.zero_ne_one
    ((hzero (L-3) (Nat.sub_le L 3)).symm.trans hcut)

#print axioms eighteen_zero_nine_predecessor_entry
#print axioms four_ten_one_predecessor_entry
#print axioms two_five_zero_predecessor_entry
#print axioms four_predecessors_of_eighteen_zero_nine_are_nongrowth
#print axioms eighteen_zero_nine_predecessor_not_low

end P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent
