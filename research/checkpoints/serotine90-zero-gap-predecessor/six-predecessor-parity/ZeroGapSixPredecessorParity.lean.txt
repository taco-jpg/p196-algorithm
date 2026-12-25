import P196.Foundations.LychrelDigitSums

/-! A SAME-source parity restriction for the seven-column six window.
All carry cuts are actual cuts of the supplied finite rows.
Excluded research source: native verification pending. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def SixPredecessorParity (a : Nat → Nat) (j B E : Nat) : Prop :=
  carry a (j+6) = 1 ∧
  (a (j+6) = 2 ∨ a (j+6) = 12) ∧
  (carry a j+B+E)%2 = 1 ∧
  (carry a j = 0 → B+E = 1) ∧
  (carry a j = 1 → B = E)

private theorem nonnine_equal_quotients (x l z : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hz : z ≤ 1)
    (hne : (x+l)%10+(x+z)%10 ≠ 9) :
    (x+l)/10 = (x+z)/10 := by omega

private theorem emission_parity (x l z Y : Nat)
    (he : Y = (x+l)%10+(x+z)%10) :
    (l+z)%2 = Y%2 := by omega

private theorem centre_six (x c : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1)
    (heven : x%2 = 0)
    (he : 2*((x+c)%10) = 6) :
    c = 1 ∧ (x = 2 ∨ x = 12) := by omega

private theorem three_parity_links (l m n B E : Nat)
    (hl : l ≤ 1) (hm : m ≤ 1) (hn : n ≤ 1)
    (hB : B ≤ 1) (hE : E ≤ 1)
    (h0 : (l+m)%2 = 0)
    (h2 : (m+n)%2 = (4+9*B)%2)
    (h4 : (n+1)%2 = (8+9*E)%2) :
    (l+B+E)%2 = 1 ∧
    (l = 0 → B+E = 1) ∧
    (l = 1 → B = E) := by
  have hml : m = l := by omega
  have hmain : (l+B+E)%2 = 1 := by omega
  refine ⟨hmain, ?_, ?_⟩
  · intro hl0
    omega
  · intro hl1
    omega

private theorem small_offset_ne_nine (d r : Nat)
    (hd0 : 0 < d) (hd9 : d < 9) :
    d+9*r ≠ 9 := by omega

/-- The next emitted non-nine identifies the reflected inlet of the current
column with the SAME source's low carry two positions later. -/
private theorem actual_two_step_parity
    (a : Nat → Nat) (L i : Nat)
    (ha : Admissible L a) (hc : carry a L = 0)
    (hi : i+1 < L) (hne : nextColumns a L (i+1) ≠ 9) :
    (carry a i+carry a (i+2))%2 = nextColumns a L i%2 := by
  have cb := carry_bounded a L ha.2.2.1
  have hemNext := folded_emission_no_overflow a L (i+1) hi ha.2.2.2.1 hc
  have hn : (a (i+1)+carry a (i+1))%10+
      (a (i+1)+carry a (L-1-(i+1)))%10 ≠ 9 := by
    intro he
    exact hne (hemNext.trans he)
  have hq := nonnine_equal_quotients (a (i+1)) (carry a (i+1))
    (carry a (L-1-(i+1))) (ha.2.2.1 _ hi)
    (cb _ (Nat.le_of_lt hi))
    (cb _ (Nat.le_trans (Nat.sub_le (L-1) (i+1)) (Nat.sub_le L 1))) hn
  have ht := folded_carry_transition a L (i+1) hi ha.2.2.2.1
  have hix : L-(i+1) = L-1-i := by omega
  have hreset : carry a (i+2) = carry a (L-1-i) := by
    have h := ht.1.trans (hq.trans ht.2.symm)
    simpa only [Nat.add_assoc, hix] using h
  have hem := folded_emission_no_overflow a L i (by omega) ha.2.2.2.1 hc
  have hp := emission_parity (a i) (carry a i) (carry a (L-1-i))
    (nextColumns a L i) hem
  simpa only [← hreset] using hp

/-- Sparse actual outputs and the three intervening non-nine guards force
a parity relation on the SAME predecessor's low carry and the two selector bits. -/
theorem six_window_nongrowth_predecessor_carry_parity
    (a : Nat → Nat) (L j B E : Nat)
    (ha : Admissible L a) (hL : L = 2*j+13)
    (hc : carry a L = 0) (hB : B ≤ 1) (hE : E ≤ 1)
    (h0 : nextColumns a L j = 14)
    (h1 : nextColumns a L (j+1) ≠ 9)
    (h2 : nextColumns a L (j+2) = 4+9*B)
    (h3 : nextColumns a L (j+3) ≠ 9)
    (h4 : nextColumns a L (j+4) = 8+9*E)
    (h5 : nextColumns a L (j+5) ≠ 9)
    (h6 : nextColumns a L (j+6) = 6) :
    SixPredecessorParity a j B E := by
  have cb := carry_bounded a L ha.2.2.1
  have hwidth : L = 2*(j+6)+1 := by omega
  have hmidLt : j+6 < L := by omega
  have hmid : j+6 = L-1-(j+6) := by omega
  have hmidEven := ha.2.2.2.2 (j+6) hmidLt hmid
  have hcMid : carry a (2*(j+6)+1) = 0 := by
    simpa only [← hwidth] using hc
  have hmidOutput :
      nextColumns a L (j+6) = 2*((a (j+6)+carry a (j+6))%10) := by
    simpa only [← hwidth] using odd_center_no_overflow a (j+6) hcMid
  obtain ⟨hcl, hcv⟩ := centre_six (a (j+6)) (carry a (j+6))
    (ha.2.2.1 _ hmidLt) (cb _ (Nat.le_of_lt hmidLt))
    hmidEven (hmidOutput.symm.trans h6)
  have hp0 : (carry a j+carry a (j+2))%2 = 0 := by
    simpa only [h0] using
      actual_two_step_parity a L j ha hc (by omega) h1
  have hp2 : (carry a (j+2)+carry a (j+4))%2 = (4+9*B)%2 := by
    have h := actual_two_step_parity a L (j+2) ha hc (by omega)
      (by simpa only [Nat.add_assoc] using h3)
    simpa only [Nat.add_assoc, h2] using h
  have hp4 : (carry a (j+4)+1)%2 = (8+9*E)%2 := by
    have h := actual_two_step_parity a L (j+4) ha hc (by omega)
      (by simpa only [Nat.add_assoc] using h5)
    simpa only [Nat.add_assoc, h4, hcl] using h
  obtain ⟨hpar, hzero, hone⟩ := three_parity_links
    (carry a j) (carry a (j+2)) (carry a (j+4)) B E
    (cb _ (by omega)) (cb _ (by omega)) (cb _ (by omega))
    hB hE hp0 hp2 hp4
  exact ⟨hcl, hcv, hpar, hzero, hone⟩

/-- The full successor equality supplies admissibility and literal selector
carries of p. Every conclusion concerns the SAME supplied a,p,L,j. -/
theorem physical_six_predecessor_port_parity
    (a p : Nat → Nat) (L j : Nat)
    (ha : Admissible L a) (hL : L = 2*j+13)
    (hc : carry a L = 0)
    (hnext : ∀ i, i < L → nextColumns a L i = p i)
    (h0 : p j = 14)
    (h1 : p (j+1) = 3+9*carry p (j+2))
    (h2 : p (j+2) = 4+9*carry p (j+3))
    (h3 : p (j+3) = 1+9*carry p (j+4))
    (h4 : p (j+4) = 8+9*carry p (j+5))
    (h5 : p (j+5) = 5+9*carry p (j+6))
    (h6 : p (j+6) = 6) :
    Admissible L p ∧
    SixPredecessorParity a j (carry p (j+3)) (carry p (j+5)) := by
  have haNext : Admissible L (nextColumns a L) := by
    simpa only [nextWidth, hc, if_true] using
      NormalizationBridge.admissible_next a L ha
  have hp := NormalizationBridge.admissible_congr L
    (nextColumns a L) p haNext hnext
  have cb := carry_bounded p L hp.2.2.1
  have hn1 : nextColumns a L (j+1) ≠ 9 := by
    rw [hnext (j+1) (by omega), h1]
    exact small_offset_ne_nine 3 (carry p (j+2)) (by decide) (by decide)
  have hn3 : nextColumns a L (j+3) ≠ 9 := by
    rw [hnext (j+3) (by omega), h3]
    exact small_offset_ne_nine 1 (carry p (j+4)) (by decide) (by decide)
  have hn5 : nextColumns a L (j+5) ≠ 9 := by
    rw [hnext (j+5) (by omega), h5]
    exact small_offset_ne_nine 5 (carry p (j+6)) (by decide) (by decide)
  have hpar := six_window_nongrowth_predecessor_carry_parity
    a L j (carry p (j+3)) (carry p (j+5)) ha hL hc
    (cb _ (by omega)) (cb _ (by omega))
    ((hnext j (by omega)).trans h0) hn1
    ((hnext (j+2) (by omega)).trans h2) hn3
    ((hnext (j+4) (by omega)).trans h4) hn5
    ((hnext (j+6) (by omega)).trans h6)
  exact ⟨hp, hpar⟩

#print axioms six_window_nongrowth_predecessor_carry_parity
#print axioms physical_six_predecessor_port_parity

end P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity
