import P196.Actual196FourteenSourceNineReturnSlice01
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Source-only exact physical inverse for the older E prefix.
The output18 column reuses the accepted public even inverse. -/
namespace P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem active_four (L i : Nat) (hL : 4 ≤ L) (hi : i ≤ 3) :
    i < L := by omega
private theorem head_twelve (x : Nat) (hx : x = 12) : 10 < x := by omega
private theorem third_arithmetic (epsilon : Nat) (he : epsilon ≤ 1) :
    1 ≤ 6+9*epsilon ∧ 6+9*epsilon ≤ 17 ∧ 6+9*epsilon ≠ 9 ∧
      (6+9*epsilon)/2 = 3+4*epsilon ∧ (6+9*epsilon)%2 = epsilon := by omega
private theorem fourth_arithmetic (theta : Nat) (ht : theta ≤ 1) :
    1 ≤ 3+9*theta ∧ 3+9*theta ≤ 17 ∧ 3+9*theta ≠ 9 ∧
      (3+9*theta)/2 = 1+5*theta ∧ (3+9*theta)%2 = 1-theta := by omega

theorem twelve_eighteen_six_fourth_inverse
    (q : Nat → Nat) (L epsilon theta : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hepsilon : epsilon ≤ 1) (htheta : theta ≤ 1)
    (h0 : nextColumns q L 0 = 12)
    (h1 : nextColumns q L 1 = 18)
    (h2 : nextColumns q L 2 = 6+9*epsilon)
    (h3 : nextColumns q L 3 = 3+9*theta) :
    carry q L = 0 ∧ nextWidth q L = L ∧
      q 0 = 6 ∧ q 1 = 9 ∧ q 2 = 3+4*epsilon ∧
      q 3 = 1+5*theta+10*epsilon ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q 4 = epsilon ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧
      carry q (L-3) = epsilon ∧ carry q (L-4) = 1-theta := by
  have hc := forward_head_gt_ten_nongrowing q L ha (head_twelve _ h0)
  have hfirst := DecimalPrefixObstruction.even_no_overflow_inverse q L 0 6
    ha ha.1 hc rfl (by simpa only [Nat.sub_zero] using hc) h0
  have hb1 : carry q (L-1) = 0 := by
    simpa only [Nat.sub_zero] using hfirst.2.2
  have hsecond := DecimalPrefixObstruction.even_no_overflow_inverse q L 1 9
    ha (active_four L 1 hL (by decide)) hc hfirst.2.1 hb1 h1
  have hb2 : carry q (L-2) = 0 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hsecond.2.2
  have ht2 := folded_carry_transition q L 2 (active_four L 2 hL (by decide))
    ha.2.2.2.1
  have hem2 := folded_emission_no_overflow q L 2
    (active_four L 2 hL (by decide)) ha.2.2.2.1 hc
  have hy2 : SevenColumn.carry (q 2) (carry q (L-3)) = 0 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd,hb2,SevenColumn.carry] using ht2.2.symm
  have hv2 : 6+9*epsilon =
      SevenColumn.lowDigit (q 2) 0 + SevenColumn.lowDigit (q 2) (carry q (L-3)) := by
    simpa only [h2,hsecond.2.1,Nat.sub_sub,Nat.reduceAdd,SevenColumn.lowDigit] using hem2
  have heval2 := third_arithmetic epsilon hepsilon
  have hcell2 := nongrowing_inverse_unique (6+9*epsilon) (q 2) 0 0
    (carry q (L-3)) heval2.1 heval2.2.1 heval2.2.2.1
    (Nat.lt_succ_of_le (ha.2.2.1 2 (active_four L 2 hL (by decide))))
    (by decide)
    (Nat.lt_succ_of_le (carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)))
    hy2 hv2
  have hq2 : q 2 = 3+4*epsilon := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,heval2.2.2.2.1] using hcell2.1
  have hb3 : carry q (L-3) = epsilon := by
    simpa only [Nat.sub_zero,heval2.2.2.2.2] using hcell2.2.1
  have hl3 : carry q 3 = 0 := by
    change SevenColumn.carry (q 2) (carry q 2) = 0
    rw [hsecond.2.1]
    exact hcell2.2.2
  have ht3 := folded_carry_transition q L 3 (active_four L 3 hL (by decide))
    ha.2.2.2.1
  have hem3 := folded_emission_no_overflow q L 3
    (active_four L 3 hL (by decide)) ha.2.2.2.1 hc
  have hy3 : SevenColumn.carry (q 3) (carry q (L-4)) = epsilon := by
    simpa only [Nat.sub_sub,Nat.reduceAdd,hb3,SevenColumn.carry] using ht3.2.symm
  have hv3 : 3+9*theta =
      SevenColumn.lowDigit (q 3) 0 + SevenColumn.lowDigit (q 3) (carry q (L-4)) := by
    simpa only [h3,hl3,Nat.sub_sub,Nat.reduceAdd,SevenColumn.lowDigit] using hem3
  have heval3 := fourth_arithmetic theta htheta
  have hcell3 := nongrowing_inverse_unique (3+9*theta) (q 3) 0 epsilon
    (carry q (L-4)) heval3.1 heval3.2.1 heval3.2.2.1
    (Nat.lt_succ_of_le (ha.2.2.1 3 (active_four L 3 hL (by decide))))
    (by decide)
    (Nat.lt_succ_of_le (carry_bounded q L ha.2.2.1 (L-4) (Nat.sub_le L 4)))
    hy3 hv3
  have hq3 : q 3 = 1+5*theta+10*epsilon := by
    simpa only [Nat.sub_zero,heval3.2.2.2.1,Nat.add_comm] using hcell3.1
  have hb4 : carry q (L-4) = 1-theta := by
    simpa only [Nat.sub_zero,heval3.2.2.2.2] using hcell3.2.1
  have hl4 : carry q 4 = epsilon := by
    change SevenColumn.carry (q 3) (carry q 3) = epsilon
    rw [hl3]
    exact hcell3.2.2
  have hWidth : nextWidth q L = L := by
    simp only [nextWidth,hc,if_pos]
  exact ⟨hc,hWidth,hfirst.1,hsecond.1,hq2,hq3,
    hfirst.2.1,hsecond.2.1,hl3,hl4,hb1,hb2,hb3,hb4⟩

#print axioms twelve_eighteen_six_fourth_inverse
end P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw
