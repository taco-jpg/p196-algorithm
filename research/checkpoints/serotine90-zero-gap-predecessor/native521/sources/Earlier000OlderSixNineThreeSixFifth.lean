import P196.Actual196FourteenSourceNineReturnSlice05

/-! Source-only physical fifth bound for a growing [6,9,3,6] output.
The equal interior column reuses the accepted Slice05 public wrapper. -/
namespace P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem active_five (L i : Nat) (hL : 5 ≤ L) (hi : i ≤ 4) :
    i < L := by omega
private theorem reverse_shift (L i : Nat) (hL : 5 ≤ L) (hi : i ≤ 3)
    (hi0 : 1 ≤ i) : L-i+1 = L-(i-1) := by omega
private theorem delayed_ge_five (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    5 ≤ (6+9*b+c)%10 := by
  by_cases hb0 : b = 0
  · subst b
    omega
  · have hb1 : b = 1 := by omega
    subst b
    omega
private theorem emitted_ge_five (v x y : Nat)
    (hv : v = x+y) (hy : 5 ≤ y) : 5 ≤ v := by omega

theorem growing_six_nine_three_six_fifth_ge_five
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (ho : carry q L = 1)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 3)
    (h3 : nextColumns q L 3 = 6) :
    5 ≤ nextColumns q L 4 := by
  have hpref : wordPrefix (nextColumns q L) 4 = [6,9,3,6] := by
    rw [prefix_four,h0,h1,h2,h3]
  obtain ⟨hhead,_hTail⟩ := growing_four_frame
    6 9 3 6 (by decide) (by decide) q L ha
    (Nat.le_trans (by decide : 4 ≤ 5) hL) ho hpref
  change q 0 = 15 at hhead
  have hl1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hhead]
  have hu1 : carry q (L-1+1) = 1 := by
    simpa only [reverse_shift L 1 hL (by decide) (by decide),Nat.reduceSub,Nat.sub_zero]
      using ho
  have hsecond := growing_actual_interior_balance q L 1 6 3 1 ha
    (by decide) (active_five L 1 hL (by decide)) ho
    (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.mul_one,Nat.reduceAdd] using hhead)
    hl1 hu1 h1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hu2 : carry q (L-2+1) = carry q (L-1) := by
    rw [reverse_shift L 2 hL (by decide) (by decide)]
  have hthird := growing_actual_equal_balance q L 2 3
    (carry q (L-1)) ha (by decide) (active_five L 2 hL (by decide)) ho
    (Nat.lt_succ_of_le hb1) hsecond.1 hsecond.2 hu2 h2
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hu3 : carry q (L-3+1) = carry q (L-2) := by
    rw [reverse_shift L 3 hL (by decide) (by decide)]
  have hfourth := growing_actual_interior_balance q L 3 0 6
    (carry q (L-2)) ha (by decide) (active_five L 3 hL (by decide)) ho
    (by decide) (by decide) (Nat.lt_succ_of_le hb2)
    (by simpa only [Nat.reduceSub,Nat.zero_add] using hthird.1)
    hthird.2.1 hu3 h3
  have hDelay : extended q L (L-4) =
      (6+9*carry q (L-3)+carry q (L-4))%10 := by
    simpa only [Nat.reduceAdd,Nat.sub_sub,hfourth.1] using
      folded_delay_update q L 3 (active_five L 3 hL (by decide)) ha.2.2.2.1
  have hEmit := folded_emission_overflow q L 4 (active_five L 4 hL (by decide)) ho
  rw [hDelay] at hEmit
  have hDelayed := delayed_ge_five
    (carry q (L-3)) (carry q (L-4))
    (carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3))
    (carry_bounded q L ha.2.2.1 (L-4) (Nat.sub_le L 4))
  exact emitted_ge_five _ _ _ hEmit hDelayed

#print axioms growing_six_nine_three_six_fifth_ge_five
end P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth
