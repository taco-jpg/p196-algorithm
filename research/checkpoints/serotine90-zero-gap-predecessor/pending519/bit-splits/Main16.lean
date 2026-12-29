import P196.Actual196FourteenSourceNineReturnSlice03

/-! Source-only physical fourth bound for a growing [6,9,7] output.
Both strict interior inversions are existing public suppliers. -/
namespace P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem active_four (L i : Nat) (hL : 4 ≤ L) (hi : i ≤ 3) :
    i < L := by omega
private theorem first_shift (L : Nat) (hL : 4 ≤ L) : L-1+1 = L := by omega
private theorem second_shift (L : Nat) (hL : 4 ≤ L) : L-2+1 = L-1 := by omega
private theorem delayed_le_five (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    (4+9*b+c)%10 ≤ 5 := by
  by_cases hb0 : b = 0
  · subst b
    omega
  · have hb1 : b = 1 := by omega
    subst b
    omega
private theorem emitted_le_fourteen (v x y : Nat)
    (hv : v = x+y) (hx : x < 10) (hy : y ≤ 5) : v ≤ 14 := by omega

theorem growing_six_nine_seven_fourth_le_fourteen
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (ho : carry q L = 1)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 7) :
    nextColumns q L 3 ≤ 14 := by
  have hpref : wordPrefix (nextColumns q L) 4 =
      [6,9,7,nextColumns q L 3] := by
    rw [prefix_four,h0,h1,h2]
  obtain ⟨hhead,_hTail⟩ := growing_four_frame
    6 9 7 (nextColumns q L 3) (by decide) (by decide) q L ha hL ho hpref
  change q 0 = 15 at hhead
  have hl1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hhead]
  have hu1 : carry q (L-1+1) = 1 := by
    rw [first_shift L hL]
    exact ho
  have hsecond := growing_actual_interior_balance q L 1 6 3 1 ha
    (by decide) (active_four L 1 hL (by decide)) ho
    (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.mul_one,Nat.reduceAdd] using hhead)
    hl1 hu1 h1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hu2 : carry q (L-2+1) = carry q (L-1) := by
    rw [second_shift L hL]
  have hthird := growing_actual_interior_balance q L 2 3 4
    (carry q (L-1)) ha (by decide) (active_four L 2 hL (by decide)) ho
    (by decide) (by decide) (Nat.lt_succ_of_le hb1)
    hsecond.1 hsecond.2 hu2 h2
  have hDelay : extended q L (L-3) =
      (4+9*carry q (L-2)+carry q (L-3))%10 := by
    simpa only [Nat.reduceAdd,Nat.sub_sub,hthird.1] using
      folded_delay_update q L 2 (active_four L 2 hL (by decide)) ha.2.2.2.1
  have hEmit := folded_emission_overflow q L 3 (active_four L 3 hL (by decide)) ho
  rw [hDelay] at hEmit
  have hLow := Nat.mod_lt (q 3+carry q 3) (by decide : 0 < 10)
  have hDelayed := delayed_le_five
    (carry q (L-2)) (carry q (L-3))
    (carry_bounded q L ha.2.2.1 (L-2) (Nat.sub_le L 2))
    (carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3))
  exact emitted_le_fourteen _ _ _ hEmit hLow hDelayed

#print axioms growing_six_nine_seven_fourth_le_fourteen
end P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth
