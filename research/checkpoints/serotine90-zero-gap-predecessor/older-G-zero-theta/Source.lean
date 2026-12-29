import P196.Actual196FourteenSourceNineReturnSlice05

/-! Source-only growing-parent ports for the remaining zero-theta E/F history.
Strict and equal inverse columns reuse the accepted Slice03/Slice05 APIs.
The plus-nine fifth boundary reduces to the existing Slice05 zero-nine boundary. -/
namespace P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem active_five (L i : Nat) (hL : 5 ≤ L) (hi : i ≤ 4) :
    i < L := by omega
private theorem reverse_shift (L i : Nat) (hL : 5 ≤ L) (hi : i ≤ 4)
    (hi0 : 1 ≤ i) : L-i+1 = L-(i-1) := by omega
private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem ten_to_nine_boundary (p a z : Nat)
    (hp : p ≤ 1) (hz : z ≤ 1)
    (hv : 10 = (a+p)%10+(1+9*p+z)%10) :
    (9*p+z)/10 = p ∧ 9 = (a+p)%10+(9*p+z)%10 := by
  have hm := Nat.mod_lt (a+p) (by decide : 0 < 10)
  rcases bit_cases p hp with rfl | rfl <;>
    rcases bit_cases z hz with rfl | rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega

private theorem boundary_next_zero (a z r : Nat) (hr : r ≤ 1)
    (he : a = 9+9*z) (hreverse : (a+r)/10 = z)
    (hz : z = 0) : r = 0 := by
  subst z
  simp only [Nat.mul_zero,Nat.add_zero] at he
  omega

private theorem growing_ten_fifth_boundary
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 5 ≤ L)
    (ho : carry q L = 1)
    (hprev : q 3 = 1+9*carry q (L-3))
    (hlow : carry q 4 = carry q (L-3))
    (hout : nextColumns q L 4 = 10) :
    q 4 = 9+9*carry q (L-4) ∧
    carry q 5 = carry q (L-4) ∧
    carry q (L-3) ≤ carry q (L-4) ∧
    (carry q (L-4) = 0 → carry q (L-5) = 0) := by
  have hDelay : extended q L (L-4) =
      (1+9*carry q (L-3)+carry q (L-4))%10 := by
    simpa only [Nat.reduceAdd,Nat.sub_sub,hprev] using
      folded_delay_update q L 3 (active_five L 3 hL (by decide)) ha.2.2.2.1
  have hEmit := folded_emission_overflow q L 4
    (active_five L 4 hL (by decide)) ho
  rw [hout,hlow,hDelay] at hEmit
  have hp := carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hz := carry_bounded q L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hr := carry_bounded q L ha.2.2.1 (L-5) (Nat.sub_le L 5)
  have hNormalized := ten_to_nine_boundary
    (carry q (L-3)) (q 4) (carry q (L-4)) hp hz hEmit
  have hReverse : (q 4+carry q (L-5))/10 = carry q (L-4) := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using
      (folded_carry_transition q L 4
        (active_five L 4 hL (by decide)) ha.2.2.2.1).2.symm
  have hBound := ha.2.2.1 4 (active_five L 4 hL (by decide))
  have hPorts := zero_nine_growing_terminal_source
    (carry q (L-3)) (carry q (L-4)) (q 4) (carry q (L-5))
    (Nat.lt_succ_of_le hp) (Nat.lt_succ_of_le hz)
    (Nat.lt_succ_of_le hBound) (Nat.lt_succ_of_le hr)
    hNormalized.1 hNormalized.2 hReverse
  have hLowNext : carry q 5 = carry q (L-4) := by
    change (q 4+carry q 4)/10 = carry q (L-4)
    rw [hlow]
    exact hPorts.2.1
  exact ⟨hPorts.1,hLowNext,hPorts.2.2,
    boundary_next_zero _ _ _ hr hPorts.1 hReverse⟩

def SixNineZeroThetaGrowingPorts (q : Nat → Nat) (L epsilon : Nat) : Prop :=
  q 0 = 15 ∧ carry q 1 = 1 ∧
  q 1 = 3+9*carry q (L-1) ∧ carry q 2 = carry q (L-1) ∧
  ((epsilon = 0 ∧
    q 2 = 9*carry q (L-2) ∧ carry q 3 = carry q (L-2) ∧
    carry q (L-2) ≤ carry q (L-1) ∧
    q 3 = 1+9*carry q (L-3) ∧ carry q 4 = carry q (L-3) ∧
    q 4 = 9+9*carry q (L-4) ∧ carry q 5 = carry q (L-4) ∧
    carry q (L-3) ≤ carry q (L-4) ∧
    (carry q (L-4) = 0 → carry q (L-5) = 0)) ∨
   (epsilon = 1 ∧
    q 2 = 4+9*carry q (L-2) ∧ carry q 3 = carry q (L-2) ∧
    q 3 = 7+9*carry q (L-3) ∧ carry q 4 = carry q (L-3) ∧
    q 4 = 2+9*carry q (L-4) ∧ carry q 5 = carry q (L-4)))

theorem growing_six_nine_zero_theta_ports
    (q : Nat → Nat) (L epsilon : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L) (hEpsilon : epsilon ≤ 1)
    (ho : carry q L = 1)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 3+4*epsilon)
    (h3 : nextColumns q L 3 = 1+10*epsilon)
    (h4 : nextColumns q L 4 = 10-epsilon) :
    SixNineZeroThetaGrowingPorts q L epsilon := by
  have hpref : wordPrefix (nextColumns q L) 4 =
      [6,9,3+4*epsilon,1+10*epsilon] := by
    rw [prefix_four,h0,h1,h2,h3]
  obtain ⟨hhead,_hTail⟩ := growing_four_frame
    6 9 (3+4*epsilon) (1+10*epsilon)
    (by decide) (by decide) q L ha
    (Nat.le_trans (by decide : 4 ≤ 5) hL) ho hpref
  change q 0 = 15 at hhead
  have hl1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hhead]
  have hu1 : carry q (L-1+1) = 1 := by
    simpa only [reverse_shift L 1 hL (by decide) (by decide),
      Nat.reduceSub,Nat.sub_zero] using ho
  have hsecond := growing_actual_interior_balance q L 1 6 3 1 ha
    (by decide) (active_five L 1 hL (by decide)) ho
    (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.mul_one,Nat.reduceAdd] using hhead)
    hl1 hu1 h1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hu2 : carry q (L-2+1) = carry q (L-1) := by
    rw [reverse_shift L 2 hL (by decide) (by decide)]
  have hu3 : carry q (L-3+1) = carry q (L-2) := by
    rw [reverse_shift L 3 hL (by decide) (by decide)]
  have hu4 : carry q (L-4+1) = carry q (L-3) := by
    rw [reverse_shift L 4 hL (by decide) (by decide)]
  refine ⟨hhead,hl1,hsecond.1,hsecond.2,?_⟩
  rcases bit_cases epsilon hEpsilon with rfl | rfl
  · simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero] at h2 h3 h4
    have hthird := growing_actual_equal_balance q L 2 3
      (carry q (L-1)) ha (by decide) (active_five L 2 hL (by decide)) ho
      (Nat.lt_succ_of_le hb1) hsecond.1 hsecond.2 hu2 h2
    have hfourth := growing_actual_interior_balance q L 3 0 1
      (carry q (L-2)) ha (by decide) (active_five L 3 hL (by decide)) ho
      (by decide) (by decide) (Nat.lt_succ_of_le hb2)
      (by simpa only [Nat.reduceSub,Nat.zero_add] using hthird.1)
      hthird.2.1 hu3 h3
    have hfifth := growing_ten_fifth_boundary q L ha hL ho
      hfourth.1 hfourth.2 h4
    exact Or.inl ⟨rfl,hthird.1,hthird.2.1,hthird.2.2,
      hfourth.1,hfourth.2,hfifth.1,hfifth.2.1,
      hfifth.2.2.1,hfifth.2.2.2⟩
  · simp only [Nat.mul_one,Nat.reduceAdd,Nat.reduceSub] at h2 h3 h4
    have hthird := growing_actual_interior_balance q L 2 3 4
      (carry q (L-1)) ha (by decide) (active_five L 2 hL (by decide)) ho
      (by decide) (by decide) (Nat.lt_succ_of_le hb1)
      hsecond.1 hsecond.2 hu2 h2
    have hfourth := growing_actual_interior_balance q L 3 4 7
      (carry q (L-2)) ha (by decide) (active_five L 3 hL (by decide)) ho
      (by decide) (by decide) (Nat.lt_succ_of_le hb2)
      hthird.1 hthird.2 hu3 h3
    have hfifth := growing_actual_interior_balance q L 4 7 2
      (carry q (L-3)) ha (by decide) (active_five L 4 hL (by decide)) ho
      (by decide) (by decide) (Nat.lt_succ_of_le hb3)
      hfourth.1 hfourth.2 hu4 h4
    exact Or.inr ⟨rfl,hthird.1,hthird.2,hfourth.1,hfourth.2,
      hfifth.1,hfifth.2⟩

#print axioms growing_six_nine_zero_theta_ports
end P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
