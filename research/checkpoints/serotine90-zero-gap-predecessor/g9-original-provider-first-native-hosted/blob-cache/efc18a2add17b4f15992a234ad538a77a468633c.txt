import P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
import P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates

/-! SOURCE_ONLY_UNCOMPILED.
The original terminal100 G3=9 branch cannot have G4<=3 using only D2<=9.
The SAME original U3=13 output9 exit then has U4=7 or8.
No D3/D4 or palindrome hypothesis is used. -/
namespace P196.Direct196Nongrowth.Earlier000NineFollowingFourth
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem terminal_nine_zero_reverse_ports
    (y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hLow : (terminalFourthValues 9 0 y z).1 ≤ 9) :
    y = 1 ∧ z = 1 := by
  rcases bit_cases y hy with rfl | rfl
  all_goals rcases bit_cases z hz with rfl | rfl
  all_goals simp_all [terminalFourthValues]

private theorem fifth_indices (N : Nat) (hN : 5 ≤ N) :
    4 < N ∧ 3 < N ∧ 4 < N + 1 ∧
    N + 1 - 4 = N - 3 ∧ N + 1 - 1 - 4 = N - 4 := by omega

private theorem small_reverse_zero (a x : Nat) (ha : a ≤ 3) (hx : x ≤ 1) :
    (a + x) / 10 = 0 := by omega

private theorem four_lower_of_not_small (a : Nat) (h : ¬ a ≤ 3) :
    4 ≤ a := by omega

private theorem small_growing_nine_flat_impossible
    (a e b low x y : Nat)
    (ha : a ≤ 3) (hLow : low ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = (a + 1) % 10 + 9)
    (hB : b = (e + low) % 10 + (e + x) % 10)
    (hBack : 1 = (b + y) / 10) : False := by
  have hAM : (a + 1) % 10 = a + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hAM] at hE
  have hLowQ : (e + low) / 10 = 1 := by omega
  have hXQ : (e + x) / 10 = 1 := by omega
  have hLowM := Nat.mod_add_div (e + low) 10
  have hXM := Nat.mod_add_div (e + x) 10
  rw [hLowQ] at hLowM
  rw [hXQ] at hXM
  omega

/-- Retain the existing complete coordinate map and append the next-column
bound on the SAME G row, using only its original low second terminal column. -/
theorem physical_terminal_nine_next_ge_four
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    TerminalFourthMap g N ∧ 4 ≤ g 4 := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let rawD := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using
      admissible_next e (N + 1) he
  have hMap := physical_terminal100_ten_nine_nine_fourth_map
    g N hg (Nat.le_trans (by decide : 4 ≤ 5) hN) hg0 hg1 hg2 hcG hcE hcB
  refine ⟨hMap, ?_⟩
  by_cases hSmall : g 4 ≤ 3
  · obtain ⟨h4N, h3N, h4Next, hNextBack, hNextInner⟩ := fifth_indices N hN
    have hGNextBit := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
    have hGBack4 : carry g (N - 4) = 0 := by
      have hQ := small_reverse_zero (g 4) (carry g (N - 5)) hSmall hGNextBit
      simpa only [Nat.sub_sub, Nat.reduceAdd, hQ] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    have hPair : terminalFourthValues (g 3) (carry g (N - 4))
        (carry e (N - 3)) (carry b (N - 3)) = (rawD 2, rawD 3) := hMap.2
    have hFirst := congrArg (fun p : Nat × Nat => p.1) hPair
    have hLowMap : (terminalFourthValues (g 3) (carry g (N - 4))
        (carry e (N - 3)) (carry b (N - 3))).1 ≤ 9 :=
      Nat.le_trans (Nat.le_of_eq hFirst) hD2
    have hLowScalar : (terminalFourthValues 9 0
        (carry e (N - 3)) (carry b (N - 3))).1 ≤ 9 := by
      simpa only [hg3, hGBack4] using hLowMap
    have hPorts := terminal_nine_zero_reverse_ports
      (carry e (N - 3)) (carry b (N - 3))
      (carry_bounded e (N + 1) he.2.2.1 (N - 3)
        (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N)))
      (carry_bounded b (N + 1) hb.2.2.1 (N - 3)
        (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))) hLowScalar
    have hGLow1 : carry g 1 = 1 := by
      change (g 0 + 0) / 10 = 1
      rw [hg0]
    have hGLow2 : carry g 2 = 1 := by rw [carry, hGLow1, hg1]
    have hGLow3 : carry g 3 = 1 := by rw [carry, hGLow2, hg2]
    have hGLow4 : carry g 4 = 1 := by rw [carry, hGLow3, hg3]
    have hDelay : extended g N (N - 4) = 9 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hg3, hGBack4,
        Nat.add_zero, Nat.reduceMod] using
        folded_delay_update g N 3 h3N hg.2.2.2.1
    have hE4 : e 4 = (g 4 + 1) % 10 + 9 := by
      simpa only [hGLow4, hDelay] using
        folded_emission_overflow g N 4 h4N hcG
    have hB4 : b 4 =
        (e 4 + carry e 4) % 10 + (e 4 + carry e (N - 4)) % 10 := by
      simpa only [hNextInner] using
        folded_emission_no_overflow e (N + 1) 4 h4Next he.2.2.2.1 hEFlat
    have hBReverse : 1 = (b 4 + carry b (N - 4)) / 10 := by
      simpa only [hNextBack, hNextInner, hPorts.2] using
        (folded_carry_transition b (N + 1) 4 h4Next hb.2.2.2.1).2
    have hFalse := small_growing_nine_flat_impossible (g 4) (e 4) (b 4)
      (carry e 4) (carry e (N - 4)) (carry b (N - 4)) hSmall
      (carry_bounded e (N + 1) he.2.2.1 4 (Nat.le_of_lt h4Next))
      (carry_bounded e (N + 1) he.2.2.1 (N - 4)
        (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
      (carry_bounded b (N + 1) hb.2.2.1 (N - 4)
        (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
      hE4 hB4 hBReverse
    exact False.elim hFalse
  · exact four_lower_of_not_small (g 4) hSmall

/-- The original low101/reverse011 fifth state and output at least4
leave exactly the two U coefficients7 and8. -/
theorem thirteen_nine_next_range
    (a b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU : 0 = (a + x) / 10)
    (hV : 1 = (b + y) / 10)
    (hR : 1 = (c + z) / 10)
    (hUV : b = (a + 1) % 10 + (a + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : g = (c + 1) % 10 + (c + z) % 10)
    (hG : 4 ≤ g) :
    a = 7 ∨ a = 8 := by
  have hAUpper : a ≤ 9 := by omega
  have hAXM : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
  have hBMod1 := Nat.mod_lt (a + 1) (by decide : 0 < 10)
  have hBMod2 := Nat.mod_lt (a + x) (by decide : 0 < 10)
  have hBUpper : b ≤ 18 := by omega
  have hBLower : 9 ≤ b := by omega
  have hCMod1 := Nat.mod_lt b (by decide : 0 < 10)
  have hCMod2 := Nat.mod_lt (b + y) (by decide : 0 < 10)
  have hCUpper : c ≤ 18 := by omega
  have hCLower : 9 ≤ c := by omega
  have hCQ : (c + 1) / 10 = 1 := by omega
  have hCM := Nat.mod_add_div (c + 1) 10
  have hCZ := Nat.mod_add_div (c + z) 10
  rw [hCQ] at hCM
  rw [← hR] at hCZ
  have hGBalance : g + 20 = 2 * c + 1 + z := by omega
  have hC11 : 11 ≤ c := by omega
  have hB15 : 15 ≤ b := by
    by_cases hB9 : b = 9
    · have hY : y = 1 := by omega
      have hC9 : c = 9 := by
        simpa only [hB9, hY, Nat.reduceAdd, Nat.reduceMod] using hVR
      omega
    · have hBQ : b / 10 = 1 := by omega
      have hBM := Nat.mod_add_div b 10
      have hBY := Nat.mod_add_div (b + y) 10
      rw [hBQ] at hBM
      rw [← hV] at hBY
      omega
  have hA8 : a ≤ 8 := by
    by_cases hA9 : a = 9
    · have hX : x = 0 := by omega
      have hB9 : b = 9 := by
        simpa only [hA9, hX, Nat.reduceAdd, Nat.reduceMod] using hUV
      omega
    · omega
  have hAM : (a + 1) % 10 = a + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hAM, hAXM] at hUV
  omega

private theorem thirteen_exit_ports
    (a b c lu lv lr x y z : Nat)
    (h : OutputNineExitPorts a b c lu lv lr x y z) (ha : a = 13) :
    lu = 1 ∧ lv = 0 ∧ lr = 1 ∧ x = 0 ∧ y = 1 ∧ z = 1 := by
  rcases h with h12 | h13 | h14
  · have hA := h12.1
    omega
  · exact ⟨h13.2.2.2.1, h13.2.2.2.2.1, h13.2.2.2.2.2.1,
      h13.2.2.2.2.2.2.1, h13.2.2.2.2.2.2.2.1, h13.2.2.2.2.2.2.2.2⟩
  · have hA := h14.1
    omega

theorem physical_thirteen_nine_next_range
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L 3) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : 4 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4) :
    u 4 = 7 ∨ u 4 = 8 := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  obtain ⟨h4L, h3L, _h4Next, _hNextBack, _hNextInner⟩ := fifth_indices L hL
  have hExit : u 3 ≠ 9 := by
    intro h9
    exact (by decide : (13 : Nat) ≠ 9) (hU3.symm.trans h9)
  have hExisting := neutral_flat_output_nine_exit
    u L 3 hu h3L hcU hcV hcR hState hExit hG3
  have hPorts : OutputNineExitPorts (u 3) (v 3) (r 3)
      (carry u 4) (carry v 4) (carry r 4)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    hExisting.2.2
  obtain ⟨hULow4, hVLow4, hRLow4, hUBack4, hVBack4, hRBack4⟩ :=
    thirteen_exit_ports (u 3) (v 3) (r 3)
      (carry u 4) (carry v 4) (carry r 4)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts hU3
  have hUReverse : 0 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUBack4] using
      (folded_carry_transition u L 4 h4L hu.2.2.2.1).2
  have hVReverse : 1 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack4] using
      (folded_carry_transition v L 4 h4L hv.2.2.2.1).2
  have hRReverse : 1 = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack4] using
      (folded_carry_transition r L 4 h4L hr.2.2.2.1).2
  have hUV : v 4 = (u 4 + 1) % 10 + (u 4 + carry u (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hULow4] using
      folded_emission_no_overflow u L 4 h4L hu.2.2.2.1 hcU
  have hVR : r 4 = v 4 % 10 + (v 4 + carry v (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow4, Nat.add_zero] using
      folded_emission_no_overflow v L 4 h4L hv.2.2.2.1 hVFlat
  have hRG : nextColumns r L 4 =
      (r 4 + 1) % 10 + (r 4 + carry r (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow4] using
      folded_emission_no_overflow r L 4 h4L hr.2.2.2.1 hRFlat
  exact thirteen_nine_next_range (u 4) (v 4) (r 4) (nextColumns r L 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hUReverse hVReverse hRReverse hUV hVR hRG hG4

#print axioms terminal_nine_zero_reverse_ports
#print axioms physical_terminal_nine_next_ge_four
#print axioms thirteen_nine_next_range
#print axioms physical_thirteen_nine_next_range
end P196.Direct196Nongrowth.Earlier000NineFollowingFourth
