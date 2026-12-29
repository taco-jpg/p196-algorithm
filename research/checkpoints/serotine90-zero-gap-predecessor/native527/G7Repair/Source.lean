import P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
import P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical

/-! SOURCE_ONLY_UNCOMPILED.
The SAME output7 branch retains both correlated next-column cases.
The terminal restriction uses only the existing D3 bound, never a D4 premise.
The already reviewed zero-reverse lower helpers are reused by exact private names. -/
namespace P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth
open P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
open P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

local macro "PriorZeroFirstLower" : term =>
  pure (Lean.mkIdent (Lean.Name.mkNum (`_private ++
    `P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction) 0 ++
    `P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction.zero_reverse_first_lower))
local macro "PriorZeroSecondLower" : term =>
  pure (Lean.mkIdent (Lean.Name.mkNum (`_private ++
    `P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction) 0 ++
    `P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction.zero_reverse_second_lower))

def SevenFifthEquations (a b c g x y z : Nat) : Prop :=
  c ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ 3 ≤ a ∧
  0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
  b = (a + 1) % 10 + (a + x) % 10 ∧
  c = b % 10 + (b + y) % 10 ∧
  g = (c + 1) % 10 + (c + z) % 10

def SevenFifthProfiles (a b c g x y z : Nat) : Prop :=
  a = 3 ∧ b = 7 ∧ x = 0 ∧
  ((c = 14 ∧ g = 10 ∧ y = 0 ∧ z = 1) ∨
   (c = 15 ∧ g = 11 ∧ y = 1 ∧ z = 0))

private theorem thirteen_seven_tail
    (b c g x y z : Nat)
    (hP : FourthNineProfiles 13 b c g x y z) (hG : g = 7) :
    b = 6 ∧ c = 13 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, _, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hB : 6 ≤ b ∧ b ≤ 7 := by omega
  have hBQ : (b + 1) / 10 = 0 := by omega
  rw [hBQ] at hVR
  have hC : 13 ≤ c ∧ c ≤ 16 := by omega
  have hCQ : c / 10 = 1 := by omega
  rw [hCQ, hG] at hRG
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem low_seven_fourth_profiles
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z) (hG : g = 7) :
    FourthNineProfiles a b c g x y z ∧
    a = 13 ∧ b = 6 ∧ c = 13 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  have hRef : RefinedFourthScalars g 0 3 9 :=
    Or.inl ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl hG)))⟩
  have hLink := terminal_fourth_upstream_link a b c g x y z 0 3 9 hP hRef
  have hA : a = 13 := hLink.2.2.2.1 (Or.inr (Or.inl hG))
  have hTail := thirteen_seven_tail b c g x y z
    (by simpa only [hA] using hP) hG
  exact ⟨hP, hA, hTail⟩

private theorem seven_fifth_balances
    (a b c g x y z : Nat) (h : SevenFifthEquations a b c g x y z) :
    7 ≤ b ∧ 14 ≤ c ∧ g + 20 = 2 * c + 1 + z := by
  rcases h with ⟨hC, _hx, _hy, _hz, hLower, hA, hB, hCBack, hAB, hBC, hCG⟩
  have hBL := PriorZeroFirstLower a b x hLower hA hAB
  have hCL := PriorZeroSecondLower b c y hBL hB hBC
  have hCQ : (c + 1) / 10 = 1 := by omega
  have hM1 := Nat.mod_add_div (c + 1) 10
  have hM2 := Nat.mod_add_div (c + z) 10
  rw [hCQ] at hM1
  rw [← hCBack] at hM2
  exact ⟨hBL, hCL, by omega⟩

theorem seven_fifth_lower
    (a b c g x y z : Nat) (h : SevenFifthEquations a b c g x y z) :
    9 ≤ g := by
  have hBalance := seven_fifth_balances a b c g x y z h
  omega

theorem seven_fifth_correlated
    (a b c g x y z : Nat) (h : SevenFifthEquations a b c g x y z)
    (hSmall : g = 10 ∨ g = 11) :
    SevenFifthEquations a b c g x y z ∧ SevenFifthProfiles a b c g x y z := by
  have hBalance := seven_fifth_balances a b c g x y z h
  have hOriginal := h
  obtain ⟨hC, hx, hy, hz, hLower, hA, hB, _hCBack, hAB, hBC, _hCG⟩ := h
  have hAX : a + x < 10 := by omega
  have hBY : b + y < 10 := by omega
  have hB10 : b < 10 := by omega
  rw [Nat.mod_eq_of_lt hB10, Nat.mod_eq_of_lt hBY] at hBC
  have hB7 : b = 7 := by rcases hSmall with h10 | h11 <;> omega
  have hA9 : a ≠ 9 := by
    intro hNine
    have hX : x = 0 := by omega
    rw [hNine, hX] at hAB
    simp only [Nat.reduceAdd, Nat.reduceMod] at hAB
    omega
  have hA1 : a + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hAX] at hAB
  have hA3 : a = 3 := by omega
  have hX0 : x = 0 := by omega
  refine ⟨hOriginal, hA3, hB7, hX0, ?_⟩
  have hY : y = 0 ∨ y = 1 := by omega
  rcases hY with hY0 | hY1
  · left
    rcases hSmall with h10 | h11 <;> exact ⟨by omega, by omega, hY0, by omega⟩
  · right
    rcases hSmall with h10 | h11 <;> exact ⟨by omega, by omega, hY1, by omega⟩

private theorem seven_values
    (x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    terminalFourthValues 7 x y z = (9, 8 + 2 * y + z) := by
  have hH : (7 + x) / 10 = 0 := by omega
  have hP : (17 + y) / 10 = 1 := by omega
  have hB : 34 + y - 20 = 14 + y := by omega
  have hBQuot : (14 + y) / 10 = 1 := by omega
  have hQ : (14 + y + z) / 10 = 1 := by omega
  have hLast : 2 * (14 + y) + z - 20 = 8 + 2 * y + z := by omega
  simp only [terminalFourthValues, hH, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceSub, Nat.mul_one, Nat.one_mul, Nat.mul_zero,
    Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_div, Nat.sub_zero,
    hP, hB, hBQuot, hQ, hLast]

theorem terminal_seven_fourth_zero_port
    (x y z d2 d3 : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hPair : terminalFourthValues 7 x y z = (d2, d3)) (hLow : d3 ≤ 9) :
    y = 0 ∧ d2 = 9 ∧ d3 = 8 + z := by
  have hClosed := seven_values x y z hx hy hz
  have hBoth := hClosed.symm.trans hPair
  have hFst := congrArg (fun v : Nat × Nat => v.1) hBoth
  have hSnd := congrArg (fun v : Nat × Nat => v.2) hBoth
  simp only [Prod.fst, Prod.snd] at hFst hSnd
  exact ⟨by omega, hFst.symm, by omega⟩

private theorem zero_low_seven (x : Nat) (hx : x ≤ 1) :
    (7 + x) / 10 = 0 := by omega

private theorem zero_reverse_bound (a x : Nat) (h : 0 = (a + x) / 10) :
    a ≤ 9 := by omega

private theorem growing_seven_small
    (a x w e : Nat) (ha : a ≤ 18) (hx : x ≤ 1) (hw : w ≤ 1)
    (hLower : 9 ≤ a) (hBack : w = (a + x) / 10)
    (hEmit : e = a % 10 + (7 + w) % 10) (he : e ≤ 9) :
    a = 10 ∨ a = 11 := by
  have hDelay : 7 + w < 10 := by omega
  rw [Nat.mod_eq_of_lt hDelay] at hEmit
  have hA9 : a ≠ 9 := by
    intro hNine
    rw [hNine] at hEmit
    simp only [Nat.reduceMod] at hEmit
    omega
  have hA : 10 ≤ a := by omega
  have hAQ : a / 10 = 1 := by omega
  have hW1 : w = 1 := by omega
  have hM := Nat.mod_add_div a 10
  rw [hAQ] at hM
  omega

/-- The terminal bound concerns E's actual reflected carry at (N+1)-4. -/
theorem physical_growing_seven_small_fifth
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hGrow : carry g N = 1) (hG3 : g 3 = 7)
    (hBackE4 : carry (nextColumns g N) (N - 3) = 0)
    (hLower : 9 ≤ g 4) : g 4 = 10 ∨ g 4 = 11 := by
  let e := nextColumns g N
  change carry e (N - 3) = 0 at hBackE4
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have h3 : 3 < N := by omega
  have h4 : 4 < N := by omega
  have h4Next : 4 < N + 1 := by omega
  have hLow3Bit := carry_bounded g N hg.2.2.1 3 (Nat.le_of_lt h3)
  have hLow4 : carry g 4 = 0 := by
    change (g 3 + carry g 3) / 10 = 0
    rw [hG3]
    exact zero_low_seven (carry g 3) hLow3Bit
  have hBack : carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 4 h4 hg.2.2.2.1).2
  have hEBack : 0 = (e 4 + carry e (N - 4)) / 10 := by
    have hE := (folded_carry_transition e (N + 1) 4 h4Next he.2.2.2.1).2
    have hI : N + 1 - 4 = N - 3 ∧ N + 1 - 1 - 4 = N - 4 := by omega
    simpa only [hI.1, hI.2, hBackE4] using hE
  have hE9 : e 4 ≤ 9 := zero_reverse_bound (e 4) (carry e (N - 4)) hEBack
  have hDelay : extended g N (N - 4) = (7 + carry g (N - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3] using
      folded_delay_update g N 3 h3 hg.2.2.2.1
  have hEmit : e 4 = g 4 % 10 + (7 + carry g (N - 4)) % 10 := by
    simpa only [hDelay, hLow4, Nat.add_zero] using
      folded_emission_overflow g N 4 h4 hGrow
  exact growing_seven_small (g 4) (carry g (N - 5)) (carry g (N - 4)) (e 4)
    (hg.2.2.1 4 h4)
    (carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5))
    (carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4))
    hLower hBack hEmit hE9

/-- Preserve the complete fourth result and bind all next-column arithmetic to it. -/
theorem physical_seven_fifth_balance
    (u : Nat → Nat) (L g3 : Nat) (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFourth : FourthNineResult u L g3) (hG7 : g3 = 7)
    (hLower : 3 ≤ u 4) :
    FourthNineResult u L g3 ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     SevenFifthEquations (u 4) (v 4) (r 4) (nextColumns r L 4)
       (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))) ∧
    9 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4 := by
  let v := nextColumns u L
  let r := nextColumns v L
  change carry v L = 0 at hcV
  change carry r L = 0 at hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have hPorts : FourthNineProfiles (u 3) (v 3) (r 3) g3
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    hFourth.2.2.2.2.2.2.2.2.1
  obtain ⟨_hP, hU3, hV3, hR3, hBackU4, hBackV4, hBackR4⟩ :=
    low_seven_fourth_profiles (u 3) (v 3) (r 3) g3
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts hG7
  have hLowU3 : carry u 3 = 0 := hFourth.2.2.2.2.2.1
  have hLowV3 : carry v 3 = 1 := hFourth.2.2.2.2.2.2.1
  have hLowR3 : carry r 3 = 0 := hFourth.2.2.2.2.2.2.2.1
  have hLowU4 : carry u 4 = 1 := by
    change (u 3 + carry u 3) / 10 = 1
    rw [hU3, hLowU3]
  have hLowV4 : carry v 4 = 0 := by
    change (v 3 + carry v 3) / 10 = 0
    rw [hV3, hLowV3]
  have hLowR4 : carry r 4 = 1 := by
    change (r 3 + carry r 3) / 10 = 1
    rw [hR3, hLowR3]
  have hi : 4 < L := by omega
  have hA : 0 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackU4] using
      (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hB : 0 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackV4] using
      (folded_carry_transition v L 4 hi hv.2.2.2.1).2
  have hC : 1 = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackR4] using
      (folded_carry_transition r L 4 hi hr.2.2.2.1).2
  have hAB : v 4 = (u 4 + 1) % 10 + (u 4 + carry u (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU4] using
      folded_emission_no_overflow u L 4 hi hu.2.2.2.1 hcU
  have hBC : r 4 = v 4 % 10 + (v 4 + carry v (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowV4, Nat.add_zero] using
      folded_emission_no_overflow v L 4 hi hv.2.2.2.1 hcV
  have hCG : nextColumns r L 4 =
      (r 4 + 1) % 10 + (r 4 + carry r (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowR4] using
      folded_emission_no_overflow r L 4 hi hr.2.2.2.1 hcR
  have hEq : SevenFifthEquations (u 4) (v 4) (r 4) (nextColumns r L 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) :=
    ⟨hr.2.2.1 4 hi,
      carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5),
      carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5),
      carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5),
      hLower, hA, hB, hC, hAB, hBC, hCG⟩
  exact ⟨hFourth, hEq, seven_fifth_lower _ _ _ _ _ _ _ hEq⟩

private theorem three_growing_zero
    (a x w : Nat) (hw : w ≤ 1) (hBack : w = (a + x) / 10)
    (hEmit : 3 = a % 10 + (3 + w) % 10) : a = 0 ∧ w = 0 := by
  have hSmall : 3 + w < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hEmit
  have hW : w = 0 := by omega
  have hA : a < 10 := by omega
  rw [Nat.mod_eq_of_lt hA] at hEmit
  exact ⟨by omega, hW⟩

private theorem eleven_flat_zero
    (a x : Nat) (ha : a ≤ 18) (hx : x ≤ 1)
    (hEmit : 0 = (a + 1) % 10 + (a + x) % 10) : a = 9 ∧ x = 1 := by
  have hMod : (a + 1) % 10 = 0 := by omega
  have hA : a = 9 := by omega
  rw [hA] at hEmit
  simp only [Nat.reduceAdd, Nat.reduceMod] at hEmit
  exact ⟨hA, by omega⟩

/-- The selected U4=3 is attached to the supplied SAME S->Q->U maps. -/
theorem physical_seven_upstream_fifth
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hKJ : K = J) (hLK : L = K + 1) (hJ : 7 ≤ J)
    (hSFlat : carry s J = 0) (hQGrow : carry q K = 1)
    (hMapS : ∀ i, i < K → nextColumns s J i = q i)
    (hMapQ : ∀ i, i < L → nextColumns q K i = u i)
    (hS3 : s 3 = 11) (hQ3 : q 3 = 3)
    (hSLow3 : carry s 3 = 0) (hQLow3 : carry q 3 = 1)
    (hU4 : u 4 = 3) :
    q 4 = 0 ∧ carry q (K - 4) = 0 ∧ carry q 4 = 0 ∧
    s 4 = 9 ∧ carry s (J - 5) = 1 ∧ carry s 4 = 1 ∧ carry s 5 = 1 := by
  have h3K : 3 < K := by omega
  have h4K : 4 < K := by omega
  have h4J : 4 < J := by omega
  have h4L : 4 < L := by omega
  have hQLow4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hQ3, hQLow3]
  have hSLow4 : carry s 4 = 1 := by
    change (s 3 + carry s 3) / 10 = 1
    rw [hS3, hSLow3]
  have hQBack : carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 4 h4K hq.2.2.2.1).2
  have hDelay : extended q K (K - 4) = (3 + carry q (K - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ3] using
      folded_delay_update q K 3 h3K hq.2.2.2.1
  have hQEmit : 3 = q 4 % 10 + (3 + carry q (K - 4)) % 10 := by
    simpa only [hDelay, hQLow4, Nat.add_zero, hMapQ 4 h4L, hU4] using
      folded_emission_overflow q K 4 h4K hQGrow
  have hQZero := three_growing_zero (q 4) (carry q (K - 5)) (carry q (K - 4))
    (carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)) hQBack hQEmit
  have hSEmit : 0 = (s 4 + 1) % 10 + (s 4 + carry s (J - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSLow4, hMapS 4 h4K, hQZero.1] using
      folded_emission_no_overflow s J 4 h4J hs.2.2.2.1 hSFlat
  have hSNext := eleven_flat_zero (s 4) (carry s (J - 5))
    (hs.2.2.1 4 h4J) (carry_bounded s J hs.2.2.1 (J - 5) (Nat.sub_le J 5)) hSEmit
  have hSLow5 : carry s 5 = 1 := by
    change (s 4 + carry s 4) / 10 = 1
    rw [hSNext.1, hSLow4]
  exact ⟨hQZero.1, hQZero.2, hQLow4, hSNext.1, hSNext.2, hSLow4, hSLow5⟩

#print axioms low_seven_fourth_profiles
#print axioms seven_fifth_lower
#print axioms seven_fifth_correlated
#print axioms terminal_seven_fourth_zero_port
#print axioms physical_growing_seven_small_fifth
#print axioms physical_seven_fifth_balance
#print axioms physical_seven_upstream_fifth
end P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
