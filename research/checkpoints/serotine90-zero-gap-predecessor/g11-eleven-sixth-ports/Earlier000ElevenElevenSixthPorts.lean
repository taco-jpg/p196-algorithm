import Lean
import P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction
import P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve

/-! SOURCE_ONLY_UNCOMPILED.
Refine the SAME G3=11,G4=11 branch. The terminal sixth coefficient is
G5=7 or16, with matched U/V/R and original S/Q ancestor ports.
The existing terminal-two contradiction and thirteen-ancestor inverse
are reused by their exact private names; neither proof is copied. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedElevenTwoTerminal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "savedThirteenAncestor[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

def ElevenElevenTerminalSixth (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  ((g 5 = 7 ∧ carry g (N - 5) = 0 ∧ carry g 6 = 0) ∨
    (g 5 = 16 ∧ carry g (N - 5) = 1 ∧ carry g 6 = 1)) ∧
  e 5 = 9 ∧ b 5 = 9 ∧
  carry e (N - 5) = 1 ∧ carry b (N - 5) = 1 ∧
  carry e 6 = 0 ∧ carry b 6 = 0

def ElevenElevenSixthCases (u : Nat → Nat) (L g5 : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  (g5 = 7 ∧ u 5 = 5 ∧ v 5 = 11 ∧ r 5 = 3 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) ∨
  (g5 = 16 ∧ u 5 = 6 ∧ v 5 = 13 ∧ r 5 = 7 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 1)

def ElevenElevenAncestorSixth (s q u : Nat → Nat) (J K L : Nat) : Prop :=
  AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K ∧
  s 4 = 14 ∧ q 4 = 9 ∧ s 5 = 7 ∧
  carry s (J - 5) = 0 ∧ carry q (K - 5) = 1 ∧
  carry s 6 = 0 ∧ carry q 6 = 1 ∧
  ((u 5 = 5 ∧ q 5 = 15 ∧ carry s (J - 6) = 0) ∨
    (u 5 = 6 ∧ q 5 = 16 ∧ carry s (J - 6) = 1))

private theorem terminal_small_nine
    (e b y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hLo : 9 ≤ e) (hHi : e ≤ 11)
    (hEBack : 1 = (e + y) / 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hBBack : 1 = (b + z) / 10) :
    e = 9 ∧ b = 9 ∧ y = 1 ∧ z = 1 := by
  have hCases : e = 9 ∨ e = 10 ∨ e = 11 := by omega
  rcases hCases with hNine | hTen | hEleven
  · have hY : y = 1 := by omega
    have hB9 : b = 9 := by
      simpa only [hNine, hY, Nat.reduceAdd, Nat.reduceMod] using hB
    exact ⟨hNine, hB9, hY, by omega⟩
  · exact (savedElevenTwoTerminal[terminal_two_contradiction]
      17 e b y z (by decide : 17 ≤ 17) (by decide : 17 ≤ 18) hy hz
      (by simpa only [Nat.reduceMod, Nat.reduceAdd] using hTen)
      hB hBBack).elim
  · exact (savedElevenTwoTerminal[terminal_two_contradiction]
      18 e b y z (by decide : 17 ≤ 18) (by decide : 18 ≤ 18) hy hz
      (by simpa only [Nat.reduceMod, Nat.reduceAdd] using hEleven)
      hB hBBack).elim

private theorem terminal_next_range
    (a A e : Nat) (hA : A ≤ 1)
    (hE : e = (a + 1) % 10 + (1 + A)) :
    e ≤ 11 := by
  have hDigit : (a + 1) % 10 ≤ 9 := by omega
  omega

private theorem reverse_one_lower (e y : Nat) (hy : y ≤ 1)
    (h : 1 = (e + y) / 10) : 9 ≤ e := by omega

private theorem terminal_seven_sixteen
    (a x A : Nat) (hx : x ≤ 1) (hA : A ≤ 1)
    (hBack : A = (a + x) / 10)
    (hEmit : 9 = (a + 1) % 10 + (1 + A)) :
    (a = 7 ∧ A = 0) ∨ (a = 16 ∧ A = 1) := by
  rcases bit_cases A hA with hZero | hOne
  · left
    exact ⟨by omega, hZero⟩
  · right
    exact ⟨by omega, hOne⟩

private theorem eleven_mod_bit (x : Nat) (hx : x ≤ 1) :
    (11 + x) % 10 = 1 + x := by omega

private theorem successor_sub_five (N : Nat) : N + 1 - 5 = N - 4 := by omega


/-- Retain the entire supplied terminal predicate. Both possible G5
values are correlated with the SAME reflected and ordinary G carries. -/
theorem terminal_eleven_eleven_sixth_ports
    (g d : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hOld : ElevenGlobalFifthResult g d N) (hG4 : g 4 = 11) :
    ElevenGlobalFifthResult g d N ∧ ElevenElevenTerminalSixth g N := by
  have hSaved := hOld
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨hLowG4, _hGBack3, _hE3, hLowE4, hLowB4,
    _hReverseG4, _hEmitE4, _hReverseE4, _hEmitB4, _hReverseB4,
    _hEmitD4, hScalars, _hD3⟩ := hOld
  have hSelected := hScalars.2.2.2.2.2.1 (Or.inr hG4)
  have hEBack5 : carry e (N - 4) = 1 := hSelected.1
  have hBBack5 : carry b (N - 4) = 1 := hSelected.2.1
  have hE4 : e 4 = 4 := hSelected.2.2.1
  have hB4 : b 4 = 9 := hSelected.2.2.2.1
  have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 6) hN
  have h5N : 5 < N := Nat.lt_of_lt_of_le (by decide : 5 < 6) hN
  have h5Next : 5 < N + 1 := Nat.lt_trans h5N (Nat.lt_succ_self N)
  have hLowG5 : carry g 5 = 1 := by
    change (g 4 + carry g 4) / 10 = 1
    rw [hG4, hLowG4]
  have hLowE5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    rw [hE4, hLowE4]
  have hLowB5 : carry b 5 = 0 := by
    change (b 4 + carry b 4) / 10 = 0
    rw [hB4, hLowB4]
  have hABit : carry g (N - 5) ≤ 1 :=
    carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hYBit : carry e (N - 5) ≤ 1 :=
    carry_bounded e (N + 1) he.2.2.1 (N - 5)
      (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N))
  have hZBit : carry b (N - 5) ≤ 1 :=
    carry_bounded b (N + 1) hb.2.2.1 (N - 5)
      (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N))
  have hDelay4 : extended g N (N - 5) = 1 + carry g (N - 5) := by
    have h := folded_delay_update g N 4 h4N hg.2.2.2.1
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4,
      eleven_mod_bit _ hABit] using h
  have hE5 : e 5 = (g 5 + 1) % 10 + (1 + carry g (N - 5)) := by
    simpa only [hDelay4, hLowG5] using
      folded_emission_overflow g N 5 h5N hcG
  have hEReverse5 : 1 = (e 5 + carry e (N - 5)) / 10 := by
    simpa only [successor_sub_five, Nat.add_sub_cancel, hEBack5] using
      (folded_carry_transition e (N + 1) 5 h5Next he.2.2.2.1).2
  have hB5 : b 5 = e 5 % 10 + (e 5 + carry e (N - 5)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE5, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 5 h5Next he.2.2.2.1 hEFlat
  have hBReverse5 : 1 = (b 5 + carry b (N - 5)) / 10 := by
    simpa only [successor_sub_five, Nat.add_sub_cancel, hBBack5] using
      (folded_carry_transition b (N + 1) 5 h5Next hb.2.2.2.1).2
  obtain ⟨hENine, hBNine, hEBack6, hBBack6⟩ :=
    terminal_small_nine (e 5) (b 5) (carry e (N - 5)) (carry b (N - 5))
      hYBit hZBit (reverse_one_lower _ _ hYBit hEReverse5)
      (terminal_next_range _ _ _ hABit hE5) hEReverse5 hB5 hBReverse5
  have hGReverse5 :
      carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  have hEmitNine : 9 = (g 5 + 1) % 10 + (1 + carry g (N - 5)) := by
    simpa only [hENine] using hE5
  have hGSelected :
      (g 5 = 7 ∧ carry g (N - 5) = 0 ∧ carry g 6 = 0) ∨
      (g 5 = 16 ∧ carry g (N - 5) = 1 ∧ carry g 6 = 1) := by
    rcases terminal_seven_sixteen (g 5) (carry g (N - 6)) (carry g (N - 5))
        (carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6))
        hABit hGReverse5 hEmitNine with ⟨hSeven, hBack⟩ | ⟨hSixteen, hBack⟩
    · left
      refine ⟨hSeven, hBack, ?_⟩
      change (g 5 + carry g 5) / 10 = 0
      rw [hSeven, hLowG5]
    · right
      refine ⟨hSixteen, hBack, ?_⟩
      change (g 5 + carry g 5) / 10 = 1
      rw [hSixteen, hLowG5]
  have hLowE6 : carry e 6 = 0 := by
    change (e 5 + carry e 5) / 10 = 0
    rw [hENine, hLowE5]
  have hLowB6 : carry b 6 = 0 := by
    change (b 5 + carry b 5) / 10 = 0
    rw [hBNine, hLowB5]
  exact ⟨hSaved, hGSelected, hENine, hBNine, hEBack6, hBBack6, hLowE6, hLowB6⟩

private theorem fifth_eleven_ports
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) (hCG : 31 = 2 * c + 1 + z) :
    a = 13 ∧ b = 7 ∧ c = 15 ∧ x = 0 ∧ y = 1 ∧ z = 0 := by omega

private theorem sixth_seven_sixteen_core
    (a b c g x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10)
    (hG : g = 7 ∨ g = 16) :
    (g = 7 ∧ a = 5 ∧ b = 11 ∧ c = 3 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
    (g = 16 ∧ a = 6 ∧ b = 13 ∧ c = 7 ∧ x = 0 ∧ y = 1 ∧ z = 1) := by
  have hNoC9 : c ≠ 9 := by
    intro hC9
    have hZ0 : z = 0 := by omega
    have hG9 : g = 9 := by
      simpa only [hC9, hZ0, Nat.reduceAdd, Nat.reduceMod] using hCG
    rcases hG with hSeven | hSixteen
    · omega
    · omega
  have hC8 : c ≤ 8 := by omega
  have hB10 : 10 ≤ b := by
    by_cases hB9 : b = 9
    · have hY1 : y = 1 := by omega
      have hC9 : c = 9 := by
        simpa only [hB9, hY1, Nat.reduceAdd, Nat.reduceMod] using hBC
      exact (hNoC9 hC9).elim
    · omega
  have hA8 : a ≤ 8 := by
    by_cases hA9 : a = 9
    · have hX0 : x = 0 := by omega
      have hB9 : b = 9 := by
        simpa only [hA9, hX0, Nat.reduceAdd, Nat.reduceMod] using hAB
      omega
    · omega
  have hABLinear : b = 2 * a + 1 + x := by omega
  have hBCLinear : c + 20 = 2 * b + y := by omega
  have hCGLinear : g = 2 * c + 1 + z := by omega
  rcases hG with hSeven | hSixteen
  · left
    exact ⟨hSeven, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · right
    exact ⟨hSixteen, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Correlate the terminal G5 alternative with all three SAME upstream
sixth coefficients and reflected carries; retain the entire old fifth result. -/
theorem physical_eleven_eleven_sixth
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hF : TenElevenFifthResult u L 11 11)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 7 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 16) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 11 11 ∧
    u 4 = 13 ∧ v 4 = 7 ∧ r 4 = 15 ∧
    carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 ∧
    ElevenElevenSixthCases u L (nextColumns r L 5) := by
  have hSaved := hF
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hBackU4, _hBackV4, _hBackR4,
    _hLowU4, _hLowV4, _hLowR4, hLowU5, hLowV5, _hRange,
    _hVBound, _hRBound, _hA, _hB, _hC, hAB4, hBC4, hCG4, _hTen, hEleven⟩ := hF
  have hLowR5 : carry r 5 = 1 := (hEleven rfl).2.2
  have hCG31 : 31 = 2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [hLowR5, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using hCG4
  obtain ⟨hU4, hV4, hR4, hBackU5, hBackV5, hBackR5⟩ :=
    fifth_eleven_ports (u 4) (v 4) (r 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
      hAB4 hBC4 hCG31
  have hi : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hA5 : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackU5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB5 : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackV5] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC5 : 0 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackR5] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hAB5 : v 5 =
      (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC5 : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowV5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG5 : nextColumns r L 5 =
      (r 5 + 1) % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowR5] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  have hSixth := sixth_seven_sixteen_core (u 5) (v 5) (r 5) (nextColumns r L 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA5 hB5 hC5 hAB5 hBC5 hCG5 hG5
  exact ⟨hSaved, hU4, hV4, hR4, hBackU5, hBackV5, hBackR5, hSixth⟩

private theorem thirteen_flat_parent (s x : Nat) (hx : x ≤ 1)
    (h : 29 = 2 * s + 1 + x) : s = 14 ∧ x = 0 := by omega

private theorem nine_source_lift (u q x : Nat) (hx : x ≤ 1)
    (hU : u = 5 ∨ u = 6) (hBack : 1 = (q + x) / 10)
    (hEmit : u = q % 10) : q = u + 10 := by
  rcases hU with hFive | hSix
  · omega
  · omega

private theorem flat_fourteen_sixth
    (s q u x : Nat) (hx : x ≤ 1)
    (hBack : 0 = (s + x) / 10)
    (hEmit : q = (s + 1) % 10 + (s + x) % 10)
    (hQ : q = u + 10) (hU : u = 5 ∨ u = 6) :
    s = 7 ∧ ((u = 5 ∧ q = 15 ∧ x = 0) ∨ (u = 6 ∧ q = 16 ∧ x = 1)) := by
  have hS8 : s ≤ 8 := by
    by_cases hS9 : s = 9
    · have hX0 : x = 0 := by omega
      have hQ9 : q = 9 := by
        simpa only [hS9, hX0, Nat.reduceAdd, Nat.reduceMod] using hEmit
      rcases hU with hFive | hSix
      · omega
      · omega
    · omega
  have hLinear : q = 2 * s + 1 + x := by omega
  rcases hU with hFive | hSix
  · exact ⟨by omega, Or.inl ⟨hFive, by omega, by omega⟩⟩
  · exact ⟨by omega, Or.inr ⟨hSix, by omega, by omega⟩⟩

/-- Reuse the existing U4=13 ancestor inverse, then retain its SAME S/Q/U
history while adding the two correlated sixth-column alternatives. -/
theorem physical_eleven_eleven_ancestor_sixth
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hK : 6 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 13) (hU5 : u 5 = 5 ∨ u 5 = 6) :
    ElevenElevenAncestorSixth s q u J K L := by
  have hSavedHistory := hHistory
  have hSavedPorts := hPorts
  obtain ⟨_hS3, _hQ3, _hSLow4, _hQLow4, _hSBack4, hSLow5,
    _hQBack, hFlat4, _hEmit4, hCases, _hHigh⟩ := hPorts
  obtain ⟨hQ4, hQBack5, hQLow5⟩ := savedThirteenAncestor[thirteen_ancestor_ports]
    (u 4) (q 4) (s 4) (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) hCases hU4
  have hFlat29 : 29 = 2 * s 4 + 1 + carry s (J - 5) := by
    simpa only [hQ4, Nat.reduceAdd] using hFlat4
  obtain ⟨hS4, hSBack5⟩ := thirteen_flat_parent (s 4) (carry s (J - 5))
    (carry_bounded s J hs.2.2.1 (J - 5) (Nat.sub_le J 5)) hFlat29
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hIterSQ, _hWholeSQ, hQ, hS⟩ := hHistory
  have hQGrow : carry q K = 1 := hQ.1
  have hSFlat : carry s J = 0 := hS.1
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 6) hK
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 6) hK
  have h5J : 5 < J := by simpa only [hKJ] using h5K
  have h5L : 5 < L := by
    rw [hLK]
    exact Nat.lt_trans h5K (Nat.lt_succ_self K)
  have hDelay4 : extended q K (K - 5) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ4, hQBack5, Nat.reduceMod] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hQEmit5 : u 5 = q 5 % 10 := by
    have h := folded_emission_overflow q K 5 h5K hQGrow
    simpa only [hDelay4, hQLow5, Nat.add_zero] using
      (hMapQ 5 h5L).symm.trans h
  have hQReverse5 : 1 = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQBack5] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hQ5 : q 5 = u 5 + 10 := nine_source_lift (u 5) (q 5) (carry q (K - 6))
    (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
    hU5 hQReverse5 hQEmit5
  have hSReverse5 : 0 = (s 5 + carry s (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSBack5] using
      (folded_carry_transition s J 5 h5J hs.2.2.2.1).2
  have hSEmit5 : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    have h := folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hSFlat
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSLow5] using
      (hMapS 5 h5K).symm.trans h
  obtain ⟨hS5, hMatched⟩ := flat_fourteen_sixth (s 5) (q 5) (u 5) (carry s (J - 6))
    (carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6))
    hSReverse5 hSEmit5 hQ5 hU5
  have hSLow6 : carry s 6 = 0 := by
    change (s 5 + carry s 5) / 10 = 0
    rw [hS5, hSLow5]
  have hQLow6 : carry q 6 = 1 := by
    rcases hMatched with hFive | hSix
    · change (q 5 + carry q 5) / 10 = 1
      rw [hFive.2.1, hQLow5]
    · change (q 5 + carry q 5) / 10 = 1
      rw [hSix.2.1, hQLow5]
  exact ⟨hSavedHistory, hSavedPorts, hS4, hQ4, hS5,
    hSBack5, hQBack5, hSLow6, hQLow6, hMatched⟩

#print axioms terminal_eleven_eleven_sixth_ports
#print axioms physical_eleven_eleven_sixth
#print axioms physical_eleven_eleven_ancestor_sixth
end P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
