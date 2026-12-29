import P196.Direct196Nongrowth.TerminalTenOneFifthScalar
import P196.Direct196Nongrowth.TerminalTenBadFifth
import P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical

/-! SOURCE_ONLY_UNCOMPILED.
Exact terminal and upstream fifth-column ports for the SAME G3=10,G4=1.
The two terminal low bounds are explicit physical inputs. The actual
consumer derives them from its unchanged original palindrome interface. -/
namespace P196.Direct196Nongrowth.TerminalTenOneFifthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalTenOneFifthScalar
open P196.Direct196Nongrowth.TerminalTenBadFifth
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenOneTerminalFifth (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  TenOrdinaryFourth g N ∧
  carry g (N - 4) = 0 ∧ e 4 = 2 ∧ b 4 = 4 ∧
  carry e ((N + 1) - 5) = 0 ∧
  carry g 5 = 0 ∧ carry e 5 = 0 ∧ carry b 5 = 0 ∧
  d 4 = 8 + carry b ((N + 1) - 5) ∧
  carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 ∧
  e 5 = g 5 % 10 + 1 + (g 5 + carry g (N - 6)) / 10 ∧
  0 = (e 5 + carry e ((N + 1) - 6)) / 10 ∧
  b 5 = e 5 % 10 + (e 5 + carry e ((N + 1) - 6)) % 10 ∧
  d 5 = b 5 % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 ∧
  OneTerminalFifthCases (g 5) (e 5)

def TenOneMatchedFifth (u : Nat → Nat) (L g5 e5 : Nat) : Prop :=
  (
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    TenElevenFifthResult u L 10 1 ∧
    (u 5 = 9 ∨ u 5 = 10 ∨ u 5 = 11) ∧
    v 5 ≤ 4 ∧ r 5 ≤ 9 ∧
    (u 5 + 1) / 10 = 1 ∧ v 5 / 10 = 0 ∧ r 5 / 10 = 0 ∧
    v 5 + 20 = 2 * u 5 + 1 + carry u (L - 6) ∧
    r 5 = 2 * v 5 + carry v (L - 6) ∧
    g 5 = 2 * r 5 + carry r (L - 6) ∧
    g 5 + 76 = 8 * u 5 + 4 * carry u (L - 6) +
      2 * carry v (L - 6) + carry r (L - 6) ∧ g 5 ≤ 18) ∧
  OneTerminalFifthCases g5 e5 ∧
  OneMatchedFifthCases (u 5) (nextColumns u L 5)
    (nextColumns (nextColumns u L) L 5) g5
    (carry u (L - 6)) (carry (nextColumns u L) (L - 6))
    (carry (nextColumns (nextColumns u L) L) (L - 6))

private theorem active_indices (N : Nat) (hN : 6 ≤ N) :
    3 < N ∧ 4 < N ∧ 5 < N ∧
    4 < N + 1 ∧ 5 < N + 1 := by omega

private theorem one_bit_div_zero (x : Nat) (hx : x ≤ 1) :
    (1 + x) / 10 = 0 := by omega

private theorem one_bit_mod (x : Nat) (hx : x ≤ 1) :
    (1 + x) % 10 = 1 + x :=
  Nat.mod_eq_of_lt (by omega)

private theorem two_emit (b x : Nat) (hx : x ≤ 1)
    (hEmit : b = 2 + (2 + x) % 10) : b = 4 + x := by
  have hm : (2 + x) % 10 = 2 + x := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hEmit
  omega

private theorem four_bit_bound (b x : Nat) (hx : x ≤ 1)
    (hB : b = 4 + x) : b ≤ 5 := by omega

private theorem small_double_emission
    (b d y : Nat) (hb : b ≤ 5) (hy : y ≤ 1)
    (hD : d = b % 10 + (b + y) % 10) : d = 2 * b + y := by
  have hm : b % 10 = b := Nat.mod_eq_of_lt (by omega)
  have hmy : (b + y) % 10 = b + y := Nat.mod_eq_of_lt (by omega)
  rw [hm, hmy] at hD
  omega

private theorem range_bounds (u : Nat)
    (h : u = 9 ∨ u = 10 ∨ u = 11) : 9 ≤ u ∧ u ≤ 11 := by omega

theorem physical_ten_one_terminal_fifth
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 1)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    TenOneTerminalFifth g N := by
  have hN5 : 5 ≤ N := Nat.le_trans (by decide : 5 ≤ 6) hN
  have hOld := physical_ten_ordinary_fourth g N hg hN5 hG2 hG3 hcG hcE
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h3N, h4N, h5N, h4Next, h5Next⟩ := active_indices N hN
  have hGL4 : carry g 4 = 1 := hOld.1
  have hEL4 : carry e 4 = 0 := hOld.2.2.2.1
  have hBL4 : carry b 4 = 0 := hOld.2.2.2.2
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB4Eq : carry g (N - 4) = (1 + carry g (N - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
      (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
  have hGB4 : carry g (N - 4) = 0 :=
    hGB4Eq.trans (one_bit_div_zero _ hGB5Bound)
  have hDelay4 : extended g N (N - 4) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4,
      Nat.add_zero, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 2 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero] using
      folded_emission_overflow g N 4 h4N hcG
  have hEB5Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hBB5Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hBEmit : b 4 = 2 + (2 + carry e ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4,
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow e (N + 1) 4 h4Next he.2.2.2.1 hEFlat
  have hBLinear : b 4 = 4 + carry e ((N + 1) - 5) :=
    two_emit _ _ hEB5Bound hBEmit
  have hB4Bound : b 4 ≤ 5 := four_bit_bound _ _ hEB5Bound hBLinear
  have hDEmit : d 4 = b 4 % 10 + (b 4 + carry b ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL4, Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 4 h4Next hb.2.2.2.1 hBFlat
  have hDLinear : d 4 = 2 * b 4 + carry b ((N + 1) - 5) :=
    small_double_emission _ _ _ hB4Bound hBB5Bound hDEmit
  have hFourth := one_fourth_terminal_ports (b 4) (d 4)
    (carry e ((N + 1) - 5)) (carry b ((N + 1) - 5))
    hEB5Bound hBB5Bound hBLinear hDLinear hD4
  have hEB5 : carry e ((N + 1) - 5) = 0 := hFourth.1
  have hB4 : b 4 = 4 := hFourth.2.1
  have hD4Exact : d 4 = 8 + carry b ((N + 1) - 5) := hFourth.2.2
  have hGL5 : carry g 5 = 0 := by
    change (g 4 + carry g 4) / 10 = 0
    simp only [hG4, hGL4, Nat.reduceAdd, Nat.reduceDiv]
  have hEL5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    simp only [hE4, hEL4, Nat.add_zero, Nat.reduceDiv]
  have hBL5 : carry b 5 = 0 := by
    change (b 4 + carry b 4) / 10 = 0
    simp only [hB4, hBL4, Nat.add_zero, Nat.reduceDiv]
  have hDelay5Base : extended g N (N - 5) = (1 + carry g (N - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hDelay5 : extended g N (N - 5) = 1 + carry g (N - 5) :=
    hDelay5Base.trans (one_bit_mod _ hGB5Bound)
  have hGB5Eq : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  have hE5Base : e 5 = g 5 % 10 + (1 + carry g (N - 5)) := by
    simpa only [hGL5, Nat.add_zero, hDelay5] using
      folded_emission_overflow g N 5 h5N hcG
  have hE5 : e 5 = g 5 % 10 + 1 + (g 5 + carry g (N - 6)) / 10 := by
    simpa only [Nat.add_assoc, hGB5Eq] using hE5Base
  have hEBack5 : 0 = (e 5 + carry e ((N + 1) - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB5] using
      (folded_carry_transition e (N + 1) 5 h5Next he.2.2.2.1).2
  have hB5 : b 5 = e 5 % 10 + (e 5 + carry e ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEL5, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 5 h5Next he.2.2.2.1 hEFlat
  have hD5Exact : d 5 = b 5 % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL5, Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 5 h5Next hb.2.2.2.1 hBFlat
  have hCases := one_fifth_terminal_cases (g 5) (e 5) (b 5) (d 5)
    (carry g (N - 6)) (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))
    (hg.2.2.1 5 h5N)
    (carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6))
    (carry_bounded e (N + 1) he.2.2.1 ((N + 1) - 6) (Nat.sub_le (N + 1) 6))
    (carry_bounded b (N + 1) hb.2.2.1 ((N + 1) - 6) (Nat.sub_le (N + 1) 6))
    hE5 hEBack5 hB5 hD5Exact hD5
  exact ⟨hOld, hGB4, hE4, hB4, hEB5, hGL5, hEL5, hBL5,
    hD4Exact, hGB5Eq, hE5, hEBack5, hB5, hD5Exact, hCases⟩

theorem physical_ten_one_matched_fifth
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 1)
    (g5 e5 : Nat)
    (hMap : nextColumns (nextColumns (nextColumns u L) L) L 5 = g5)
    (hTerminal : OneTerminalFifthCases g5 e5) :
    TenOneMatchedFifth u L g5 e5 := by
  have hRange := physical_ten_one_sixth_range u L hu hL hcU hcV hcR hP
  have hSaved := hRange
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hP, hUCases, _hVSmall, _hRSmall, _hUQuotient, _hVQuotient,
    _hRQuotient, hUV, hVR, hRG, _hBalance, _hGBound⟩ := hRange
  have hUBounds := range_bounds (u 5) hUCases
  have hRG0 : nextColumns r L 5 = 2 * r 5 + carry r (L - 6) := hRG
  have hRGActual : g5 = 2 * r 5 + carry r (L - 6) := hMap.symm.trans hRG0
  exact ⟨hSaved, hTerminal, one_fifth_matched_cases
    (u 5) (v 5) (r 5) g5 e5
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    hUBounds.1 hUBounds.2
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hUV hVR hRGActual hTerminal⟩

#print axioms physical_ten_one_terminal_fifth
#print axioms physical_ten_one_matched_fifth
end P196.Direct196Nongrowth.TerminalTenOneFifthPhysical
