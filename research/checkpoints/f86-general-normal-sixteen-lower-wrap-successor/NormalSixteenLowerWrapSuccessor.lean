import NormalSixteenZeroCutExclusion

namespace P196.Research.NormalSixteenLowerWrapSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalSixteenExit

open P196.Research.NormalSixteenZeroCutExclusion

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem lower_mismatch_scalar (a p k n u : Nat)
    (ha : a ≤ 9) (hk : k ≤ 1) (hn : n ≤ 1)
    (hp : p = (a + 1) % 10 + 9) (hK : k = (p + n) / 10)
    (hU : u = p % 10 + 2 + k) (hu : u ≤ 9) :
    a + 3 = u ∧ p = a + 10 ∧ (a + 1) / 10 = 0 ∧ k = 1 := by
  by_cases a9 : a = 9
  · subst a
    have p9 : p = 9 := by simpa only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using hp
    rw [p9] at hU
    omega
  · have aSmall : a + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt aSmall] at hp
    have pDiv : p / 10 = 1 := by omega
    have division := Nat.mod_add_div p 10
    rw [pDiv] at division
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem successor_polarity_support (u t r a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hLower : 2 ≤ u)
    (hU : (u + a) / 10 = 0)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10) :
    u ≤ 9 ∧
    ((t + b) / 10 = 0 → (r + c) / 10 = 1 →
      u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 9) ∧
    ((t + b) / 10 = 1 → (r + c) / 10 = 0 →
      u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 9) := by
  have uaSmall : u + a < 10 := by
    clear ht hr
    omega
  have uBound : u ≤ 9 := by omega
  refine ⟨uBound, ?_⟩
  by_cases uNine : u = 9
  · exact ⟨fun _ _ => Or.inr (Or.inr (Or.inr uNine)),
      fun _ _ => Or.inr (Or.inr (Or.inr uNine))⟩
  have upSmall : u + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt upSmall, Nat.mod_eq_of_lt uaSmall] at ht
  constructor
  · intro hT hR
    have tbSmall : t + b < 10 := by omega
    have tSmall : t < 10 := by omega
    rw [Nat.mod_eq_of_lt tSmall, Nat.mod_eq_of_lt tbSmall] at hr
    omega
  · intro hT hR
    have tBound : t ≤ 18 := by omega
    have tbMod : (t + b) % 10 = t + b - 10 := by omega
    rw [tbMod] at hr
    by_cases tSmall : t < 10
    · rw [Nat.mod_eq_of_lt tSmall] at hr
      omega
    · have tMod : t % 10 = t - 10 := by omega
      rw [tMod] at hr
      omega

private theorem same_lower_boundary_return
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (hV : 31 ≤ V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 = 9) (hA30 : A 30 = 9) (hAl31 : carry A 31 = 1)
    (hAh31 : carry A (V - 31) = 0) (hP30 : P 30 = 2)
    (hU31 : U 31 ≤ 9) :
    carry P 31 = 0 ∧ 3 ≤ U 31 ∧
    ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
     (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
       Matched A V 31 (A 31))) := by
  have pl31 : carry P 31 = 0 := by
    have bit := row_bit P W 30 hP (by omega)
    calc
      carry P 31 = (P 30 + carry P 30) / 10 := row_low P 30
      _ = 0 := by rw [hP30]; exact Nat.div_eq_of_lt (by omega)
  have ue : U 31 = P 31 % 10 + 2 + carry P (W - 31) := by
    have he : nextColumns P W 31 = (P 31 + carry P 31) % 10 +
        (P 30 + carry P (W - 31)) % 10 :=
      row_grow P W 30 hP (by omega) hGrowP
    rw [hPU 31 (by omega), pl31, hP30, Nat.add_zero] at he
    have bit := row_bit P W (W - 31) hP (Nat.sub_le _ _)
    have rem : (2 + carry P (W - 31)) % 10 =
        2 + carry P (W - 31) := Nat.mod_eq_of_lt (by omega)
    rw [rem] at he
    simpa only [Nat.add_assoc] using he
  by_cases edge : V = 31
  · have p0 : P 0 = 10 := by
      have he := folded_emission_overflow A V 0 (by omega) hGrowA
      have al0 : carry A 0 = 0 := rfl
      rw [hAP 0 (by omega), hA0, al0, Nat.sub_zero] at he
      simpa [extended, hGrowA] using he
    have w32 : W = 32 := by omega
    have p31 : P 31 = 10 := by
      have hs := hP.2.2.2.1 31 (by omega)
      simpa only [w32, Nat.reduceSub, p0] using hs
    have pl1 : carry P 1 = 1 := by
      calc
        carry P 1 = (P 0 + carry P 0) / 10 := row_low P 0
        _ = 1 := by
          have pl0 : carry P 0 = 0 := rfl
          rw [p0, pl0]
    have ph31 : carry P (W - 31) = 1 := by
      simpa only [w32, Nat.reduceSub] using pl1
    have u3 : U 31 = 3 := by
      simpa only [p31, ph31, Nat.reduceMod, Nat.reduceAdd] using ue
    exact ⟨pl31, by omega, Or.inl ⟨edge, by omega, u3, p31⟩⟩
  · have room : 31 < V := by omega
    have aSmall : A 31 ≤ 9 := by
      have he : carry A (V - 31) = (A 31 + carry A (V - 32)) / 10 :=
        row_high A V 31 hA room
      rw [hAh31] at he
      omega
    have pe : P 31 = (A 31 + 1) % 10 + 9 := by
      have he : nextColumns A V 31 = (A 31 + carry A 31) % 10 +
          (A 30 + carry A (V - 31)) % 10 :=
        row_grow A V 30 hA room hGrowA
      rw [hAP 31 (by omega), hAl31, hA30, hAh31] at he
      simpa only [Nat.add_zero, Nat.reduceMod] using he
    have ke : carry P (W - 31) = (P 31 + carry P (W - 32)) / 10 :=
      row_high P W 31 hP (by omega)
    obtain ⟨au, pa, low, _high⟩ := lower_mismatch_scalar (A 31) (P 31)
      (carry P (W - 31)) (carry P (W - 32)) (U 31) aSmall
      (row_bit P W (W - 31) hP (Nat.sub_le _ _))
      (row_bit P W (W - 32) hP (Nat.sub_le _ _)) pe ke ue hU31
    have al32 : carry A 32 = 0 := by
      calc
        carry A 32 = (A 31 + carry A 31) / 10 := row_low A 31
        _ = 0 := by rw [hAl31]; exact low
    have matched : Matched A V 31 (A 31) := by
      constructor
      · simp only [hAh31, Nat.mul_zero, Nat.add_zero]
      · simpa only [hAh31] using al32
    have nextRoom := matched_terminal_room A V 31 (A 31) room (by omega) hGrowA matched
    exact ⟨pl31, by omega, Or.inr ⟨by omega, by omega, au, pa, matched⟩⟩

theorem same_u26_nine_one_nine_next_lower_return
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        Matched A V 31 (A 31))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L)) := by
  have current := same_u26_nine_one_nine_excludes_seventeen
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  have rows := current.2
  obtain ⟨_p25, v31, l33, _p28, _p29, _q29, _match29,
    u30, p30, a30, _ah29, _ah30, ah31, al31, t30, uh31,
    ul30, tl30, _rl30, _oldRows⟩ := current.1
  clear current
  have ul31 : carry U 31 = 1 := by
    calc
      carry U 31 = (U 30 + carry U 30) / 10 := row_low U 30
      _ = 1 := by rw [u30, ul30]
  have tl31 : carry (T U L) 31 = 0 := by
    calc
      carry (T U L) 31 = (T U L 30 + carry (T U L) 30) / 10 := row_low (T U L) 30
      _ = 0 := by rw [t30, tl30]
  have eu : (U 31 + carry U (L - 32)) / 10 = 0 := by
    have he : carry U (L - 31) = (U 31 + carry U (L - 32)) / 10 :=
      row_high U L 31 hU (by omega)
    rw [uh31] at he
    exact he.symm
  have et : carry (T U L) (L - 31) =
      (T U L 31 + carry (T U L) (L - 32)) / 10 :=
    row_high (T U L) L 31 hT (by omega)
  have er : carry (R U L) (L - 31) =
      (R U L 31 + carry (R U L) (L - 32)) / 10 :=
    row_high (R U L) L 31 hR (by omega)
  have emitT : T U L 31 = (U 31 + 1) % 10 +
      (U 31 + carry U (L - 32)) % 10 := by
    simpa only [T, ul31] using row_ng U L 31 hU (by omega) hcU
  have emitR : R U L 31 = T U L 31 % 10 +
      (T U L 31 + carry (T U L) (L - 32)) % 10 := by
    simpa only [R, tl31, Nat.add_zero] using row_ng (T U L) L 31 hT (by omega) hcT
  have upperOfZero : ∀ u a : Nat, (u + a) / 10 = 0 → u ≤ 9 := by
    intro u a h
    omega
  have uUpper := upperOfZero (U 31) (carry U (L - 32)) eu
  obtain ⟨pl31, uLower, boundary⟩ := same_lower_boundary_return A P U V W L hA hP
    hWV hLW v31 hGrowA hGrowP hAP hPU hA0 a30 al31 ah31 p30 uUpper
  have support := successor_polarity_support (U 31) (T U L 31) (R U L 31)
    (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))
    (row_bit U L (L - 32) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - 32) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - 32) hR (Nat.sub_le _ _))
    (Nat.le_trans (by decide : (2 : Nat) ≤ 3) uLower) eu emitT emitR
  have noTwo : U 31 ≠ 2 := by
    intro eq
    have bound := uLower
    rw [eq] at bound
    exact (by decide : ¬ ((3 : Nat) ≤ 2)) bound
  have qEighteen : Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9 := by
    intro hq
    rcases rows with first | second
    · obtain ⟨_r, _q, th, rh⟩ := first
      have opts := support.2.1 (et.symm.trans th) (er.symm.trans rh)
      rcases opts with u2 | u3 | u4 | u9
      · exact False.elim (noTwo u2)
      · exact Or.inl u3
      · exact Or.inr (Or.inl u4)
      · exact Or.inr (Or.inr u9)
    · exact False.elim ((by decide : (9 : Nat) ≠ 18) (second.2.1.symm.trans hq))
  have qNine : Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9 := by
    intro hq
    rcases rows with first | second
    · exact False.elim ((by decide : (18 : Nat) ≠ 9) (first.2.1.symm.trans hq))
    · exact support.2.2 (et.symm.trans second.2.2.1) (er.symm.trans second.2.2.2)
  refine ⟨uLower, support.1, pl31, qEighteen, qNine, boundary, ?_⟩
  intro hq
  have noThree : U 31 ≠ 3 := by
    rcases qNine hq with u4 | u5 | u6 | u9
    · exact fun eq => (by decide : (4 : Nat) ≠ 3) (u4.symm.trans eq)
    · exact fun eq => (by decide : (5 : Nat) ≠ 3) (u5.symm.trans eq)
    · exact fun eq => (by decide : (6 : Nat) ≠ 3) (u6.symm.trans eq)
    · exact fun eq => (by decide : (9 : Nat) ≠ 3) (u9.symm.trans eq)
  rcases boundary with edge | interior
  · exact False.elim (noThree edge.2.2.1)
  · exact ⟨interior.1, interior.2.1⟩

#print axioms same_u26_nine_one_nine_next_lower_return
end P196.Research.NormalSixteenLowerWrapSuccessor
