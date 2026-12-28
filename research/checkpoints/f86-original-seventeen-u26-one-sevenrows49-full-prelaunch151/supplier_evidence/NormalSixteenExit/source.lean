import UniformOneBoundary

namespace P196.Research.NormalSixteenExit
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

def SixteenExitRows (r q b c : Nat) : Prop :=
  (r = 8 ∧ q = 17 ∧ b = 0 ∧ c = 0) ∨
  (r = 8 ∧ q = 18 ∧ b = 0 ∧ c = 1) ∨
  (r = 9 ∧ q = 9 ∧ b = 1 ∧ c = 0)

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

private theorem sixteen_next_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 0)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10) :
    10 ≤ u ∧ u ≤ 12 ∧ (u = 12 → t = 4 ∧ a = 0 ∧ SixteenExitRows r q b c) := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨
      u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear hb hc hth hrh ht hr hq
    omega
  have ac : a = 0 ∨ a = 1 := by
    clear hu hb hc huh hth hrh ht hr hq uc
    omega
  have bc : b = 0 ∨ b = 1 := by
    clear hu ha hc huh hth hrh ht hr hq uc ac
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hu ha hb huh hth hrh ht hr hq uc ac bc
    omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [SixteenExitRows]

private theorem sixteen_ancestor_scalar (base a low alpha beta delta p u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hp : p ≤ 9)
    (hBase : base = 3 ∨ base = 5) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer base a low alpha beta delta p)
    (hU : u = (p + 1) % 10 + 9) (hulo : 10 ≤ u) (huhi : u ≤ 12) :
    base = 3 ∧ u = 12 ∧ p = 2 ∧ a = 9 ∧ alpha = 1 ∧
      beta = 0 ∧ delta = 0 ∧ low = 1 := by
  have lower : 9 * beta ≤ a := by
    clear hp hBase hTransfer hU hulo huhi
    omega
  have pSmall : p ≤ 2 := by
    clear ha hd hBase hBack hTransfer lower
    omega
  rcases hTransfer with normal | lowerWrap | upperWrap
  · have balance := normal.1
    omega
  · obtain ⟨a9, alpha1, beta0, delta0, low1, pbase⟩ := lowerWrap
    have base3 : base = 3 := by omega
    have p2 : p = 2 := by omega
    have u12 : u = 12 := by simpa only [p2] using hU
    exact ⟨base3, u12, p2, a9, alpha1, beta0, delta0, low1⟩
  · have impossible := upperWrap.2.2.2.2.2
    omega

theorem same_normal_sixteen_exit
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0)
    (hA0 : A 0 ≤ 9) (hBase : base = 3 ∨ base = 5)
    (hMatch : Matched A V i base)
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hUi : U i = 9) (hTi : T U L i = 9) (hRi : R U L i = 18)
    (_hQi : Q U L i = 16)
    (hUl : carry U i = 0) (hTl : carry (T U L) i = 0)
    (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 0)
    (hRh : carry (R U L) (L - (i + 1)) = 0) :
    i + 1 < V ∧ base = 3 ∧ U (i + 1) = 12 ∧ P (i + 1) = 2 ∧ A (i + 1) = 9 ∧
    carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
    carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
    T U L (i + 1) = 4 ∧ carry U (L - (i + 2)) = 0 ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 1 ∧
    SixteenExitRows (R U L (i + 1)) (Q U L (i + 1))
      (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
  have room := matched_terminal_room A V i base hi hA0 hGrowA hMatch
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, hUi, hUl]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, hTi, hTl]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, hRi, hRl]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU (by omega)
    rw [hUh] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 0 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [hTh] at he
    exact he.symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 0 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [hRh] at he
    exact he.symm
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  obtain ⟨ulo, uhi, refineT⟩ := sixteen_next_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) (by omega))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ
  have transfer := same_matched_ancestor_transfer A P V i base hA room hGrowA hAP
    (by omega) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA room
  have backP : 0 = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    have he := row_high P W (i + 1) hP (by omega)
    rw [hPh] at he
    exact he
  have pSmall : P (i + 1) ≤ 9 := by omega
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, hPl, hPh] at he
    exact he
  obtain ⟨base3, u12, p2, a9, alpha1, beta0, delta0, low1⟩ := sixteen_ancestor_scalar
    base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
    (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) (U (i + 1))
    (hA.2.2.1 (i + 1) room) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    pSmall hBase backA transfer emitU ulo uhi
  obtain ⟨t4, uh0, rows⟩ := refineT u12
  exact ⟨room, base3, u12, p2, a9, alpha1, beta0, delta0, low1,
    t4, uh0, ulNext, tlNext, rlNext, rows⟩

theorem same_u26_nine_one_nine_forces_twelve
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
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) := by
  obtain ⟨v30, l32, p28, _, state28, _, ports29⟩ :=
    same_u26_nine_u28_one_complete_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne
  have normal : P 29 = 9 ∧ Q U L 29 = 16 ∧ carry A 30 = carry A (V - 29) ∧
      ((P 25 = 2 ∧ A 29 = 5 + 9 * carry A (V - 29)) ∨
       (P 25 = 11 ∧ A 29 = 3 + 9 * carry A (V - 29))) := by
    rcases ports29 with h | h | h
    · exact h.2
    · exact False.elim ((by decide : (9 : Nat) ≠ 13) (hNine.symm.trans h.2.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.2.1))
  obtain ⟨p29, q29, al30, cases29⟩ := normal
  obtain ⟨rows29, ul29, tl29, rl29, _⟩ := same_one_frame_next_rows U L 28 hU hT hR hQ hB
    (by omega) hcU hcT hcR hcQ hcB hcC hsmall state28
  have chosen29 : T U L 29 = 9 ∧ R U L 29 = 18 ∧ Q U L 29 = 16 ∧
      carry U (L - 30) = 1 ∧ carry (T U L) (L - 30) = 0 ∧
      carry (R U L) (L - 30) = 0 := by
    rcases rows29 with h | h | h | h | h | h
    · exact h.2
    · exact False.elim ((by decide : (9 : Nat) ≠ 12) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 13) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.1))
    · exact False.elim ((by decide : (9 : Nat) ≠ 14) (hNine.symm.trans h.1))
  obtain ⟨t29, r29, _, uh30, th30, rh30⟩ := chosen29
  clear ports29 rows29 state28
  have p27 : P 27 = 11 :=
    (same_u26_nine_enters_uniform_phase A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26).2.2.1
  have pl28 : carry P 28 = 1 := by
    have bit := row_bit P W 27 hP (by omega)
    rw [row_low P 27, p27]
    omega
  have pl29 : carry P 29 = 1 := by rw [row_low P 28, p28, pl28]
  have pl30 : carry P 30 = 1 := by rw [row_low P 29, p29, pl29]
  have ph29 : carry P (W - 29) = 0 := by
    have bit := row_bit P W (W - 29) hP (Nat.sub_le _ _)
    have he : U 29 = (P 29 + carry P 29) % 10 +
        (P 28 + carry P (W - 29)) % 10 := by
      have e := row_grow P W 28 hP (by omega) hGrowP
      rw [hPU 29 (by omega)] at e
      exact e
    rw [hNine, p29, pl29, p28] at he
    omega
  have ph30 : carry P (W - 30) = 0 := by
    have bit := row_bit P W (W - 30) hP (Nat.sub_le _ _)
    have he : carry P (W - 29) = (P 29 + carry P (W - 30)) / 10 := row_high P W 29 hP (by omega)
    rw [ph29, p29] at he
    omega
  have a0 : A 0 ≤ 9 := by simpa only [hA0] using (Nat.le_refl 9)
  rcases cases29 with ⟨p25two, a5⟩ | ⟨p25eleven, a3⟩
  · have match29 : Matched A V 29 5 := ⟨a5, al30⟩
    have impossible := same_normal_sixteen_exit A P U V W L 29 5 hA hP hU hT hR
      hWV hLW (by omega) hGrowA hGrowP hAP hPU hcU hcT hcR a0 (Or.inr rfl)
      match29 p29 pl30 ph30 hNine t29 r29 q29 ul29 tl29 rl29 uh30 th30 rh30
    exact False.elim ((by decide : (5 : Nat) ≠ 3) impossible.2.1)
  · have match29 : Matched A V 29 3 := ⟨a3, al30⟩
    obtain ⟨room, _, u12, p2, a9, alpha1, beta0, delta0, low1,
        t4, uh0, ul0, tl0, rl1, rows⟩ := same_normal_sixteen_exit A P U V W L 29 3 hA hP hU hT hR
      hWV hLW (by omega) hGrowA hGrowP hAP hPU hcU hcT hcR a0 (Or.inl rfl)
      match29 p29 pl30 ph30 hNine t29 r29 q29 ul29 tl29 rl29 uh30 th30 rh30
    exact ⟨p25eleven, by omega, by omega, p28, p29, q29, match29,
      u12, p2, a9, alpha1, beta0, delta0, low1, t4, uh0, ul0, tl0, rl1, rows⟩

#print axioms same_normal_sixteen_exit
#print axioms same_u26_nine_one_nine_forces_twelve
end P196.Research.NormalSixteenExit
