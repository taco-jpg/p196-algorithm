import NormalSixteenEighteenFiveExclusion

namespace P196.Research.NormalSixteenTwelveMatchedReturn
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

open P196.Research.NormalSixteenLowerWrapSuccessor
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NormalSixteenComplementaryEntry

open P196.Research.NormalSixteenEighteenFilter

open P196.Research.NormalSixteenTerminalRoom

open P196.Research.NormalSixteenNineFilter

open P196.Research.NormalSixteenNextAncestor

open P196.Research.NormalSixteenNineReturn
open P196.Research.ComplementaryFutureNineEighteenNine

open P196.Research.NormalSixteenEighteenNineExclusion

open P196.Research.NormalSixteenEighteenAncestors

open P196.Research.NormalSixteenEighteenFutureSupport

open P196.Research.NormalSixteenEighteenFiveExclusion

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

private theorem twelve_zero_row (t r q a b c : Nat)
    (rows : EighteenFutureRows 12 t r q a b c) (notFive : q ≠ 5) :
    t = 4 ∧ r = 10 ∧ q = 0 ∧ a = 0 ∧ b = 1 ∧ c = 0 := by
  unfold EighteenFutureRows at rows
  omega

theorem same_u26_nine_one_nine_twelve_returns_matched
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((((
    (
    (
    (
    (
    (
    (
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
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → EighteenNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      Matched A V 31 (A 31))) ∧
    (Q U L 30 = 9 → NineNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      (Matched A V 32 (P 32 - A 31) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) ∧
      (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ Matched A V 34 (A 34) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1) := by
  have current := same_u26_nine_one_nine_eighteen_excludes_five
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve
  obtain ⟨noFive,v35,l37,twelve⟩ := current.2 q30nine u31nine q32eighteen
  obtain ⟨_q330,_p332,pl340,eu,_ubound⟩ := twelve u33twelve
  obtain ⟨_bh33,_ch33,_bl33,_cl33,_support,rows33⟩ := current.1.2 q30nine u31nine q32eighteen
  obtain ⟨_ulo,_uhi,_sameU,_pl33,_ph33,ports⟩ := current.1.1.2 q30nine u31nine q32eighteen
  clear current _support twelve
  have selected : EighteenFutureRows 12 (T U L 33) (R U L 33) (Q U L 33)
      (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)) := by
    simpa only [u33twelve] using rows33
  obtain ⟨t334,r3310,_qzero,uh340,th341,rh340⟩ :=
    twelve_zero_row _ _ _ _ _ _ selected noFive
  have lower : A 33 = 9 ∧ carry A (V - 34) = 0 ∧ carry A 34 = 1 := by
    rcases ports with lo | mid | hi
    · exact ⟨lo.2.2.1,lo.2.2.2.2.2.1,lo.2.2.2.2.2.2⟩
    · exact False.elim ((by decide : (12 : Nat) ≠ 13) (u33twelve.symm.trans mid.1))
    · exact False.elim ((by decide : (12 : Nat) ≠ 14) (u33twelve.symm.trans hi.1))
  obtain ⟨a339,ah340,al341⟩ := lower
  clear ports rows33 selected noFive
  have ul341 : carry U 34 = 1 := by
    have bit := row_bit U L 33 hU (by omega)
    have he : carry U 34 = (U 33 + carry U 33) / 10 := row_low U 33
    rw [u33twelve] at he
    omega
  have tl340 : carry (T U L) 34 = 0 := by
    have bit := row_bit (T U L) L 33 hT (by omega)
    calc
      carry (T U L) 34 = (T U L 33 + carry (T U L) 33) / 10 := row_low (T U L) 33
      _ = 0 := by rw [t334]; exact Nat.div_eq_of_lt (by omega)
  have rl341 : carry (R U L) 34 = 1 := by
    have bit := row_bit (R U L) L 33 hR (by omega)
    have he : carry (R U L) 34 = (R U L 33 + carry (R U L) 33) / 10 := row_low (R U L) 33
    rw [r3310] at he
    omega
  have ub35 := row_bit U L (L - 35) hU (Nat.sub_le _ _)
  have tb35 := row_bit (T U L) L (L - 35) hT (Nat.sub_le _ _)
  have rb35 := row_bit (R U L) L (L - 35) hR (Nat.sub_le _ _)
  have highU : (U 34 + carry U (L - 35)) / 10 = 0 := by
    have he : carry U (L - 34) = (U 34 + carry U (L - 35)) / 10 := row_high U L 34 hU (by omega)
    exact he.symm.trans uh340
  have highT : (T U L 34 + carry (T U L) (L - 35)) / 10 = 1 := by
    have he : carry (T U L) (L - 34) = (T U L 34 + carry (T U L) (L - 35)) / 10 := row_high (T U L) L 34 hT (by omega)
    exact he.symm.trans th341
  have highR : (R U L 34 + carry (R U L) (L - 35)) / 10 = 0 := by
    have he : carry (R U L) (L - 34) = (R U L 34 + carry (R U L) (L - 35)) / 10 := row_high (R U L) L 34 hR (by omega)
    exact he.symm.trans rh340
  have et : T U L 34 = (U 34 + 1) % 10 + (U 34 + carry U (L - 35)) % 10 := by
    have he : T U L 34 = (U 34 + carry U 34) % 10 + (U 34 + carry U (L - 35)) % 10 := row_ng U L 34 hU (by omega) hcU
    simpa only [ul341] using he
  have er : R U L 34 = T U L 34 % 10 + (T U L 34 + carry (T U L) (L - 35)) % 10 := by
    have he : R U L 34 = (T U L 34 + carry (T U L) 34) % 10 + (T U L 34 + carry (T U L) (L - 35)) % 10 := row_ng (T U L) L 34 hT (by omega) hcT
    simpa only [tl340,Nat.add_zero] using he
  have support := successor_polarity_support (U 34) (T U L 34) (R U L 34)
    (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35))
    ub35 tb35 rb35 (by omega) highU et er
  have uBound : U 34 ≤ 9 := support.1
  have uChoices : U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9 := support.2.2 highT highR
  clear support et er highU highT highR
  have aSmall : A 34 ≤ 9 := by
    have he : carry A (V - 34) = (A 34 + carry A (V - 35)) / 10 := row_high A V 34 hA (by omega)
    rw [ah340] at he
    omega
  have pe : P 34 = (A 34 + 1) % 10 + 9 := by
    have he : nextColumns A V 34 = (A 34 + carry A 34) % 10 +
        (A 33 + carry A (V - 34)) % 10 := row_grow A V 33 hA (by omega) hGrowA
    rw [hAP 34 (by omega),al341,a339,ah340] at he
    simpa only [Nat.add_zero,Nat.reduceMod] using he
  have ke : carry P (W - 34) = (P 34 + carry P (W - 35)) / 10 := row_high P W 34 hP (by omega)
  obtain ⟨au,pa,low,ph341⟩ := lower_mismatch_scalar (A 34) (P 34)
    (carry P (W - 34)) (carry P (W - 35)) (U 34) aSmall
    (row_bit P W (W - 34) hP (Nat.sub_le _ _))
    (row_bit P W (W - 35) hP (Nat.sub_le _ _)) pe ke eu uBound
  have al350 : carry A 35 = 0 := by
    calc
      carry A 35 = (A 34 + carry A 34) / 10 := row_low A 34
      _ = 0 := by rw [al341]; exact low
  have matched : Matched A V 34 (A 34) := by
    constructor
    · simp only [ah340,Nat.mul_zero,Nat.add_zero]
    · simpa only [ah340] using al350
  have room := matched_terminal_room A V 34 (A 34) (by omega) (by omega) hGrowA matched
  have pl351 : carry P 35 = 1 := by
    have he : carry P 35 = (P 34 + carry P 34) / 10 := row_low P 34
    rw [pl340,Nat.add_zero] at he
    omega
  exact ⟨uChoices,au,pa,matched,by omega,by omega,ul341,tl340,rl341,ph341,al350,pl351⟩

#print axioms same_u26_nine_one_nine_twelve_returns_matched
end P196.Research.NormalSixteenTwelveMatchedReturn
