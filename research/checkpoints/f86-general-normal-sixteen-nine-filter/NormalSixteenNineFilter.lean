import NormalSixteenTerminalRoom

namespace P196.Research.NormalSixteenNineFilter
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

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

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

def NineNextRows (u t r q a b c : Nat) : Prop :=
  (u = 4 ∧ t = 10 ∧ r = 0 ∧ q = 1 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 4 ∧ t = 10 ∧ r = 0 ∧ q = 2 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 4 ∧ t = 10 ∧ r = 1 ∧ q = 4 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 5 ∧ t = 11 ∧ r = 2 ∧ q = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 5 ∧ t = 11 ∧ r = 2 ∧ q = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 5 ∧ t = 11 ∧ r = 3 ∧ q = 7 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 5 ∧ t = 12 ∧ r = 4 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 5 ∧ t = 12 ∧ r = 4 ∧ q = 10 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 5 ∧ t = 12 ∧ r = 5 ∧ q = 11 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 6 ∧ t = 13 ∧ r = 6 ∧ q = 13 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 6 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  ((u = 4 ∨ u = 9) ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0)

private theorem nine_bad_next_small_output (n e b c x y z w d f : Nat)
    (hn : n = 3 ∨ n = 8 ∨ n = 12 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18)
    (he : e ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = 6 + (n + e) / 10)
    (hy : y = (n + 1) % 10 + (9 + (n + e) / 10) % 10)
    (hz : z = x % 10 + (x + (y + b) / 10) % 10)
    (hw : w = y % 10 + (y + b) % 10)
    (hd : d = (z + 1) % 10 + (z + (w + c) / 10) % 10)
    (hf : f = (w + 1) % 10 + (w + c) % 10)
    (hdsmall : d ≤ 9) (hfsmall : f ≤ 9) : False := by
  have ee : e = 0 ∨ e = 1 := by
    clear hn hb hc hx hy hz hw hd hf hdsmall hfsmall
    omega
  have bb : b = 0 ∨ b = 1 := by
    clear hn he hc hx hy hz hw hd hf hdsmall hfsmall ee
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hn he hb hx hy hz hw hd hf hdsmall hfsmall ee bb
    omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ee with rfl | rfl <;> rcases bb with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst x y z w d f <;> simp at hdsmall hfsmall

private theorem nine_next_row_scalar (u t r q a b c : Nat)
    (hu : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hhU : (u + a) / 10 = 0) (hhT : (t + b) / 10 = 1) (hhR : (r + c) / 10 = 0)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (he : q ≠ 3 ∧ q ≠ 8 ∧ q ≠ 12 ∧ q ≠ 14 ∧ q ≠ 15 ∧ q ≠ 16 ∧ q ≠ 17 ∧ q ≠ 18) :
    NineNextRows u t r q a b c := by
  have aa : a = 0 ∨ a = 1 := by
    clear hu hb hc hhU hhT hhR ht hr hq he
    omega
  have bb : b = 0 ∨ b = 1 := by
    clear hu ha hc hhU hhT hhR ht hr hq he aa
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hu ha hb hhU hhT hhR ht hr hq he aa bb
    omega
  rcases hu with rfl | rfl | rfl | rfl <;> rcases aa with rfl | rfl <;>
    rcases bb with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp [NineNextRows] at hhU hhT hhR he ⊢

theorem future_nine_excludes_bad_next
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 33 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L 28) (h29 : q 29 = 16) (h30 : q 30 = 9) :
    q 31 ≠ 3 ∧ q 31 ≠ 8 ∧ q 31 ≠ 12 ∧ q 31 ≠ 14 ∧
      q 31 ≠ 15 ∧ q 31 ≠ 16 ∧ q 31 ≠ 17 ∧ q 31 ≠ 18 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change (∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9) at hsmall
  change q 28 = 9 ∧ carry q 28 = 0 ∧ carry q (L - 28) = 1 ∧
    B 28 = 9 ∧ carry B 28 = 1 ∧ carry C 28 = 0 at hFrame
  obtain ⟨q28, ql28, qh28, b28, bl28, cl28⟩ := hFrame
  have bitNine : ∀ b : Nat, b ≤ 1 → (9 + b) / 10 = b := by
    intro b hb
    omega
  have modSixteen : ∀ b : Nat, b ≤ 1 → (16 + b) % 10 = 6 + b := by
    intro b hb
    omega
  have sixSmall : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → 6 + a + b < 10 := by
    intro a b ha hb
    omega
  have qh29 : carry q (L - 29) = 1 := by
    have he : carry q (L - 28) = (q 28 + carry q (L - 29)) / 10 :=
      row_high q L 28 hq (by omega)
    rw [qh28, q28, bitNine _ (row_bit q L (L - 29) hq (Nat.sub_le _ _))] at he
    exact he.symm
  have ql29 : carry q 29 = 0 := by rw [row_low q 28, q28, ql28]
  have ql30 : carry q 30 = 1 := by rw [row_low q 29, h29, ql29]
  have ql31 : carry q 31 = 1 := by rw [row_low q 30, h30, ql30]
  have b29 : B 29 = 6 := by
    have he := row_grow q L 28 hq (by omega) hg
    simpa only [B, h29, ql29, q28, qh29] using he
  have bl29 : carry B 29 = 1 := by rw [row_low B 28, b28, bl28]
  have bl30 : carry B 30 = 0 := by rw [row_low B 29, b29, bl29]
  have qb31 := row_bit q L (L - 31) hq (Nat.sub_le _ _)
  have qh30 : carry q (L - 30) = carry q (L - 31) := by
    have he : carry q (L - 30) = (q 30 + carry q (L - 31)) / 10 :=
      row_high q L 30 hq (by omega)
    rw [h30, bitNine _ qb31] at he
    exact he
  have b30 : B 30 = 6 + carry q (L - 31) := by
    have he := row_grow q L 29 hq (by omega) hg
    simp only [h30, ql30, h29, qh30, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at he
    rw [modSixteen _ qb31] at he
    exact he
  have bl31 : carry B 31 = 0 := by
    calc
      carry B 31 = (B 30 + carry B 30) / 10 := row_low B 30
      _ = 0 := by
        rw [b30, bl30, Nat.add_zero]
        exact Nat.div_eq_of_lt (sixSmall _ 0 qb31 (by decide))
  have bb31 := row_bit B (L + 1) ((L + 1) - 31) hB (Nat.sub_le _ _)
  have bh30 : carry B ((L + 1) - 30) = 0 := by
    have he : carry B ((L + 1) - 30) =
        (B 30 + carry B ((L + 1) - 31)) / 10 := row_high B (L + 1) 30 hB (by omega)
    rw [b30] at he
    rw [Nat.div_eq_of_lt (sixSmall _ _ qb31 bb31)] at he
    exact he
  have bh29 : carry B ((L + 1) - 29) = 0 := by
    have he : carry B ((L + 1) - 29) =
        (B 29 + carry B ((L + 1) - 30)) / 10 := row_high B (L + 1) 29 hB (by omega)
    simpa only [b29, bh30] using he
  have c28 : C 28 = 9 := by
    have he := row_ng B (L + 1) 28 hB (by omega) hB0
    simpa only [C, b28, bl28, bh29] using he
  have cl29 : carry C 29 = 0 := by rw [row_low C 28, c28, cl28]
  have c29 : C 29 = 13 := by
    have he := row_ng B (L + 1) 29 hB (by omega) hB0
    simpa only [C, b29, bl29, bh30] using he
  have cl30 : carry C 30 = 1 := by rw [row_low C 29, c29, cl29]
  have c30 : C 30 = 12 + 2 * carry q (L - 31) + carry B ((L + 1) - 31) := by
    have he := row_ng B (L + 1) 30 hB (by omega) hB0
    simp only [b30, bl30, Nat.add_zero, Nat.reduceAdd] at he
    have first : 6 + carry q (L - 31) < 10 := by
      simpa only [Nat.add_zero] using sixSmall _ 0 qb31 (by decide)
    rw [Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt (sixSmall _ _ qb31 bb31)] at he
    dsimp only [C]
    omega
  have cl31 : carry C 31 = 1 := by
    rw [row_low C 30, c30, cl30]
    have scalar : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → (12 + 2 * a + b + 1) / 10 = 1 := by
      intro a b ha hb
      omega
    exact scalar _ _ qb31 bb31
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have impossible : q 31 = 3 ∨ q 31 = 8 ∨ q 31 = 12 ∨ q 31 = 14 ∨
      q 31 = 15 ∨ q 31 = 16 ∨ q 31 = 17 ∨ q 31 = 18 → False := by
    intro hbad
    have qh31 : carry q (L - 31) = (q 31 + carry q (L - 32)) / 10 :=
      row_high q L 31 hq (by omega)
    have b30eq : B 30 = 6 + (q 31 + carry q (L - 32)) / 10 := by
      simpa only [qh31] using b30
    have b31eq : B 31 = (q 31 + 1) % 10 + (9 + (q 31 + carry q (L - 32)) / 10) % 10 := by
      have he := row_grow q L 30 hq (by omega) hg
      simpa only [B,ql31,h30,qh31] using he
    have bh31 : carry B ((L + 1) - 31) =
        (B 31 + carry B ((L + 1) - 32)) / 10 :=
      row_high B (L + 1) 31 hB (by omega)
    have ch31 : carry C ((L + 1) - 31) =
        (C 31 + carry C ((L + 1) - 32)) / 10 :=
      row_high C (L + 1) 31 hC (by omega)
    have c30eq : C 30 = B 30 % 10 + (B 30 + (B 31 + carry B ((L + 1) - 32)) / 10) % 10 := by
      simpa only [C,bl30,Nat.add_zero,bh31] using row_ng B (L + 1) 30 hB (by omega) hB0
    have c31eq : C 31 = B 31 % 10 + (B 31 + carry B ((L + 1) - 32)) % 10 := by
      simpa only [C,bl31,Nat.add_zero] using row_ng B (L + 1) 31 hB (by omega) hB0
    have d30eq : nextColumns C (L + 1) 30 =
        (C 30 + 1) % 10 + (C 30 + (C 31 + carry C ((L + 1) - 32)) / 10) % 10 := by
      simpa only [cl30,ch31] using row_ng C (L + 1) 30 hC (by omega) hC0
    have d31eq : nextColumns C (L + 1) 31 =
        (C 31 + 1) % 10 + (C 31 + carry C ((L + 1) - 32)) % 10 := by
      simpa only [cl31] using row_ng C (L + 1) 31 hC (by omega) hC0
    exact nine_bad_next_small_output (q 31) (carry q (L - 32))
      (carry B ((L + 1) - 32)) (carry C ((L + 1) - 32))
      (B 30) (B 31) (C 30) (C 31) (nextColumns C (L + 1) 30) (nextColumns C (L + 1) 31)
      hbad (row_bit q L (L - 32) hq (Nat.sub_le _ _))
      (row_bit B (L + 1) ((L + 1) - 32) hB (Nat.sub_le _ _))
      (row_bit C (L + 1) ((L + 1) - 32) hC (Nat.sub_le _ _))
      b30eq b31eq c30eq c31eq d30eq d31eq (hsmall 30 (by omega)) (hsmall 31 (by omega))
  exact ⟨fun h => impossible (Or.inl h),
    fun h => impossible (Or.inr (Or.inl h)),
    fun h => impossible (Or.inr (Or.inr (Or.inl h))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    fun h => impossible (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))⟩

theorem same_u26_nine_one_nine_nine_next_rows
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
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))) := by
  have current := same_u26_nine_one_nine_has_next_room
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine
  obtain ⟨_ulo,_uhi,_pl31,_eighteenSupport,nineSupport,_ancestor,_nineRoom⟩ := current.1.1.1.2
  have u31cases := nineSupport q30nine
  obtain ⟨_p25,_v31,l33,_p28,_p29,q2916,_match29,u30,_p30,_a30,
    _ah29,_ah30,_ah31,_al31,t30,uh31,ul30,tl30,rl30,_oldRows⟩ := current.1.1.1.1.1
  have selected : R U L 30 = 9 ∧ carry (T U L) (L - 31) = 1 ∧
      carry (R U L) (L - 31) = 0 := by
    rcases current.1.1.1.1.2 with eighteen | nine
    · exact False.elim ((by decide : (18 : Nat) ≠ 9) (eighteen.2.1.symm.trans q30nine))
    · exact ⟨nine.1,nine.2.2.1,nine.2.2.2⟩
  obtain ⟨r30,th31,rh31⟩ := selected
  clear current
  obtain ⟨_v30,_l32,_p28old,_al29,state28,_ancestors,_ports⟩ :=
    same_u26_nine_u28_one_complete_successor
      A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne
  have frame28 : Frame (Q U L) L 28 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,frame⟩ := state28
    exact frame
  clear state28 _ports _ancestors
  have exclusions := future_nine_excludes_bad_next (Q U L) L hQ hB l33 hcQ hcB hcC
    hsmall frame28 q2916 q30nine
  have ul31 : carry U 31 = 1 := by
    calc
      carry U 31 = (U 30 + carry U 30) / 10 := row_low U 30
      _ = 1 := by rw [u30,ul30]
  have tl31 : carry (T U L) 31 = 0 := by
    calc
      carry (T U L) 31 = (T U L 30 + carry (T U L) 30) / 10 := row_low (T U L) 30
      _ = 0 := by rw [t30,tl30]
  have rl31 : carry (R U L) 31 = 1 := by
    calc
      carry (R U L) 31 = (R U L 30 + carry (R U L) 30) / 10 := row_low (R U L) 30
      _ = 1 := by rw [r30,rl30]
  have highU : (U 31 + carry U (L - 32)) / 10 = 0 := by
    have he := row_high U L 31 hU (by omega)
    simpa only [uh31] using he.symm
  have highT : (T U L 31 + carry (T U L) (L - 32)) / 10 = 1 := by
    have he := row_high (T U L) L 31 hT (by omega)
    simpa only [th31] using he.symm
  have highR : (R U L 31 + carry (R U L) (L - 32)) / 10 = 0 := by
    have he := row_high (R U L) L 31 hR (by omega)
    simpa only [rh31] using he.symm
  have emitT : T U L 31 = (U 31 + 1) % 10 + (U 31 + carry U (L - 32)) % 10 := by
    simpa only [T,ul31] using row_ng U L 31 hU (by omega) hcU
  have emitR : R U L 31 = T U L 31 % 10 + (T U L 31 + carry (T U L) (L - 32)) % 10 := by
    simpa only [R,tl31,Nat.add_zero] using row_ng (T U L) L 31 hT (by omega) hcT
  have emitQ : Q U L 31 = (R U L 31 + 1) % 10 + (R U L 31 + carry (R U L) (L - 32)) % 10 := by
    simpa only [Q,rl31] using row_ng (R U L) L 31 hR (by omega) hcR
  exact nine_next_row_scalar (U 31) (T U L 31) (R U L 31) (Q U L 31)
    (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))
    u31cases (row_bit U L (L - 32) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - 32) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - 32) hR (Nat.sub_le _ _)) highU highT highR emitT emitR emitQ exclusions

#print axioms future_nine_excludes_bad_next
#print axioms same_u26_nine_one_nine_nine_next_rows
end P196.Research.NormalSixteenNineFilter
