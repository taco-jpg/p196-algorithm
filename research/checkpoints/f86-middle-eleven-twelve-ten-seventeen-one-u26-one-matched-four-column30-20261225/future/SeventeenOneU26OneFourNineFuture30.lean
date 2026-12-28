import P196.Foundations.LychrelDigitSums
namespace P196.Research.SeventeenOneU26OneFourNineFuture30
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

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

private theorem bit_small_div (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := Nat.div_eq_of_lt (by omega)

private theorem nine_bit_div (b : Nat) (hb : b ≤ 1) : (9 + b) / 10 = b := by omega

private def bPrev (q x : Nat) : Nat := 13 + (q + x) / 10
private def bNext (q x : Nat) : Nat := q % 10 + (9 + (q + x) / 10) % 10
private def cPrev (q x y : Nat) : Nat :=
  (bPrev q x + 1) % 10 + (bPrev q x + (bNext q x + y) / 10) % 10
private def cNext (q x y : Nat) : Nat := (bNext q x + 1) % 10 + (bNext q x + y) % 10

private theorem finite_future : ∀ (q : Fin 19) (x y z : Fin 2),
    cPrev q.val x.val y.val % 10 +
      (cPrev q.val x.val y.val + (cNext q.val x.val y.val + z.val) / 10) % 10 ≤ 9 →
    (cNext q.val x.val y.val + cPrev q.val x.val y.val / 10) % 10 +
      (cNext q.val x.val y.val + z.val) % 10 ≤ 9 →
    q.val = 9 ∨ (14 ≤ q.val ∧ q.val ≤ 16) := by
  decide

private theorem future_scalar (q x y z : Nat) (hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (h0 : cPrev q x y % 10 + (cPrev q x y + (cNext q x y + z) / 10) % 10 ≤ 9)
    (h1 : (cNext q x y + cPrev q x y / 10) % 10 + (cNext q x y + z) % 10 ≤ 9) :
    q = 9 ∨ (14 ≤ q ∧ q ≤ 16) :=
  finite_future ⟨q,Nat.lt_succ_of_le hq⟩ ⟨x,Nat.lt_succ_of_le hx⟩
    ⟨y,Nat.lt_succ_of_le hy⟩ ⟨z,Nat.lt_succ_of_le hz⟩ h0 h1

private theorem mid_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) : (13 + a + b) / 10 = 1 := by omega

theorem future_sixteen_four_nine_next (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hq27 : q 27 = 16) (hq28 : q 28 = 4) (hq29 : q 29 = 9)
    (ql28 : carry q 28 = 1) (bl28 : carry (nextColumns q L) 28 = 0)
    (cl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) :
    q 30 = 9 ∨ (14 ≤ q 30 ∧ q 30 ≤ 16) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change carry B 28 = 0 at bl28
  change carry C 28 = 1 at cl28
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have h28 : 28 < L := Nat.lt_of_lt_of_le (by decide : 28 < 31) hL
  have h29 : 29 < L := Nat.lt_of_lt_of_le (by decide : 29 < 31) hL
  have h30 : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 31) hL
  have qb29 := row_bit q L (L - 29) hq (Nat.sub_le L 29)
  have qb30 := row_bit q L (L - 30) hq (Nat.sub_le L 30)
  have qb31 := row_bit q L (L - 31) hq (Nat.sub_le L 31)
  have bb30 := row_bit B (L + 1) ((L + 1) - 30) hB (Nat.sub_le (L + 1) 30)
  have bb31 := row_bit B (L + 1) ((L + 1) - 31) hB (Nat.sub_le (L + 1) 31)
  have cb31 := row_bit C (L + 1) ((L + 1) - 31) hC (Nat.sub_le (L + 1) 31)
  have qh28 : carry q (L - 28) = 0 := by
    rw [row_high q L 28 hq h28,hq28]
    exact bit_small_div 4 _ (by decide) qb29
  have b28 : B 28 = 11 := by simpa only [hq28,ql28,hq27,qh28] using row_grow q L 27 hq h28 hg
  have ql29 : carry q 29 = 0 := by rw [row_low q 28,hq28,ql28]
  have bl29 : carry B 29 = 1 := by rw [row_low B 28,b28,bl28]
  have qh29 : carry q (L - 29) = carry q (L - 30) := by
    rw [row_high q L 29 hq h29,hq29]
    exact nine_bit_div _ qb30
  have b29simple : B 29 = 13 + carry q (L - 30) := by
    have he := row_grow q L 28 hq h29 hg
    rw [hq29,ql29,hq28,qh29] at he
    have hm : 4 + carry q (L - 30) < 10 := by omega
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.mod_eq_of_lt hm,← Nat.add_assoc,Nat.reduceAdd] using he
  have bh29 : carry B ((L + 1) - 29) = 1 := by
    rw [row_high B (L + 1) 29 hB (Nat.lt.step h29),b29simple]
    exact mid_div _ _ qb30 bb30
  have c28 : C 28 = 3 := by simpa only [b28,bl28,bh29] using row_ng B (L + 1) 28 hB (Nat.lt.step h28) hcB
  have cl29 : carry C 29 = 0 := by rw [row_low C 28,c28,cl28]
  have ql30 : carry q 30 = 0 := by rw [row_low q 29,hq29,ql29]
  have bl30 : carry B 30 = 1 := by
    rw [row_low B 29,b29simple,bl29]
    exact mid_div _ 1 qb30 (by decide)
  have qh30 : carry q (L - 30) = (q 30 + carry q (L - 31)) / 10 := row_high q L 30 hq h30
  have b29 : B 29 = bPrev (q 30) (carry q (L - 31)) := by
    dsimp only [bPrev]
    rw [← qh30]
    exact b29simple
  have b30 : B 30 = bNext (q 30) (carry q (L - 31)) := by
    dsimp only [bNext]
    rw [← qh30]
    simpa only [ql30,hq29,Nat.add_zero] using row_grow q L 29 hq h30 hg
  have bh30 : carry B ((L + 1) - 30) = (B 30 + carry B ((L + 1) - 31)) / 10 :=
    row_high B (L + 1) 30 hB (Nat.lt.step h30)
  have c29 : C 29 = cPrev (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) := by
    dsimp only [cPrev]
    rw [← b29,← b30,← bh30]
    simpa only [bl29] using row_ng B (L + 1) 29 hB (Nat.lt.step h29) hcB
  have c30 : C 30 = cNext (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) := by
    dsimp only [cNext]
    rw [← b30]
    simpa only [bl30] using row_ng B (L + 1) 30 hB (Nat.lt.step h30) hcB
  have cl30 : carry C 30 = C 29 / 10 := by rw [row_low C 29,cl29,Nat.add_zero]
  have ch30 : carry C ((L + 1) - 30) = (C 30 + carry C ((L + 1) - 31)) / 10 :=
    row_high C (L + 1) 30 hC (Nat.lt.step h30)
  have hd29 : C 29 % 10 + (C 29 + carry C ((L + 1) - 30)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 29 hC (Nat.lt.step h29) hcC
    simp only [cl29,Nat.add_zero] at he
    rw [← he]
    exact hsmall 29 (Nat.lt.step h29)
  have hd30 : (C 30 + C 29 / 10) % 10 + (C 30 + carry C ((L + 1) - 31)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 30 hC (Nat.lt.step h30) hcC
    rw [cl30] at he
    rw [← he]
    exact hsmall 30 (Nat.lt.step h30)
  apply future_scalar (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) (carry C ((L + 1) - 31))
    (hq.2.2.1 30 h30) qb31 bb31 cb31
  · rw [← c29,← c30,← ch30]
    exact hd29
  · rw [← c29,← c30]
    exact hd30

#print axioms future_sixteen_four_nine_next
end P196.Research.SeventeenOneU26OneFourNineFuture30
