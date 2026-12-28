import P196.Foundations.LychrelDigitSums
namespace P196.Research.SeventeenOneU26OneFourFutureTails30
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

private def qb30 (z a : Nat) := (z + a) / 10
private def qb29 (w z a : Nat) := (w + qb30 z a) / 10
private def qb28 (v w z a : Nat) := (v + qb29 w z a) / 10
private def ql29 (v : Nat) := (v + 1) / 10
private def ql30 (v w : Nat) := (w + ql29 v) / 10
private def bn28 (v w z a : Nat) := (v + 1) % 10 + (16 + qb28 v w z a) % 10
private def bn29 (v w z a : Nat) := (w + ql29 v) % 10 + (v + qb29 w z a) % 10
private def bn30 (v w z a : Nat) := (z + ql30 v w) % 10 + (w + qb30 z a) % 10
private def cn28 (v w z a b : Nat) := bn28 v w z a % 10 +
  (bn28 v w z a + (bn29 v w z a + (bn30 v w z a + b) / 10) / 10) % 10
private def cn29 (v w z a b : Nat) := (bn29 v w z a + bn28 v w z a / 10) % 10 +
  (bn29 v w z a + (bn30 v w z a + b) / 10) % 10
private def cn30 (v w z a b : Nat) := (bn30 v w z a + (bn29 v w z a + bn28 v w z a / 10) / 10) % 10 +
  (bn30 v w z a + b) % 10
private def dn28 (v w z a b c : Nat) := (cn28 v w z a b + 1) % 10 +
  (cn28 v w z a b + (cn29 v w z a b + (cn30 v w z a b + c) / 10) / 10) % 10
private def dn29 (v w z a b c : Nat) := (cn29 v w z a b + (cn28 v w z a b + 1) / 10) % 10 +
  (cn29 v w z a b + (cn30 v w z a b + c) / 10) % 10
private def dn30 (v w z a b c : Nat) := (cn30 v w z a b +
  (cn29 v w z a b + (cn28 v w z a b + 1) / 10) / 10) % 10 + (cn30 v w z a b + c) % 10
private def good (v w z a b c : Nat) := dn28 v w z a b c ≤ 9 ∧ dn29 v w z a b c ≤ 9 ∧ dn30 v w z a b c ≤ 9

private theorem finite_bad : ∀ (a b c : Fin 2),
    ¬good 11 18 18 a.val b.val c.val ∧ ¬good 9 2 9 a.val b.val c.val ∧
    ¬good 18 16 18 a.val b.val c.val ∧ ¬good 9 13 18 a.val b.val c.val := by
  unfold good
  decide

private theorem bad_tail_scalar (v w z a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hGood : good v w z a b c)
    (hCases : (v=11 ∧ w=18 ∧ z=18) ∨ (v=9 ∧ w=2 ∧ z=9) ∨
      (v=18 ∧ w=16 ∧ z=18) ∨ (v=9 ∧ w=13 ∧ z=18)) : False := by
  have h := finite_bad ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩
  rcases hCases with hCases | hCases | hCases | hCases
  · rcases hCases with ⟨rfl,rfl,rfl⟩; exact h.1 hGood
  · rcases hCases with ⟨rfl,rfl,rfl⟩; exact h.2.1 hGood
  · rcases hCases with ⟨rfl,rfl,rfl⟩; exact h.2.2.1 hGood
  · rcases hCases with ⟨rfl,rfl,rfl⟩; exact h.2.2.2 hGood

theorem future_four_bad_tails (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hq27 : q 27 = 16) (hql28 : carry q 28 = 1)
    (hbl28 : carry (nextColumns q L) 28 = 0)
    (hcl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) :
    ¬((q 28=11 ∧ q 29=18 ∧ q 30=18) ∨ (q 28=9 ∧ q 29=2 ∧ q 30=9) ∨
      (q 28=18 ∧ q 29=16 ∧ q 30=18) ∨ (q 28=9 ∧ q 29=13 ∧ q 30=18)) := by
  intro hCases
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change carry B 28 = 0 at hbl28
  change carry C 28 = 1 at hcl28
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have h28 : 28 < L := Nat.lt_of_lt_of_le (by decide : 28 < 31) hL
  have h29 : 29 < L := Nat.lt_of_lt_of_le (by decide : 29 < 31) hL
  have h30 : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 31) hL
  have qa := row_bit q L (L - 31) hq (Nat.sub_le L 31)
  have ba := row_bit B (L + 1) ((L + 1) - 31) hB (Nat.sub_le (L + 1) 31)
  have ca := row_bit C (L + 1) ((L + 1) - 31) hC (Nat.sub_le (L + 1) 31)
  have qh30 : carry q (L - 30) = qb30 (q 30) (carry q (L - 31)) := row_high q L 30 hq h30
  have qh29 : carry q (L - 29) = qb29 (q 29) (q 30) (carry q (L - 31)) := by
    dsimp only [qb29]; rw [← qh30]; exact row_high q L 29 hq h29
  have qh28 : carry q (L - 28) = qb28 (q 28) (q 29) (q 30) (carry q (L - 31)) := by
    dsimp only [qb28]; rw [← qh29]; exact row_high q L 28 hq h28
  have qlo29 : carry q 29 = ql29 (q 28) := by rw [row_low q 28,hql28]; rfl
  have qlo30 : carry q 30 = ql30 (q 28) (q 29) := by rw [row_low q 29,qlo29]; rfl
  have b28 : B 28 = bn28 (q 28) (q 29) (q 30) (carry q (L - 31)) := by
    dsimp only [bn28]; rw [← qh28]
    simpa only [hql28,hq27] using row_grow q L 27 hq h28 hg
  have b29 : B 29 = bn29 (q 28) (q 29) (q 30) (carry q (L - 31)) := by
    dsimp only [bn29]; rw [← qlo29,← qh29]; exact row_grow q L 28 hq h29 hg
  have b30 : B 30 = bn30 (q 28) (q 29) (q 30) (carry q (L - 31)) := by
    dsimp only [bn30]; rw [← qlo30,← qh30]; exact row_grow q L 29 hq h30 hg
  have bh30 := row_high B (L + 1) 30 hB (Nat.lt.step h30)
  have bh29 := row_high B (L + 1) 29 hB (Nat.lt.step h29)
  have bl29 : carry B 29 = B 28 / 10 := by rw [row_low B 28,hbl28,Nat.add_zero]
  have bl30 : carry B 30 = (B 29 + B 28 / 10) / 10 := by rw [row_low B 29,bl29]
  have c28 : C 28 = cn28 (q 28) (q 29) (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) := by
    dsimp only [cn28]; rw [← b28,← b29,← b30,← bh30,← bh29]
    simpa only [hbl28,Nat.add_zero] using row_ng B (L + 1) 28 hB (Nat.lt.step h28) hcB
  have c29 : C 29 = cn29 (q 28) (q 29) (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) := by
    dsimp only [cn29]; rw [← b28,← b29,← b30,← bh30,← bl29]
    exact row_ng B (L + 1) 29 hB (Nat.lt.step h29) hcB
  have c30 : C 30 = cn30 (q 28) (q 29) (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) := by
    dsimp only [cn30]; rw [← b28,← b29,← b30,← bl30]
    exact row_ng B (L + 1) 30 hB (Nat.lt.step h30) hcB
  have ch30 := row_high C (L + 1) 30 hC (Nat.lt.step h30)
  have ch29 := row_high C (L + 1) 29 hC (Nat.lt.step h29)
  have cl29 : carry C 29 = (C 28 + 1) / 10 := by rw [row_low C 28,hcl28]
  have cl30 : carry C 30 = (C 29 + (C 28 + 1) / 10) / 10 := by rw [row_low C 29,cl29]
  have hd28 : dn28 (q 28) (q 29) (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) (carry C ((L + 1) - 31)) ≤ 9 := by
    dsimp only [dn28]; rw [← c28,← c29,← c30,← ch30,← ch29]
    have he := row_ng C (L + 1) 28 hC (Nat.lt.step h28) hcC
    rw [hcl28] at he
    rw [← he]; exact hsmall 28 (Nat.lt.step h28)
  have hd29 : dn29 (q 28) (q 29) (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) (carry C ((L + 1) - 31)) ≤ 9 := by
    dsimp only [dn29]; rw [← c28,← c29,← c30,← ch30,← cl29]
    have he := row_ng C (L + 1) 29 hC (Nat.lt.step h29) hcC
    rw [← he]; exact hsmall 29 (Nat.lt.step h29)
  have hd30 : dn30 (q 28) (q 29) (q 30) (carry q (L - 31)) (carry B ((L + 1) - 31)) (carry C ((L + 1) - 31)) ≤ 9 := by
    dsimp only [dn30]; rw [← c28,← c29,← c30,← cl30]
    have he := row_ng C (L + 1) 30 hC (Nat.lt.step h30) hcC
    rw [← he]; exact hsmall 30 (Nat.lt.step h30)
  exact bad_tail_scalar _ _ _ _ _ _ qa ba ca ⟨hd28,hd29,hd30⟩ hCases

#print axioms future_four_bad_tails
end P196.Research.SeventeenOneU26OneFourFutureTails30
