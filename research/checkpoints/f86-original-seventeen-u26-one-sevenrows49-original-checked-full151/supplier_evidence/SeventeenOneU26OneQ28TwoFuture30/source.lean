import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenOneU26OneQ28TwoFuture30
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

private theorem nine_B_forces_high (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : (9 + (9 + b) % 10 + 1) % 10 + (9 + (9 + b) % 10 + c) % 10 ≤ 9) : b = 1 := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with h | h
  · subst b; omega
  · exact h

private theorem future_nine_nine_scalar (q b c : Nat)
    (hq : q ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd29 : let B29 := 11 + q
      let B30 := 9 + (9 + q) % 10
      let C29 := B29 % 10 + (B29 + (B30 + b) / 10) % 10
      let C30 := (B30 + 1) % 10 + (B30 + b) % 10
      (C29 + 1) % 10 + (C29 + (C30 + c) / 10) % 10 ≤ 9)
    (hd30 : let B29 := 11 + q
      let B30 := 9 + (9 + q) % 10
      let C29 := B29 % 10 + (B29 + (B30 + b) / 10) % 10
      let C30 := (B30 + 1) % 10 + (B30 + b) % 10
      (C30 + (C29 + 1) / 10) % 10 + (C30 + c) % 10 ≤ 9) : False := by
  have hqCases : q = 0 ∨ q = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  dsimp only at hd29 hd30
  rcases hqCases with h | h <;> rcases hbCases with hb0 | hb0 <;>
    rcases hcCases with hc0 | hc0 <;> subst q b c <;> omega

private theorem future_two_frame (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (hq27 : q 27 = 16) (hq28 : q 28 = 2) (ql28 : carry q 28 = 1)
    (bl28 : carry (nextColumns q L) 28 = 0)
    (cl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) :
    nextColumns q L 28 = 9 ∧ carry (nextColumns q L) ((L + 1) - 29) = 1 ∧
    nextColumns (nextColumns q L) (L + 1) 28 = 9 ∧
    carry q 29 = 0 ∧ carry (nextColumns q L) 29 = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) 29 = 1 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change carry B 28 = 0 at bl28
  change carry C 28 = 1 at cl28
  change ∀ i, i < L + 1 → nextColumns C (L + 1) i ≤ 9 at hsmall
  have h28 : 28 < L := Nat.lt_of_lt_of_le (by decide : 28 < 31) hL
  have h28N : 28 < L + 1 := Nat.lt.step h28
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have qh29b := row_bit q L (L - 29) hq (Nat.sub_le L 29)
  have qh28 : carry q (L - 28) = 0 := by
    rw [row_high q L 28 hq h28,hq28]
    exact bit_small_div 2 _ (by decide) qh29b
  have b28 : B 28 = 9 := by
    have he := row_grow q L 27 hq h28 hg
    simpa only [hq28,ql28,hq27,qh28] using he
  have bh29b := row_bit B (L + 1) ((L + 1) - 29) hB (Nat.sub_le (L + 1) 29)
  have ch29b := row_bit C (L + 1) ((L + 1) - 29) hC (Nat.sub_le (L + 1) 29)
  have c28 : C 28 = 9 + (9 + carry B ((L + 1) - 29)) % 10 := by
    simpa only [b28,bl28] using row_ng B (L + 1) 28 hB h28N hcB
  have d28 := row_ng C (L + 1) 28 hC h28N hcC
  have hd28 : (C 28 + 1) % 10 + (C 28 + carry C ((L + 1) - 29)) % 10 ≤ 9 := by
    rw [cl28] at d28
    rw [← d28]
    exact hsmall 28 h28N
  have bh29 : carry B ((L + 1) - 29) = 1 := by
    rw [c28] at hd28
    exact nine_B_forces_high _ _ bh29b ch29b hd28
  have c28nine : C 28 = 9 := by simpa only [bh29] using c28
  have ql29 : carry q 29 = 0 := by rw [row_low q 28,hq28,ql28]
  have bl29 : carry B 29 = 0 := by rw [row_low B 28,b28,bl28]
  have cl29 : carry C 29 = 1 := by rw [row_low C 28,c28nine,cl28]
  exact ⟨b28,bh29,c28nine,ql29,bl29,cl29⟩

theorem future_sixteen_two_seven_zero_impossible (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (hq27 : q 27 = 16) (hq28 : q 28 = 2) (hq29 : q 29 = 7) (hq30 : q 30 = 0)
    (ql28 : carry q 28 = 1) (bl28 : carry (nextColumns q L) 28 = 0)
    (cl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) : False := by
  obtain ⟨_,bh29,_,ql29,_,_⟩ := future_two_frame q L hq hB hL hg hcB hcC hsmall hq27 hq28 ql28 bl28 cl28
  let B := nextColumns q L
  change Admissible (L + 1) B at hB
  change carry B ((L + 1) - 29) = 1 at bh29
  have h29 : 29 < L := Nat.lt_of_lt_of_le (by decide : 29 < 31) hL
  have h30 : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 31) hL
  have qh30b := row_bit q L (L - 30) hq (Nat.sub_le L 30)
  have qh31b := row_bit q L (L - 31) hq (Nat.sub_le L 31)
  have qh29 : carry q (L - 29) = 0 := by
    rw [row_high q L 29 hq h29,hq29]
    exact bit_small_div 7 _ (by decide) qh30b
  have qh30 : carry q (L - 30) = 0 := by
    rw [row_high q L 30 hq h30,hq30]
    exact bit_small_div 0 _ (by decide) qh31b
  have b29 : B 29 = 9 := by
    simpa only [hq29,ql29,hq28,qh29] using row_grow q L 28 hq h29 hg
  have bh30 : carry B ((L + 1) - 30) = 1 := by
    have hb := row_bit B (L + 1) ((L + 1) - 30) hB (Nat.sub_le (L + 1) 30)
    have he := row_high B (L + 1) 29 hB (Nat.lt.step h29)
    rw [bh29,b29,nine_bit_div _ hb] at he
    exact he.symm
  have ql30 : carry q 30 = 0 := by rw [row_low q 29,hq29,ql29]
  have b30 : B 30 = 7 := by
    simpa only [hq30,ql30,hq29,qh30] using row_grow q L 29 hq h30 hg
  have bb := row_bit B (L + 1) ((L + 1) - 31) hB (Nat.sub_le (L + 1) 31)
  have he := row_high B (L + 1) 30 hB (Nat.lt.step h30)
  rw [bh30,b30,bit_small_div 7 _ (by decide) bb] at he
  contradiction

theorem future_sixteen_two_nine_nine_impossible (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (hq27 : q 27 = 16) (hq28 : q 28 = 2) (hq29 : q 29 = 9) (hq30 : q 30 = 9)
    (ql28 : carry q 28 = 1) (bl28 : carry (nextColumns q L) 28 = 0)
    (cl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) : False := by
  obtain ⟨_,_,_,ql29,bl29,cl29⟩ := future_two_frame q L hq hB hL hg hcB hcC hsmall hq27 hq28 ql28 bl28 cl28
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change carry B 29 = 0 at bl29
  change carry C 29 = 1 at cl29
  change ∀ i, i < L + 1 → nextColumns C (L + 1) i ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have h29 : 29 < L := Nat.lt_of_lt_of_le (by decide : 29 < 31) hL
  have h30 : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 31) hL
  have qb := row_bit q L (L - 30) hq (Nat.sub_le L 30)
  have bb := row_bit B (L + 1) ((L + 1) - 31) hB (Nat.sub_le (L + 1) 31)
  have cb := row_bit C (L + 1) ((L + 1) - 31) hC (Nat.sub_le (L + 1) 31)
  have qh29 : carry q (L - 29) = carry q (L - 30) := by
    rw [row_high q L 29 hq h29,hq29,nine_bit_div _ qb]
  have mod2 : (2 + carry q (L - 30)) % 10 = 2 + carry q (L - 30) := Nat.mod_eq_of_lt (by omega)
  have b29 : B 29 = 11 + carry q (L - 30) := by
    have he := row_grow q L 28 hq h29 hg
    simpa only [hq29,ql29,hq28,qh29,mod2,Nat.reduceAdd,Nat.reduceMod,← Nat.add_assoc] using he
  have ql30 : carry q 30 = 0 := by rw [row_low q 29,hq29,ql29]
  have b30 : B 30 = 9 + (9 + carry q (L - 30)) % 10 := by
    simpa only [hq30,ql30,hq29] using row_grow q L 29 hq h30 hg
  have bl30 : carry B 30 = 1 := by
    rw [row_low B 29,b29,bl29,Nat.add_zero]
    omega
  have bh30 : carry B ((L + 1) - 30) = (B 30 + carry B ((L + 1) - 31)) / 10 :=
    row_high B (L + 1) 30 hB (Nat.lt.step h30)
  have c29 : C 29 = B 29 % 10 + (B 29 + (B 30 + carry B ((L + 1) - 31)) / 10) % 10 := by
    simpa only [bl29,Nat.add_zero,bh30] using row_ng B (L + 1) 29 hB (Nat.lt.step h29) hcB
  have c30 : C 30 = (B 30 + 1) % 10 + (B 30 + carry B ((L + 1) - 31)) % 10 := by
    simpa only [bl30] using row_ng B (L + 1) 30 hB (Nat.lt.step h30) hcB
  have cl30 : carry C 30 = (C 29 + 1) / 10 := by rw [row_low C 29,cl29]
  have ch30 : carry C ((L + 1) - 30) = (C 30 + carry C ((L + 1) - 31)) / 10 :=
    row_high C (L + 1) 30 hC (Nat.lt.step h30)
  have hd29 : (C 29 + 1) % 10 + (C 29 + (C 30 + carry C ((L + 1) - 31)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 29 hC (Nat.lt.step h29) hcC
    rw [cl29,ch30] at he
    rw [← he]
    exact hsmall 29 (Nat.lt.step h29)
  have hd30 : (C 30 + (C 29 + 1) / 10) % 10 + (C 30 + carry C ((L + 1) - 31)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 30 hC (Nat.lt.step h30) hcC
    rw [cl30] at he
    rw [← he]
    exact hsmall 30 (Nat.lt.step h30)
  rw [c29,c30,b29,b30] at hd29 hd30
  exact future_nine_nine_scalar _ _ _ qb bb cb hd29 hd30

#print axioms future_sixteen_two_seven_zero_impossible
#print axioms future_sixteen_two_nine_nine_impossible
end P196.Research.SeventeenOneU26OneQ28TwoFuture30



