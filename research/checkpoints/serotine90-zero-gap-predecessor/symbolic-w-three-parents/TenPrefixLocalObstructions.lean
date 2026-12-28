import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Symbolic local carry obstructions.
The first endpoint leaves every fifth coefficient unrestricted.
No inverse table, finite-rank certificate or numerical search is used. -/
namespace P196.Direct196Nongrowth.TenPrefixLocalObstructions
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hZero : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hZero
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem nine_step (b : Nat) (hb : b ≤ 1) :
    (9+b)/10=b := by omega

private theorem low_step_zero (q : Nat → Nat) (i : Nat)
    (h : carry q i = 0) : carry q (i + 1) = q i / 10 := by
  rw [carry,h,Nat.add_zero]

private theorem low_step_one (q : Nat → Nat) (i : Nat)
    (h : carry q i = 1) : carry q (i + 1) = (q i + 1) / 10 := by
  rw [carry,h]

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

private theorem grow_ten_outer (x c : Nat) (hx : x ≤ 18)
    (he : 10 + 10 * c = x + 1) : x = 9 ∧ c = 0 := by omega

private theorem grow_fifteen_after_nine (x c : Nat)
    (hc : c = x / 10)
    (he : 15 + 10 * (c + 1) = x + 9 + 0 + 1) : False := by omega

private theorem ng_ten_outer (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 10 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 5 ∧ c = 0 ∧ b = 0 := by omega

private theorem ng_fifteen_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 15 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 7 ∧ c = 0 ∧ b = 1 := by omega

private theorem ng_five_outer (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (he : 5 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 2 ∧ c = 0 ∧ b = 1 := by omega

private theorem ng_fourteen_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 14 + 10 * (c + 1) = 2 * x + 0 + b) :
    x = 17 ∧ c = 1 ∧ b = 0 := by omega

private theorem ng_six_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 6 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 3 ∧ c = 0 ∧ b = 0 := by omega

private theorem ng_zero_after_low_zero (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 0 + 10 * (c + 1) = 2 * x + 0 + b) :
    x = 10 ∧ c = 1 ∧ b = 0 := by omega

private theorem grow_six_after_nine (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 6 + 10 * (c + 1) = x + 9 + 0 + 1) :
    x = 16 ∧ c = 1 := by omega

private theorem grow_five_after_sixteen (x c b : Nat)
    (hc : c = (x + 1) / 10)
    (he : 5 + 10 * (c + 1) = x + 16 + 1 + b) : False := by omega

private theorem low_one_back_zero_cannot_emit_zero (x c b : Nat)
    (hc : c = (x + 1) / 10)
    (he : 0 + 10 * (c + 0) = 2 * x + 1 + b) : False := by omega

private theorem ten_growing_outer_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 2 ≤ N)
    (hGrow : carry q N = 1) (h0 : nextColumns q N 0 = 10) :
    q 0 = 9 ∧ carry q 1 = 0 ∧ backCarry q N 1 = 1 := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 2) hN
  have he0 := next_column_overflow_outer q N h0N hGrow
  rw [h0] at he0
  obtain ⟨hq0,hLow1⟩ := grow_ten_outer (q 0) (carry q 1)
    (hq.2.2.1 0 h0N) he0
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hBack1 : backCarry q N 1 = 1 := by
    have hs0 := back_step q N 0 hq h0N
    rw [hBack0,hq0,nine_step (backCarry q N 1) (back_bit q N 1 hq)] at hs0
    exact hs0.symm
  exact ⟨hq0,hLow1,hBack1⟩

theorem no_output_ten_fifteen_fourteen_zero
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 4 ≤ N)
    (h0 : nextColumns q N 0 = 10) (h1 : nextColumns q N 1 = 15)
    (h2 : nextColumns q N 2 = 14) (h3 : nextColumns q N 3 = 0) : False := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 4) hN
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 4) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 4) hN
  have h3N : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 4) hN
  have hZero : carry q N = 0 := by
    by_cases hz : carry q N = 0
    · exact hz
    · have hGrow := bit_one (carry q N)
        (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hz
      obtain ⟨hq0,hLow1,hBack1⟩ := ten_growing_outer_ports q N hq
        (Nat.le_trans (by decide : 2 ≤ 4) hN) hGrow h0
      have hBack0 : backCarry q N 0 = 1 := by
        simpa only [backCarry,Nat.sub_zero] using hGrow
      have he1 := growing_balance q N 1 hq (by decide) h1N hGrow
      change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
        q 1 + q 0 + carry q 1 + backCarry q N 1 at he1
      rw [h1,hq0,hLow1,hBack0,hBack1] at he1
      exact False.elim (grow_fifteen_after_nine (q 1) (carry q 2)
        (low_step_zero q 1 hLow1) he1)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hs0 := back_step q N 0 hq h0N
  rw [hBack0] at hs0
  have he0 := nongrowing_balance q N 0 hq h0N hZero
  rw [h0,hLow0,hBack0] at he0
  obtain ⟨_hq0,hLow1,hBack1⟩ := ng_ten_outer
    (q 0) (carry q 1) (backCarry q N 1) (back_bit q N 1 hq)
    (low_step_zero q 0 hLow0) hs0 he0
  have hs1 := back_step q N 1 hq h1N
  rw [hBack1] at hs1
  have he1 := nongrowing_balance q N 1 hq h1N hZero
  rw [h1,hLow1,hBack1] at he1
  obtain ⟨_hq1,hLow2,hBack2⟩ := ng_fifteen_next
    (q 1) (carry q 2) (backCarry q N 2) (back_bit q N 2 hq)
    (low_step_zero q 1 hLow1) hs1 he1
  have hs2 := back_step q N 2 hq h2N
  rw [hBack2] at hs2
  have he2 := nongrowing_balance q N 2 hq h2N hZero
  rw [h2,hLow2,hBack2] at he2
  obtain ⟨_hq2,hLow3,hBack3⟩ := ng_fourteen_next
    (q 2) (carry q 3) (backCarry q N 3) (back_bit q N 3 hq)
    (low_step_zero q 2 hLow2) hs2 he2
  have he3 := nongrowing_balance q N 3 hq h3N hZero
  rw [h3,hLow3,hBack3] at he3
  exact low_one_back_zero_cannot_emit_zero
    (q 3) (carry q 4) (backCarry q N 4) (low_step_one q 3 hLow3) he3

theorem no_output_ten_six_five_zero_zero
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (h0 : nextColumns q N 0 = 10) (h1 : nextColumns q N 1 = 6)
    (h2 : nextColumns q N 2 = 5) (h3 : nextColumns q N 3 = 0)
    (h4 : nextColumns q N 4 = 0) : False := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 5) hN
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 5) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 5) hN
  have h3N : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 5) hN
  have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) hN
  have hZero : carry q N = 0 := by
    by_cases hz : carry q N = 0
    · exact hz
    · have hGrow := bit_one (carry q N)
        (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hz
      obtain ⟨hq0,hLow1,hBack1⟩ := ten_growing_outer_ports q N hq
        (Nat.le_trans (by decide : 2 ≤ 5) hN) hGrow h0
      have hBack0 : backCarry q N 0 = 1 := by
        simpa only [backCarry,Nat.sub_zero] using hGrow
      have hs1 := back_step q N 1 hq h1N
      rw [hBack1] at hs1
      have he1 := growing_balance q N 1 hq (by decide) h1N hGrow
      change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
        q 1 + q 0 + carry q 1 + backCarry q N 1 at he1
      rw [h1,hq0,hLow1,hBack0,hBack1] at he1
      obtain ⟨hq1,hLow2⟩ := grow_six_after_nine
        (q 1) (carry q 2) (backCarry q N 2) (back_bit q N 2 hq)
        (low_step_zero q 1 hLow1) hs1 he1
      have he2 := growing_balance q N 2 hq (by decide) h2N hGrow
      change nextColumns q N 2 + 10 * (carry q 3 + backCarry q N 1) =
        q 2 + q 1 + carry q 2 + backCarry q N 2 at he2
      rw [h2,hq1,hLow2,hBack1] at he2
      exact False.elim (grow_five_after_sixteen
        (q 2) (carry q 3) (backCarry q N 2) (low_step_one q 2 hLow2) he2)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hs0 := back_step q N 0 hq h0N
  rw [hBack0] at hs0
  have he0 := nongrowing_balance q N 0 hq h0N hZero
  rw [h0,hLow0,hBack0] at he0
  obtain ⟨_hq0,hLow1,hBack1⟩ := ng_ten_outer
    (q 0) (carry q 1) (backCarry q N 1) (back_bit q N 1 hq)
    (low_step_zero q 0 hLow0) hs0 he0
  have hs1 := back_step q N 1 hq h1N
  rw [hBack1] at hs1
  have he1 := nongrowing_balance q N 1 hq h1N hZero
  rw [h1,hLow1,hBack1] at he1
  obtain ⟨_hq1,hLow2,hBack2⟩ := ng_six_next
    (q 1) (carry q 2) (backCarry q N 2) (back_bit q N 2 hq)
    (low_step_zero q 1 hLow1) hs1 he1
  have he2 := nongrowing_balance q N 2 hq h2N hZero
  rw [h2,hLow2,hBack2] at he2
  obtain ⟨_hq2,hLow3,hBack3⟩ := ng_five_outer
    (q 2) (carry q 3) (backCarry q N 3) (back_bit q N 3 hq)
    (low_step_zero q 2 hLow2) he2
  have hs3 := back_step q N 3 hq h3N
  rw [hBack3] at hs3
  have he3 := nongrowing_balance q N 3 hq h3N hZero
  rw [h3,hLow3,hBack3] at he3
  obtain ⟨_hq3,hLow4,hBack4⟩ := ng_zero_after_low_zero
    (q 3) (carry q 4) (backCarry q N 4) (back_bit q N 4 hq)
    (low_step_zero q 3 hLow3) hs3 he3
  have he4 := nongrowing_balance q N 4 hq h4N hZero
  rw [h4,hLow4,hBack4] at he4
  exact low_one_back_zero_cannot_emit_zero
    (q 4) (carry q 5) (backCarry q N 5) (low_step_one q 4 hLow4) he4

#print axioms no_output_ten_fifteen_fourteen_zero
#print axioms no_output_ten_six_five_zero_zero

end P196.Direct196Nongrowth.TenPrefixLocalObstructions
