import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport

/-!
SOURCE_ONLY_UNCOMPILED. Retains the complete original MiddleSupport conclusion and
original 17 binders, 14 premises and five leading implications.
The U20=11, Q20=12 branch has ten correlated next-column rows and U21=7 or8.
No uniform-corridor or extra public premise is assumed. Compilation and independent review remain pending.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport

def ElevenTwelveNextRows (u v w q a b c : Nat) : Prop :=
  (u = 7 ∧ v = 15 ∧ w = 10 ∧ q = 1 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 7 ∧ v = 15 ∧ w = 11 ∧ q = 2 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 7 ∧ v = 15 ∧ w = 11 ∧ q = 3 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 7 ∧ v = 16 ∧ w = 13 ∧ q = 6 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 7 ∧ v = 16 ∧ w = 13 ∧ q = 7 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ v = 17 ∧ w = 14 ∧ q = 8 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 8 ∧ v = 17 ∧ w = 15 ∧ q = 10 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 8 ∧ v = 17 ∧ w = 15 ∧ q = 11 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ v = 18 ∧ w = 16 ∧ q = 12 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 8 ∧ v = 18 ∧ w = 17 ∧ q = 15 ∧ a = 1 ∧ b = 1 ∧ c = 1)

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

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_growing_data
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) ∧
    (∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) j ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hB : Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) := by
    have h := NormalizationBridge.canonical_admissible
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    simpa only [← hBrow] using h
  have hsmall := canonical_three_nongrowth_small
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7
  exact ⟨hB, by simpa only [← hBrow] using hsmall⟩

private theorem middle_bad_C_scalar
    (v c : Nat) (hc : c ≤ 1)
    (hv : (5 ≤ v ∧ v ≤ 8) ∨ (15 ≤ v ∧ v ≤ 18))
    (hd : (v + 1) % 10 + (v + c) % 10 ≤ 9) : False := by
  rcases hv with hv | hv
  · have hm1 : (v + 1) % 10 = v + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (v + c) % 10 = v + c := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hd
    omega
  · have hm1 : (v + 1) % 10 = v + 1 - 10 := by omega
    have hm2 : (v + c) % 10 = v + c - 10 := by omega
    rw [hm1, hm2] at hd
    omega

private theorem middle_bad_B_scalar
    (x b v c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = 7 ∨ x = 8 ∨ x = 12 ∨ x = 13)
    (hv : v = (x + 1) % 10 + (x + b) % 10)
    (hd : (v + 1) % 10 + (v + c) % 10 ≤ 9) : False := by
  have hvc : (5 ≤ v ∧ v ≤ 8) ∨ (15 ≤ v ∧ v ≤ 18) := by
    rcases hx with hx | hx | hx | hx <;> rw [hx] at hv <;> omega
  exact middle_bad_C_scalar v c hc hvc hd



private theorem middle_future_scalar
    (q19 q20 qh20 qh21 b20 bh20 bh21 c19 c20 ch20 ch21 : Nat)
    (hqh21 : qh21 ≤ 1) (hbh21 : bh21 ≤ 1)
    (hch20 : ch20 ≤ 1) (hch21 : ch21 ≤ 1)
    (hqback : qh20 = (q20 + qh21) / 10)
    (hbback : bh20 = (b20 + bh21) / 10)
    (hcback : ch20 = (c20 + ch21) / 10)
    (hbe : b20 = (q20 + 1) % 10 + (q19 + qh20) % 10)
    (hce19 : c19 = 2 * q19 - 21 + bh20)
    (hce20 : c20 = (b20 + 1) % 10 + (b20 + bh21) % 10)
    (hd19 : (c19 + 1) % 10 + (c19 + ch20) % 10 ≤ 9)
    (hd20 : (c20 + 1) % 10 + (c20 + ch21) % 10 ≤ 9) :
    (q19 = 16 → q20 ≠ 10 ∧ q20 ≠ 14 ∧ q20 ≠ 15) ∧
    (q19 = 17 → q20 ≠ 0 ∧ q20 ≠ 4 ∧ q20 ≠ 5 ∧
      q20 ≠ 7 ∧ q20 ≠ 8 ∧ q20 ≠ 9) := by
  have hbad : (b20 = 7 ∨ b20 = 8 ∨ b20 = 12 ∨ b20 = 13) → False := by
    intro h
    exact middle_bad_B_scalar b20 bh21 c20 ch21 hbh21 hch21 h hce20 hd20
  have hhighBad : q19 = 17 → (b20 = 15 ∨ b20 = 16) → False := by
    intro h19 hb
    have hbh20 : bh20 = 1 := by
      rcases hb with hb | hb <;> rw [hb] at hbback <;> omega
    have hc19 : c19 = 14 := by
      rw [h19, hbh20] at hce19
      omega
    have hch : ch20 = 0 := by
      rw [hc19] at hd19
      omega
    have hcHi : c20 ≤ 9 := by
      rw [hch] at hcback
      omega
    have hcLo : 11 ≤ c20 := by
      rcases hb with hb | hb <;> rw [hb] at hce20 <;> omega
    omega
  refine ⟨?_, ?_⟩
  · intro h19
    refine ⟨?_, ?_, ?_⟩
    · intro h20
      have hh : qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 8 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inl hb))
    · intro h20
      have hh : qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 12 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inl hb)))
    · intro h20
      have hh : qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 13 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inr hb)))
  · intro h19
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 8 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inl hb))
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 12 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inl hb)))
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 13 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inr hb)))
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 15 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hhighBad h19 (Or.inl hb)
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 16 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hhighBad h19 (Or.inr hb)
    · intro h20
      have hh : qh20 = 0 ∨ qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 7 ∨ b20 = 8 := by
        rcases hh with hh | hh <;> rw [h19, h20, hh] at hbe <;> omega
      rcases hb with hb | hb
      · exact hbad (Or.inl hb)
      · exact hbad (Or.inr (Or.inl hb))



private theorem future_middle_data
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 22 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h17 : q 17 = 7) (h18 : q 18 = 17) (h19 : q 19 = 16 ∨ q 19 = 17) :
    let B := nextColumns q L
    let C := nextColumns B (L + 1)
    Admissible (L + 1) C ∧ carry q 20 = 1 ∧
    B 18 = 15 ∧ B 19 = q 19 - 1 ∧
    carry B 19 = 1 ∧ carry B 20 = 1 ∧
    carry C 19 = 1 ∧ carry C 20 = 1 ∧
    C 19 = 2 * q 19 - 21 + carry B ((L + 1) - 20) ∧
    (q 19 = 16 → q 20 ≠ 10 ∧ q 20 ≠ 14 ∧ q 20 ≠ 15) ∧
    (q 19 = 17 → q 20 ≠ 0 ∧ q 20 ≠ 4 ∧ q 20 ≠ 5 ∧
      q 20 ≠ 7 ∧ q 20 ≠ 8 ∧ q 20 ≠ 9) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have qbit : ∀ i, carry q (L - i) ≤ 1 := by
    intro i
    exact row_bit q L (L - i) hq (Nat.sub_le L i)
  have bbit : ∀ i, carry B ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit B (L + 1) ((L + 1) - i) hB (Nat.sub_le (L + 1) i)
  have cbit : ∀ i, carry C ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit C (L + 1) ((L + 1) - i) hC (Nat.sub_le (L + 1) i)
  have ql17bound := row_bit q L 17 hq (by omega)
  have ql18 : carry q 18 = 0 := by
    rw [row_low q 17, h17]
    omega
  have ql19 : carry q 19 = 1 := by
    rw [row_low q 18, h18, ql18]
  have ql20 : carry q 20 = 1 := by
    rw [row_low q 19, ql19]
    rcases h19 with h | h <;> rw [h]
  have qh18 : carry q (L - 18) = 1 := by
    have hr : carry q (L - 18) = (q 18 + carry q (L - 19)) / 10 :=
      row_high q L 18 hq (by omega)
    have hb := qbit 19
    rw [h18] at hr
    omega
  have qh19 : carry q (L - 19) = 1 := by
    have hr : carry q (L - 19) = (q 19 + carry q (L - 20)) / 10 :=
      row_high q L 19 hq (by omega)
    have hb := qbit 20
    rcases h19 with h | h <;> rw [h] at hr <;> omega
  have b18 : B 18 = 15 := by
    simpa only [h18, ql18, h17, qh18] using
      row_grow q L 17 hq (by omega) hg
  have b19 : B 19 = q 19 - 1 := by
    have he : B 19 = (q 19 + 1) % 10 + 8 := by
      simpa only [ql19, h18, qh19] using row_grow q L 18 hq (by omega) hg
    rcases h19 with h | h <;> rw [h] at he ⊢ <;> omega
  have eb20 : B 20 = (q 20 + 1) % 10 + (q 19 + carry q (L - 20)) % 10 := by
    simpa only [ql20] using row_grow q L 19 hq (by omega) hg

  have bl18bound := row_bit B (L + 1) 18 hB (by omega)
  have bl19 : carry B 19 = 1 := by
    rw [row_low B 18, b18]
    omega
  have bl20 : carry B 20 = 1 := by
    rw [row_low B 19, b19, bl19]
    rcases h19 with h | h <;> rw [h]
  have bh19 : carry B ((L + 1) - 19) = 1 := by
    have hr : carry B ((L + 1) - 19) =
        (B 19 + carry B ((L + 1) - 20)) / 10 :=
      row_high B (L + 1) 19 hB (by omega)
    have hb := bbit 20
    rw [b19] at hr
    rcases h19 with h | h <;> rw [h] at hr <;> omega
  have ec18 : C 18 = (15 + carry B 18) % 10 + 6 := by
    simpa only [b18, bh19] using
      row_ng B (L + 1) 18 hB (by omega) hB0
  have c18lo : 11 ≤ C 18 := by omega
  have c18hi : C 18 ≤ 12 := by omega
  have cl18bound := row_bit C (L + 1) 18 hC (by omega)
  have cl19 : carry C 19 = 1 := by
    rw [row_low C 18]
    omega
  have ec19 : C 19 = 2 * q 19 - 21 + carry B ((L + 1) - 20) := by
    have he : C 19 = (B 19 + 1) % 10 +
        (B 19 + carry B ((L + 1) - 20)) % 10 := by
      simpa only [bl19] using row_ng B (L + 1) 19 hB (by omega) hB0
    have hb := bbit 20
    rw [b19] at he
    rcases h19 with h | h <;> rw [h] at he ⊢ <;> omega
  have cl20 : carry C 20 = 1 := by
    have hb := bbit 20
    rw [row_low C 19, ec19, cl19]
    rcases h19 with h | h <;> rw [h] <;> omega
  have ec20 : C 20 = (B 20 + 1) % 10 +
      (B 20 + carry B ((L + 1) - 21)) % 10 := by
    simpa only [bl20] using row_ng B (L + 1) 20 hB (by omega) hB0
  have eq20 : carry q (L - 20) = (q 20 + carry q (L - 21)) / 10 :=
    row_high q L 20 hq (by omega)
  have eB20 : carry B ((L + 1) - 20) =
      (B 20 + carry B ((L + 1) - 21)) / 10 :=
    row_high B (L + 1) 20 hB (by omega)
  have eC20 : carry C ((L + 1) - 20) =
      (C 20 + carry C ((L + 1) - 21)) / 10 :=
    row_high C (L + 1) 20 hC (by omega)
  have d19 : (C 19 + 1) % 10 +
      (C 19 + carry C ((L + 1) - 20)) % 10 ≤ 9 := by
    have he : nextColumns C (L + 1) 19 = (C 19 + 1) % 10 +
        (C 19 + carry C ((L + 1) - 20)) % 10 := by
      simpa only [cl19] using row_ng C (L + 1) 19 hC (by omega) hC0
    rw [← he]
    exact hsmall 19 (by omega)
  have d20 : (C 20 + 1) % 10 +
      (C 20 + carry C ((L + 1) - 21)) % 10 ≤ 9 := by
    have he : nextColumns C (L + 1) 20 = (C 20 + 1) % 10 +
        (C 20 + carry C ((L + 1) - 21)) % 10 := by
      simpa only [cl20] using row_ng C (L + 1) 20 hC (by omega) hC0
    rw [← he]
    exact hsmall 20 (by omega)
  have hf := middle_future_scalar
    (q 19) (q 20) (carry q (L - 20)) (carry q (L - 21))
    (B 20) (carry B ((L + 1) - 20)) (carry B ((L + 1) - 21))
    (C 19) (C 20) (carry C ((L + 1) - 20)) (carry C ((L + 1) - 21))
    (qbit 21) (bbit 21) (cbit 20) (cbit 21)
    eq20 eB20 eC20 eb20 ec19 ec20 d19 d20
  exact ⟨hC, ql20, b18, b19, bl19, bl20, cl19, cl20, ec19, hf⟩


private theorem future_twelve_next_scalar
    (q qh bh ch b c : Nat)
    (hqh : qh ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)
    (hb : b = (q + 1) % 10 + (12 + (q + qh) / 10) % 10)
    (hc : c = (b + 1) % 10 + (b + bh) % 10)
    (hd : c % 10 + (c + ch) % 10 ≤ 9) :
    q ≠ 0 ∧ q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 9 ∧ q ≠ 13 ∧ q ≠ 14 := by
  have hBad : (b = 2 ∨ b = 3 ∨ b = 7 ∨ b = 8) → False := by
    intro h
    have hB : bh = 0 ∨ bh = 1 := by omega
    have hC : ch = 0 ∨ ch = 1 := by omega
    rcases h with rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl <;>
      rcases hC with rfl | rfl <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro hq
  all_goals subst q
  all_goals have hQ : qh = 0 ∨ qh = 1 := by omega
  all_goals rcases hQ with rfl | rfl
  all_goals apply hBad
  all_goals omega

private theorem future_twelve_next_exclusions
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 23 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h17 : q 17 = 7) (h18 : q 18 = 17) (h19 : q 19 = 16)
    (h20 : q 20 = 12) :
    q 21 ≠ 0 ∧ q 21 ≠ 4 ∧ q 21 ≠ 5 ∧
      q 21 ≠ 9 ∧ q 21 ≠ 13 ∧ q 21 ≠ 14 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  obtain ⟨hC, ql20, _b18, _b19, _bl19, bl20, _cl19, cl20,
      _ec19, _hF16, _hF17⟩ :=
    future_middle_data q L hq hB (by omega) hg hB0 hC0 hsmall
      h17 h18 (Or.inl h19)
  have qbit : ∀ i, carry q (L - i) ≤ 1 := by
    intro i
    exact row_bit q L (L - i) hq (Nat.sub_le L i)
  have bbit : ∀ i, carry B ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit B (L + 1) ((L + 1) - i) hB (Nat.sub_le (L + 1) i)
  have cbit : ∀ i, carry C ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit C (L + 1) ((L + 1) - i) hC (Nat.sub_le (L + 1) i)
  have qh20 : carry q (L - 20) = 1 := by
    have hr : carry q (L - 20) = (q 20 + carry q (L - 21)) / 10 :=
      row_high q L 20 hq (by omega)
    have hb := qbit 21
    rw [h20] at hr
    omega
  have eb20 : B 20 = (q 20 + 1) % 10 + (q 19 + carry q (L - 20)) % 10 := by
    simpa only [ql20] using row_grow q L 19 hq (by omega) hg
  have b20 : B 20 = 10 := by
    rw [h20, h19, qh20] at eb20
    exact eb20
  have ql21 : carry q 21 = 1 := by
    rw [row_low q 20, h20, ql20]
  have bl21 : carry B 21 = 1 := by
    rw [row_low B 20, b20, bl20]
  have c20 : C 20 = 1 + carry B ((L + 1) - 21) := by
    have he : C 20 = (B 20 + 1) % 10 +
        (B 20 + carry B ((L + 1) - 21)) % 10 := by
      have normalized : C 20 = (B 20 + carry B 20) % 10 +
          (B 20 + carry B ((L + 1) - 21)) % 10 :=
        row_ng B (L + 1) 20 hB (by omega) hB0
      rw [bl20] at normalized
      exact normalized
    have hb := bbit 21
    rw [b20] at he
    omega
  have cl21 : carry C 21 = 0 := by
    have hb := bbit 21
    rw [row_low C 20, c20, cl20]
    omega
  have qh21 : carry q (L - 21) = (q 21 + carry q (L - 22)) / 10 :=
    row_high q L 21 hq (by omega)
  have eb21 : B 21 = (q 21 + 1) % 10 +
      (12 + (q 21 + carry q (L - 22)) / 10) % 10 := by
    have he : B 21 = (q 21 + 1) % 10 +
        (q 20 + carry q (L - 21)) % 10 := by
      simpa only [ql21] using row_grow q L 20 hq (by omega) hg
    rw [h20, qh21] at he
    exact he
  have ec21 : C 21 = (B 21 + 1) % 10 +
      (B 21 + carry B ((L + 1) - 22)) % 10 := by
    simpa only [bl21] using row_ng B (L + 1) 21 hB (by omega) hB0
  have ed21 : C 21 % 10 + (C 21 + carry C ((L + 1) - 22)) % 10 ≤ 9 := by
    have he : nextColumns C (L + 1) 21 = C 21 % 10 +
        (C 21 + carry C ((L + 1) - 22)) % 10 := by
      simpa only [cl21, Nat.add_zero] using row_ng C (L + 1) 21 hC (by omega) hC0
    rw [← he]
    exact hsmall 21 (by omega)
  exact future_twelve_next_scalar (q 21) (carry q (L - 22))
    (carry B ((L + 1) - 22)) (carry C ((L + 1) - 22)) (B 21) (C 21)
    (qbit 22) (bbit 22) (cbit 22) eb21 ec21 ed21

private theorem eleven_twelve_next_scalar
    (x v w q a b c : Nat)
    (hxlo : 2 ≤ x) (hxhi : x ≤ 11)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 0 = (x + a) / 10)
    (ht : 1 = (v + b) / 10)
    (hr : 1 = (w + c) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hw : w = v % 10 + (v + b) % 10)
    (hq : q = w % 10 + (w + c) % 10)
    (hFuture : q ≠ 0 ∧ q ≠ 4 ∧ q ≠ 5 ∧
      q ≠ 9 ∧ q ≠ 13 ∧ q ≠ 14) :
    (x = 7 ∨ x = 8) ∧ ElevenTwelveNextRows x v w q a b c := by
  have hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by
    clear hb hc ht hr hv hw hq hFuture
    omega
  have hA : a = 0 ∨ a = 1 := by
    clear hxlo hxhi hb hc hu ht hr hv hw hq hFuture hx
    omega
  have hB : b = 0 ∨ b = 1 := by
    clear hxlo hxhi ha hc hu ht hr hv hw hq hFuture hx hA
    omega
  have hC : c = 0 ∨ c = 1 := by
    clear hxlo hxhi ha hb hu ht hr hv hw hq hFuture hx hA hB
    omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    subst v w q <;> simp [ElevenTwelveNextRows] at hu ht hr hFuture ⊢

theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_forward
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ((OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      OuterElevenTenEightSeventeenTwentySupport.NinePlateau
        (nextColumns (Q (columnSum d L) L) L) (L + 1) ∧
      QFourTwelfthSupport (columnSum d L 10) (columnSum d L 11)
        (Q (columnSum d L) L 11)
        (carry (columnSum d L) (L - 12))
        (carry (T (columnSum d L) L) (L - 12))
        (carry (R (columnSum d L) L) (L - 12)))) ∧
    SeventeenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2) ∧
    Q (columnSum d L) L 9 ≠ 4 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9) ∧
    TwelveSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
      columnSum d L 11 ≤ columnSum d L 10 + 1)
    ) ∧
    (columnSum d L 10 = 14 → FourteenTwoColumnPlateau (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenThirdColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenFourthColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 11 ∧ Q (columnSum d L) L 14 ≠ 13 ∧
      (columnSum d L 14 = 3 →
        (Q (columnSum d L) L 14 = 14 ∨ Q (columnSum d L) L 14 = 15 ∨
          Q (columnSum d L) L 14 = 16 ∨ Q (columnSum d L) L 14 = 18) ∧
        9 ≤ columnSum d L 15 ∧
        (carry (columnSum d L) (L - 15) = 0 →
          columnSum d L 15 = 9 ∧ T (columnSum d L) L 15 = 18 ∧
          16 ≤ R (columnSum d L) L 15 ∧ R (columnSum d L) L 15 ≤ 17 ∧
          carry (T (columnSum d L) L) (L - 15) = 1 ∧
          carry (R (columnSum d L) L) (L - 15) = 1 ∧
          Q (columnSum d L) L 14 = 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      carry (columnSum d L) (L - 15) = 1 ∧
      Q (columnSum d L) L 14 ≠ 14 ∧
      (Q (columnSum d L) L 14 = 15 ∨ Q (columnSum d L) L 14 = 16 ∨
        Q (columnSum d L) L 14 = 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      18 ≤ L ∧
      carry (columnSum d L) 15 = 0 ∧
      carry (T (columnSum d L) L) 15 = 0 ∧
      carry (R (columnSum d L) L) 15 = 1 ∧
      columnSum d L 15 ≠ 15 ∧ columnSum d L 15 ≠ 16 ∧
      (Q (columnSum d L) L 14 = 15 →
        10 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 12) ∧
      (Q (columnSum d L) L 14 = 16 →
        columnSum d L 15 = 9 ∨ (12 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 14)) ∧
      (Q (columnSum d L) L 14 = 18 →
        columnSum d L 15 = 9 ∨ columnSum d L 15 = 14 ∨
          columnSum d L 15 = 17 ∨ columnSum d L 15 = 18) ∧
      (columnSum d L 15 = 9 → T (columnSum d L) L 15 = 9 ∧
        ((Q (columnSum d L) L 14 = 16 ∧ R (columnSum d L) L 15 = 18 ∧
          carry (T (columnSum d L) L) (L - 16) = 0 ∧
          (Q (columnSum d L) L 15 = 17 ∨ Q (columnSum d L) L 15 = 18)) ∨
         (Q (columnSum d L) L 14 = 18 ∧ R (columnSum d L) L 15 = 9 ∧
          carry (T (columnSum d L) L) (L - 16) = 1 ∧
          carry (R (columnSum d L) L) (L - 16) = 1 ∧ Q (columnSum d L) L 15 = 0))) ∧
      (columnSum d L 15 = 9 → 9 ≤ columnSum d L 16) ∧
      (10 ≤ columnSum d L 15 → columnSum d L 16 ≤ columnSum d L 15))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      20 ≤ L ∧
      Q (columnSum d L) L 14 = 18 ∧ Q (columnSum d L) L 15 = 0 ∧
      columnSum d L 16 = 18 ∧ T (columnSum d L) L 16 = 17 ∧
      R (columnSum d L) L 16 = 14 ∧ Q (columnSum d L) L 16 = 9 ∧
      carry (columnSum d L) (L - 17) = 1 ∧
      carry (T (columnSum d L) L) (L - 17) = 0 ∧
      carry (R (columnSum d L) L) (L - 17) = 0 ∧
      carry (Q (columnSum d L) L) (L - 17) = 0 ∧
      columnSum d L 17 = 10 ∧ T (columnSum d L) L 17 = 1 ∧
      R (columnSum d L) L 17 = 3 ∧
      (Q (columnSum d L) L 17 = 7 ∨ Q (columnSum d L) L 17 = 8) ∧
      carry (columnSum d L) (L - 18) = 0 ∧
      carry (T (columnSum d L) L) (L - 18) = 0 ∧
      Q (columnSum d L) L 17 = 7 + carry (R (columnSum d L) L) (L - 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (Q (columnSum d L) L 17 = 7 →
        21 ≤ L ∧ columnSum d L 18 = 1 ∧ T (columnSum d L) L 18 = 4 ∧
        (R (columnSum d L) L 18 = 8 ∨ R (columnSum d L) L 18 = 9) ∧
        (Q (columnSum d L) L 18 = 16 ∨ Q (columnSum d L) L 18 = 17 ∨
          Q (columnSum d L) L 18 = 18) ∧
        carry (columnSum d L) (L - 19) = 1 ∧ 9 ≤ columnSum d L 19) ∧
      (Q (columnSum d L) L 17 = 8 →
        (columnSum d L 18 = 2 ∧ T (columnSum d L) L 18 = 5 ∧
          R (columnSum d L) L 18 = 10 ∧ Q (columnSum d L) L 18 = 1) ∨
        (columnSum d L 18 = 3 ∧ T (columnSum d L) L 18 = 7 ∧
          R (columnSum d L) L 18 = 15 ∧ Q (columnSum d L) L 18 = 10)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (Q (columnSum d L) L 17 = 7 →
        22 ≤ L ∧ Q (columnSum d L) L 18 ≠ 16 ∧
        SevenNineteenthRows (Q (columnSum d L) L 18)
          (columnSum d L 19) (T (columnSum d L) L 19) (R (columnSum d L) L 19)
          (Q (columnSum d L) L 19) (carry (columnSum d L) (L - 20))
          (carry (T (columnSum d L) L) (L - 20)) (carry (R (columnSum d L) L) (L - 20))) ∧
      (Q (columnSum d L) L 17 = 8 →
        carry (columnSum d L) 19 = 0 ∧ carry (T (columnSum d L) L) 19 = 0 ∧
        carry (R (columnSum d L) L) 19 = 1 ∧
        (columnSum d L 18 = 2 →
          2 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 4 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 0 ∧
          carry (R (columnSum d L) L) (L - 19) = 1) ∧
        (columnSum d L 18 = 3 →
          4 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 7 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 1 ∧
          carry (R (columnSum d L) L) (L - 19) = 0)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      23 ≤ L ∧ columnSum d L 20 ≠ 10 ∧
      (columnSum d L 20 = 9 ∨
        (11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 9 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 14 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 13)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      TwentiethMiddleRows
        (columnSum d L 20) (Q (columnSum d L) L 19) (Q (columnSum d L) L 20)
        (carry (columnSum d L) (L - 21))
        (carry (T (columnSum d L) L) (L - 21))
        (carry (R (columnSum d L) L) (L - 21)) ∧
      (columnSum d L 20 = 11 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 11) ∧
      (columnSum d L 20 = 12 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 12) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 6 →
        columnSum d L 21 = 3 ∧ T (columnSum d L) L 21 = 7 ∧
        R (columnSum d L) L 21 = 15 ∧ Q (columnSum d L) L 21 = 12 ∧
        carry (columnSum d L) (L - 22) = 0 ∧
        carry (T (columnSum d L) L) (L - 22) = 1 ∧
        carry (R (columnSum d L) L) (L - 22) = 1) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 10 →
        11 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 13))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 = 11 → Q (columnSum d L) L 20 = 12 →
      (columnSum d L 21 = 7 ∨ columnSum d L 21 = 8) ∧
      ElevenTwelveNextRows
        (columnSum d L 21)
        (T (columnSum d L) L 21)
        (R (columnSum d L) L 21)
        (Q (columnSum d L) L 21)
        (carry (columnSum d L) (L - 22))
        (carry (T (columnSum d L) L) (L - 22))
        (carry (R (columnSum d L) L) (L - 22))) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve
  have hMid := hOld.2 hUten hU14 hU15 hQ17seven hQ18seventeen
  have hU21lower := (hMid.2.1 hU20eleven).1
  have hU21upper := (hMid.2.1 hU20eleven).2
  have hMiddleRows := hMid.1
  have hTwentieth := hOld.1.1.1
  have hL23 : 23 ≤ L :=
    (hTwentieth.2 hUten hU14 hU15 hQ17seven hQ18seventeen).1
  have hCase := hTwentieth.1
  clear hOld hMid hTwentieth
  have hCuts : Q (columnSum d L) L 19 = 16 ∧
      carry (columnSum d L) (L - 21) = 0 ∧
      carry (T (columnSum d L) L) (L - 21) = 1 ∧
      carry (R (columnSum d L) L) (L - 21) = 1 := by
    unfold TwentiethMiddleRows at hMiddleRows
    omega
  clear hMiddleRows
  obtain ⟨hQ19, hUh21, hTh21, hRh21⟩ := hCuts
  obtain ⟨_hL22, _hNot16, hNineteenthRows⟩ :=
    (hCase.2 hUten hU14 hU15).1 hQ17seven
  have hSelected : columnSum d L 19 = 9 ∧
      T (columnSum d L) L 19 = 9 ∧ R (columnSum d L) L 19 = 18 := by
    rcases hNineteenthRows with hRows | hRows
    · obtain ⟨_h18, hx, hv, hw, _hqc, _ha, _hb⟩ := hRows
      exact ⟨hx, hv, hw⟩
    · exact False.elim ((by decide : (17 : Nat) ≠ 18)
        (hQ18seventeen.symm.trans hRows.1))
  clear hNineteenthRows
  obtain ⟨hU19, hT19, hR19⟩ := hSelected
  have hEighteen := hCase.1
  clear hCase
  obtain ⟨_hL21, hU18, hT18, _hR18cases, _hQ18cases, _hUh19, _hLower19⟩ :=
    (hEighteen.2 hUten hU14 hU15).1 hQ17seven
  clear hEighteen
  have hUad : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hTad : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hUad
  have hRad : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad
  have hQad : Admissible L (Q (columnSum d L) L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hRad
  have ul18bound := row_bit (columnSum d L) L 18 hUad (by omega)
  have hUl19 : carry (columnSum d L) 19 = 0 := by
    rw [row_low (columnSum d L) 18, hU18]
    omega
  have hUl20 : carry (columnSum d L) 20 = 0 := by
    rw [row_low (columnSum d L) 19, hU19, hUl19]
  have tl18bound := row_bit (T (columnSum d L) L) L 18 hTad (by omega)
  have hTl19 : carry (T (columnSum d L) L) 19 = 0 := by
    rw [row_low (T (columnSum d L) L) 18, hT18]
    omega
  have hTl20 : carry (T (columnSum d L) L) 20 = 0 := by
    rw [row_low (T (columnSum d L) L) 19, hT19, hTl19]
  have rl19bound := row_bit (R (columnSum d L) L) L 19 hRad (by omega)
  have hRl20 : carry (R (columnSum d L) L) 20 = 1 := by
    rw [row_low (R (columnSum d L) L) 19, hR19]
    omega
  have hT20 : T (columnSum d L) L 20 = 2 := by
    simpa only [T, hUl20, hU20eleven, hUh21] using
      row_ng (columnSum d L) L 20 hUad (by omega) hcU
  have hR20 : R (columnSum d L) L 20 = 5 := by
    simpa only [R, hTl20, hT20, hTh21] using
      row_ng (T (columnSum d L) L) L 20 hTad (by omega) hcT
  have hUl21 : carry (columnSum d L) 21 = 1 := by
    rw [row_low (columnSum d L) 20, hU20eleven, hUl20]
  have hTl21 : carry (T (columnSum d L) L) 21 = 0 := by
    rw [row_low (T (columnSum d L) L) 20, hT20, hTl20]
  have hRl21 : carry (R (columnSum d L) L) 21 = 0 := by
    rw [row_low (R (columnSum d L) L) 20, hR20, hRl20]
  have ub : ∀ i, carry (columnSum d L) (L - i) ≤ 1 := by
    intro i
    exact row_bit (columnSum d L) L (L - i) hUad (Nat.sub_le L i)
  have tb : ∀ i, carry (T (columnSum d L) L) (L - i) ≤ 1 := by
    intro i
    exact row_bit (T (columnSum d L) L) L (L - i) hTad (Nat.sub_le L i)
  have rb : ∀ i, carry (R (columnSum d L) L) (L - i) ≤ 1 := by
    intro i
    exact row_bit (R (columnSum d L) L) L (L - i) hRad (Nat.sub_le L i)
  have ru21 : 0 = (columnSum d L 21 + carry (columnSum d L) (L - 22)) / 10 := by
    simpa only [hUh21] using row_high (columnSum d L) L 21 hUad (by omega)
  have rt21 : 1 = (T (columnSum d L) L 21 +
      carry (T (columnSum d L) L) (L - 22)) / 10 := by
    simpa only [hTh21] using row_high (T (columnSum d L) L) L 21 hTad (by omega)
  have rr21 : 1 = (R (columnSum d L) L 21 +
      carry (R (columnSum d L) L) (L - 22)) / 10 := by
    simpa only [hRh21] using row_high (R (columnSum d L) L) L 21 hRad (by omega)
  have et21 : T (columnSum d L) L 21 = (columnSum d L 21 + 1) % 10 +
      (columnSum d L 21 + carry (columnSum d L) (L - 22)) % 10 := by
    simpa only [T, hUl21] using row_ng (columnSum d L) L 21 hUad (by omega) hcU
  have er21 : R (columnSum d L) L 21 = T (columnSum d L) L 21 % 10 +
      (T (columnSum d L) L 21 + carry (T (columnSum d L) L) (L - 22)) % 10 := by
    simpa only [R, hTl21, Nat.add_zero] using
      row_ng (T (columnSum d L) L) L 21 hTad (by omega) hcT
  have eq21 : Q (columnSum d L) L 21 = R (columnSum d L) L 21 % 10 +
      (R (columnSum d L) L 21 + carry (R (columnSum d L) L) (L - 22)) % 10 := by
    simpa only [Q, hRl21, Nat.add_zero] using
      row_ng (R (columnSum d L) L) L 21 hRad (by omega) hcR
  obtain ⟨hB, hsmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hFuture := future_twelve_next_exclusions (Q (columnSum d L) L) L
    hQad hB hL23 hg h0 h1 hsmall hQ17seven hQ18seventeen hQ19 hQ20twelve
  exact eleven_twelve_next_scalar (columnSum d L 21)
    (T (columnSum d L) L 21) (R (columnSum d L) L 21) (Q (columnSum d L) L 21)
    (carry (columnSum d L) (L - 22)) (carry (T (columnSum d L) L) (L - 22))
    (carry (R (columnSum d L) L) (L - 22))
    hU21lower hU21upper (ub 22) (tb 22) (rb 22)
    ru21 rt21 rr21 et21 er21 eq21 hFuture

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_forward
end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward
