import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh

/-!
A symbolic strengthening of the pending Eight16 Eleventh continuation.
The new contradiction uses the SAME actual Q -> B -> C -> D history.
No model, finite table or accepted proof is re-executed by this source packet.
Both imported Eight16 sources remain uncompiled pending dependencies.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- The original87 alternatives with exactly (17,16,15,8) and
(17,16,16,8) removed by the actual future carry contradiction. -/
def SixteenEleventhEightyFiveSupport (w q z s : Nat) : Prop :=
  (w = 9 ∧ q = 10 ∧
    ((z = 1 ∧ s = 9) ∨
  (z = 2 ∧ s = 9) ∨
  (z = 3 ∧ s = 9) ∨
  (z = 4 ∧ s = 9) ∨
  (z = 9 ∧ s = 9))) ∨
  (w = 9 ∧ q = 11 ∧
    ((z = 4 ∧ s = 0) ∨
  (z = 5 ∧ s = 0) ∨
  (z = 6 ∧ s = 0) ∨
  (z = 9 ∧ s = 0))) ∨
  (w = 11 ∧ q = 14 ∧
    ((z = 11 ∧ s = 9) ∨
  (z = 12 ∧ s = 9) ∨
  (z = 13 ∧ s = 9))) ∨
  (w = 12 ∧ q = 14 ∧
    ((z = 5 ∧ s = 4) ∨
  (z = 6 ∧ s = 4) ∨
  (z = 6 ∧ s = 5) ∨
  (z = 7 ∧ s = 5) ∨
  (z = 8 ∧ s = 5) ∨
  (z = 9 ∧ s = 4) ∨
  (z = 9 ∧ s = 5) ∨
  (z = 9 ∧ s = 6) ∨
  (z = 10 ∧ s = 6) ∨
  (z = 11 ∧ s = 6) ∨
  (z = 12 ∧ s = 7) ∨
  (z = 13 ∧ s = 7) ∨
  (z = 14 ∧ s = 9))) ∨
  (w = 13 ∧ q = 14 ∧
    ((z = 6 ∧ s = 13) ∨
  (z = 7 ∧ s = 13) ∨
  (z = 8 ∧ s = 13) ∨
  (z = 9 ∧ s = 13) ∨
  (z = 9 ∧ s = 14) ∨
  (z = 10 ∧ s = 14) ∨
  (z = 11 ∧ s = 14) ∨
  (z = 11 ∧ s = 15) ∨
  (z = 12 ∧ s = 15) ∨
  (z = 13 ∧ s = 15) ∨
  (z = 14 ∧ s = 15) ∨
  (z = 14 ∧ s = 16) ∨
  (z = 15 ∧ s = 16))) ∨
  (w = 14 ∧ q = 14 ∧
    ((z = 9 ∧ s = 9))) ∨
  (w = 14 ∧ q = 15 ∧
    ((z = 7 ∧ s = 1) ∨
  (z = 8 ∧ s = 1) ∨
  (z = 9 ∧ s = 0) ∨
  (z = 11 ∧ s = 3) ∨
  (z = 12 ∧ s = 3) ∨
  (z = 13 ∧ s = 3) ∨
  (z = 14 ∧ s = 3) ∨
  (z = 14 ∧ s = 4) ∨
  (z = 15 ∧ s = 4) ∨
  (z = 16 ∧ s = 4) ∨
  (z = 16 ∧ s = 5))) ∨
  (w = 15 ∧ q = 15 ∧
    ((z = 8 ∧ s = 9) ∨
  (z = 9 ∧ s = 8) ∨
  (z = 9 ∧ s = 10) ∨
  (z = 10 ∧ s = 10) ∨
  (z = 11 ∧ s = 10) ∨
  (z = 14 ∧ s = 12) ∨
  (z = 15 ∧ s = 12) ∨
  (z = 16 ∧ s = 12) ∨
  (z = 16 ∧ s = 13) ∨
  (z = 17 ∧ s = 13))) ∨
  (w = 16 ∧ q = 15 ∧
    ((z = 9 ∧ s = 14) ∨
  (z = 9 ∧ s = 15) ∨
  (z = 9 ∧ s = 18) ∨
  (z = 10 ∧ s = 18) ∨
  (z = 11 ∧ s = 18))) ∨
  (w = 16 ∧ q = 16 ∧
    ((z = 11 ∧ s = 9) ∨
  (z = 12 ∧ s = 9) ∨
  (z = 13 ∧ s = 9) ∨
  (z = 14 ∧ s = 0) ∨
  (z = 14 ∧ s = 9) ∨
  (z = 15 ∧ s = 0) ∨
  (z = 16 ∧ s = 0))) ∨
  (w = 17 ∧ q = 16 ∧
    ((z = 16 ∧ s = 9) ∨
  (z = 17 ∧ s = 9) ∨
  (z = 18 ∧ s = 9))) ∨
  (w = 18 ∧ q = 16 ∧
    ((z = 1 ∧ s = 11) ∨
  (z = 2 ∧ s = 11) ∨
  (z = 3 ∧ s = 11) ∨
  (z = 4 ∧ s = 12) ∨
  (z = 5 ∧ s = 12) ∨
  (z = 6 ∧ s = 12) ∨
  (z = 6 ∧ s = 13) ∨
  (z = 7 ∧ s = 13) ∨
  (z = 9 ∧ s = 12) ∨
  (z = 9 ∧ s = 14)))

private theorem refine_eighty_five (w q z s : Nat)
    (h : SixteenEleventhSupport w q z s) (hne : q = 16 → s ≠ 8) :
    SixteenEleventhEightyFiveSupport w q z s := by
  have hf :
      (w = 9 ∧ q = 10 ∧
    ((z = 1 ∧ s = 9) ∨
  (z = 2 ∧ s = 9) ∨
  (z = 3 ∧ s = 9) ∨
  (z = 4 ∧ s = 9) ∨
  (z = 9 ∧ s = 9))) ∨
  (w = 9 ∧ q = 11 ∧
    ((z = 4 ∧ s = 0) ∨
  (z = 5 ∧ s = 0) ∨
  (z = 6 ∧ s = 0) ∨
  (z = 9 ∧ s = 0))) ∨
  (w = 11 ∧ q = 14 ∧
    ((z = 11 ∧ s = 9) ∨
  (z = 12 ∧ s = 9) ∨
  (z = 13 ∧ s = 9))) ∨
  (w = 12 ∧ q = 14 ∧
    ((z = 5 ∧ s = 4) ∨
  (z = 6 ∧ s = 4) ∨
  (z = 6 ∧ s = 5) ∨
  (z = 7 ∧ s = 5) ∨
  (z = 8 ∧ s = 5) ∨
  (z = 9 ∧ s = 4) ∨
  (z = 9 ∧ s = 5) ∨
  (z = 9 ∧ s = 6) ∨
  (z = 10 ∧ s = 6) ∨
  (z = 11 ∧ s = 6) ∨
  (z = 12 ∧ s = 7) ∨
  (z = 13 ∧ s = 7) ∨
  (z = 14 ∧ s = 9))) ∨
  (w = 13 ∧ q = 14 ∧
    ((z = 6 ∧ s = 13) ∨
  (z = 7 ∧ s = 13) ∨
  (z = 8 ∧ s = 13) ∨
  (z = 9 ∧ s = 13) ∨
  (z = 9 ∧ s = 14) ∨
  (z = 10 ∧ s = 14) ∨
  (z = 11 ∧ s = 14) ∨
  (z = 11 ∧ s = 15) ∨
  (z = 12 ∧ s = 15) ∨
  (z = 13 ∧ s = 15) ∨
  (z = 14 ∧ s = 15) ∨
  (z = 14 ∧ s = 16) ∨
  (z = 15 ∧ s = 16))) ∨
  (w = 14 ∧ q = 14 ∧
    ((z = 9 ∧ s = 9))) ∨
  (w = 14 ∧ q = 15 ∧
    ((z = 7 ∧ s = 1) ∨
  (z = 8 ∧ s = 1) ∨
  (z = 9 ∧ s = 0) ∨
  (z = 11 ∧ s = 3) ∨
  (z = 12 ∧ s = 3) ∨
  (z = 13 ∧ s = 3) ∨
  (z = 14 ∧ s = 3) ∨
  (z = 14 ∧ s = 4) ∨
  (z = 15 ∧ s = 4) ∨
  (z = 16 ∧ s = 4) ∨
  (z = 16 ∧ s = 5))) ∨
  (w = 15 ∧ q = 15 ∧
    ((z = 8 ∧ s = 9) ∨
  (z = 9 ∧ s = 8) ∨
  (z = 9 ∧ s = 10) ∨
  (z = 10 ∧ s = 10) ∨
  (z = 11 ∧ s = 10) ∨
  (z = 14 ∧ s = 12) ∨
  (z = 15 ∧ s = 12) ∨
  (z = 16 ∧ s = 12) ∨
  (z = 16 ∧ s = 13) ∨
  (z = 17 ∧ s = 13))) ∨
  (w = 16 ∧ q = 15 ∧
    ((z = 9 ∧ s = 14) ∨
  (z = 9 ∧ s = 15) ∨
  (z = 9 ∧ s = 18) ∨
  (z = 10 ∧ s = 18) ∨
  (z = 11 ∧ s = 18))) ∨
  (w = 16 ∧ q = 16 ∧
    ((z = 11 ∧ s = 9) ∨
  (z = 12 ∧ s = 9) ∨
  (z = 13 ∧ s = 9) ∨
  (z = 14 ∧ s = 0) ∨
  (z = 14 ∧ s = 9) ∨
  (z = 15 ∧ s = 0) ∨
  (z = 16 ∧ s = 0))) ∨
  (w = 17 ∧ q = 16 ∧
    ((z = 15 ∧ s = 8) ∨
  (z = 16 ∧ s = 8) ∨
  (z = 16 ∧ s = 9) ∨
  (z = 17 ∧ s = 9) ∨
  (z = 18 ∧ s = 9))) ∨
  (w = 18 ∧ q = 16 ∧
    ((z = 1 ∧ s = 11) ∨
  (z = 2 ∧ s = 11) ∨
  (z = 3 ∧ s = 11) ∨
  (z = 4 ∧ s = 12) ∨
  (z = 5 ∧ s = 12) ∨
  (z = 6 ∧ s = 12) ∨
  (z = 6 ∧ s = 13) ∨
  (z = 7 ∧ s = 13) ∨
  (z = 9 ∧ s = 12) ∨
  (z = 9 ∧ s = 14))) := h
  unfold SixteenEleventhEightyFiveSupport
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (h)
  · exact Or.inr (Or.inl (h))
  · exact Or.inr (Or.inr (Or.inl (h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))))))
  · rcases h with ⟨hw,hq,hzs⟩
    rcases hzs with h | h | h | h | h
    · exact False.elim (hne hq h.2)
    · exact False.elim (hne hq h.2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw,hq,Or.inl (h)⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw,hq,Or.inr (Or.inl (h))⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw,hq,Or.inr (Or.inr (h))⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))

private theorem refined_seventeen (w q z s : Nat)
    (h : SixteenEleventhEightyFiveSupport w q z s) (hw : w = 17) : s = 9 := by
  unfold SixteenEleventhEightyFiveSupport at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h with ⟨hw',_,_⟩
    omega
  · rcases h.2.2 with h | h | h
    · exact h.2
    · exact h.2
    · exact h.2
  · rcases h with ⟨hw',_,_⟩
    omega

private theorem row_bit (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (i : Nat) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem low_step (q : Nat → Nat) (i : Nat) :
    carry q (i + 1) = (q i + carry q i) / 10 := by
  rfl

private theorem high_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) :
    carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    (folded_carry_transition q L i hi hq.2.2.2.1).2

private theorem ng_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - (i + 1))) % 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    folded_emission_no_overflow q L i hi hq.2.2.2.1 hc

private theorem grow_step (q : Nat → Nat) (L i : Nat)
    (hi : i + 1 < L) (hq : Admissible L q) (hc : carry q L = 1) :
    nextColumns q L (i + 1) =
      (q (i + 1) + carry q (i + 1)) % 10 +
      (q i + carry q (L - (i + 1))) % 10 := by
  have hi' : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have he := folded_emission_overflow q L (i + 1) hi hc
  rw [folded_delay_update q L i hi' hq.2.2.2.1] at he
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using he

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_future_constraints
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
    (∀ i, i + 1 < L + 1 →
      Compatible (nextColumns (Q (columnSum d L) L) L i)
        (nextColumns (Q (columnSum d L) L) L (i + 1))) ∧
    (∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) i ≤ 9) := by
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
  constructor
  · intro i hi
    have hcompat := canonical_three_nongrowth_adjacent
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7 i hi
    simpa only [← hBrow] using hcompat
  · have hsmall := canonical_three_nongrowth_small
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7
    simpa only [← hBrow] using hsmall

private theorem active_index (N i : Nat) (hN : 12 ≤ N) (hi : i ≤ 11) :
    i < N := by omega

private theorem weakened_width (L : Nat) (hL : 17 ≤ L) : 12 ≤ L := by omega

private theorem grown_width (L : Nat) (hL : 12 ≤ L) : 12 ≤ L + 1 := by omega

private theorem nine_div (b : Nat) (hb : b ≤ 1) :
    (9 + b) / 10 = b := by omega

private theorem small_div (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by omega

private theorem large_div (x b : Nat) (hx0 : 10 ≤ x) (hx1 : x ≤ 18)
    (hb : b ≤ 1) : (x + b) / 10 = 1 := by omega

private theorem seventeen_emission_bounds (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    10 ≤ (17 + a) % 10 + (17 + b) % 10 ∧
    (17 + a) % 10 + (17 + b) % 10 ≤ 18 := by omega

private theorem fifteen_emission_bounds (b : Nat) (hb : b ≤ 1) :
    10 ≤ (15 + 0) % 10 + (15 + b) % 10 ∧
    (15 + 0) % 10 + (15 + b) % 10 ≤ 18 := by omega

private theorem low_nine_one (q : Nat → Nat) (i : Nat)
    (hv : q i = 9) (hc : carry q i = 1) : carry q (i + 1) = 1 := by
  rw [low_step q i, hv, hc] <;> decide


private theorem low_before_nine_zero (q : Nat → Nat) (i : Nat)
    (hv : q i = 9) (hb : carry q i ≤ 1) (hn : carry q (i + 1) = 0) :
    carry q i = 0 := by
  have he : carry q (i + 1) = carry q i := by
    rw [low_step q i, hv]
    exact nine_div _ hb
  exact he.symm.trans hn

private theorem high_nine_transfer (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) (hv : q i = 9) :
    carry q (L - i) = carry q (L - (i + 1)) := by
  rw [high_step q L i hi hq, hv]
  exact nine_div _ (row_bit q L hq _ (Nat.sub_le L (i + 1)))

/-- The two actual future scans rule out a local triple that pairwise
Compatible tests alone permit. The fixed prefix supplies both low carries. -/
private theorem same_future_six_fifteen_impossible
    (B : Nat → Nat) (N : Nat) (hN : 12 ≤ N) (hB : Admissible N B)
    (h0 : carry B N = 0) (h1 : carry (nextColumns B N) N = 0)
    (hsmall : ∀ i, i < N → nextColumns (nextColumns B N) N i ≤ 9)
    (hB3 : B 3 = 17) (hB4 : B 4 = 9) (hB5 : B 5 = 9)
    (hB6 : B 6 = 9) (hB7 : B 7 = 9) (hB8 : B 8 = 9)
    (hB9 : B 9 = 6) (hB10 : B 10 = 15) : False := by
  have hC : Admissible N (nextColumns B N) := by
    simpa only [nextWidth, h0, if_true] using NormalizationBridge.admissible_next B N hB
  have hBL4 : carry B 4 = 1 := by
    rw [low_step B 3, hB3]
    exact large_div 17 _ (by decide) (by decide)
      (row_bit B N hB 3 (Nat.le_of_lt (active_index N 3 hN (by decide))))
  have hBL5 : carry B 5 = 1 := low_nine_one B 4 hB4 hBL4
  have hBL6 : carry B 6 = 1 := low_nine_one B 5 hB5 hBL5
  have hBL7 : carry B 7 = 1 := low_nine_one B 6 hB6 hBL6
  have hBL8 : carry B 8 = 1 := low_nine_one B 7 hB7 hBL7
  have hBL9 : carry B 9 = 1 := low_nine_one B 8 hB8 hBL8
  have hBL10 : carry B 10 = 0 := by
    rw [low_step B 9, hB9, hBL9] <;> decide

  have hBH10 : carry B (N - 10) = 1 := by
    rw [high_step B N 10 (active_index N 10 hN (by decide)) hB, hB10]
    exact large_div 15 _ (by decide) (by decide)
      (row_bit B N hB _ (Nat.sub_le N 11))
  have hBH9 : carry B (N - 9) = 0 := by
    rw [high_step B N 9 (active_index N 9 hN (by decide)) hB, hB9, hBH10] <;> decide
  have hBH8 : carry B (N - 8) = 0 :=
    (high_nine_transfer B N 8 (active_index N 8 hN (by decide)) hB hB8).trans hBH9
  have hBH7 : carry B (N - 7) = 0 :=
    (high_nine_transfer B N 7 (active_index N 7 hN (by decide)) hB hB7).trans hBH8
  have hBH6 : carry B (N - 6) = 0 :=
    (high_nine_transfer B N 6 (active_index N 6 hN (by decide)) hB hB6).trans hBH7
  have hBH5 : carry B (N - 5) = 0 :=
    (high_nine_transfer B N 5 (active_index N 5 hN (by decide)) hB hB5).trans hBH6
  have hBH4 : carry B (N - 4) = 0 :=
    (high_nine_transfer B N 4 (active_index N 4 hN (by decide)) hB hB4).trans hBH5
  have hC3bounds : 10 ≤ nextColumns B N 3 ∧ nextColumns B N 3 ≤ 18 := by
    rw [ng_step B N 3 (active_index N 3 hN (by decide)) hB h0, hB3, hBH4]
    exact seventeen_emission_bounds _ 0
      (row_bit B N hB 3 (Nat.le_of_lt (active_index N 3 hN (by decide)))) (by decide)
  have hC4 : nextColumns B N 4 = 9 := by
    rw [ng_step B N 4 (active_index N 4 hN (by decide)) hB h0, hB4, hBL4, hBH5] <;> decide
  have hC5 : nextColumns B N 5 = 9 := by
    rw [ng_step B N 5 (active_index N 5 hN (by decide)) hB h0, hB5, hBL5, hBH6] <;> decide
  have hC6 : nextColumns B N 6 = 9 := by
    rw [ng_step B N 6 (active_index N 6 hN (by decide)) hB h0, hB6, hBL6, hBH7] <;> decide
  have hC7 : nextColumns B N 7 = 9 := by
    rw [ng_step B N 7 (active_index N 7 hN (by decide)) hB h0, hB7, hBL7, hBH8] <;> decide
  have hC8 : nextColumns B N 8 = 9 := by
    rw [ng_step B N 8 (active_index N 8 hN (by decide)) hB h0, hB8, hBL8, hBH9] <;> decide
  have hCL4 : carry (nextColumns B N) 4 = 1 := by
    rw [low_step (nextColumns B N) 3]
    exact large_div _ _ hC3bounds.1 hC3bounds.2
      (row_bit (nextColumns B N) N hC 3 (Nat.le_of_lt (active_index N 3 hN (by decide))))
  have hCL5 : carry (nextColumns B N) 5 = 1 :=
    low_nine_one (nextColumns B N) 4 hC4 hCL4
  have hCL6 : carry (nextColumns B N) 6 = 1 :=
    low_nine_one (nextColumns B N) 5 hC5 hCL5
  have hCL7 : carry (nextColumns B N) 7 = 1 :=
    low_nine_one (nextColumns B N) 6 hC6 hCL6
  have hCL8 : carry (nextColumns B N) 8 = 1 :=
    low_nine_one (nextColumns B N) 7 hC7 hCL7
  have hCL9 : carry (nextColumns B N) 9 = 1 :=
    low_nine_one (nextColumns B N) 8 hC8 hCL8
  have hC9 : nextColumns B N 9 = 14 := by
    rw [ng_step B N 9 (active_index N 9 hN (by decide)) hB h0, hB9, hBL9, hBH10] <;> decide
  have hC10bounds : 10 ≤ nextColumns B N 10 ∧ nextColumns B N 10 ≤ 18 := by
    rw [ng_step B N 10 (active_index N 10 hN (by decide)) hB h0, hB10, hBL10]
    exact fifteen_emission_bounds _
      (row_bit B N hB _ (Nat.sub_le N 11))
  have hCH10 : carry (nextColumns B N) (N - 10) = 1 := by
    rw [high_step (nextColumns B N) N 10 (active_index N 10 hN (by decide)) hC]
    exact large_div _ _ hC10bounds.1 hC10bounds.2
      (row_bit (nextColumns B N) N hC _ (Nat.sub_le N 11))
  have hD9 : nextColumns (nextColumns B N) N 9 = 10 := by
    rw [ng_step (nextColumns B N) N 9 (active_index N 9 hN (by decide)) hC h1,
      hC9, hCL9, hCH10] <;> decide
  exact (by decide : ¬ (10 : Nat) ≤ 9)
    (hD9 ▸ hsmall 9 (active_index N 9 hN (by decide)))

/-- Symbolic Q-prefix transport into the SAME growing B row. -/
private theorem q_sixteen_eight_impossible
    (q : Nat → Nat) (L : Nat) (hL : 12 ≤ L) (hq : Admissible L q)
    (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (h2 : q 2 = 7) (h3 : q 3 = 9) (h4 : q 4 = 9)
    (h5 : q 5 = 9) (h6 : q 6 = 9) (h7 : q 7 = 9)
    (h8 : q 8 = 9) (hl9 : carry q 9 = 0)
    (h9 : q 9 = 16) (h10 : q 10 = 8) : False := by
  have hB : Admissible (L + 1) (nextColumns q L) := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hl8 : carry q 8 = 0 :=
    low_before_nine_zero q 8 h8
      (row_bit q L hq 8 (Nat.le_of_lt (active_index L 8 hL (by decide)))) hl9
  have hl7 : carry q 7 = 0 :=
    low_before_nine_zero q 7 h7
      (row_bit q L hq 7 (Nat.le_of_lt (active_index L 7 hL (by decide)))) hl8
  have hl6 : carry q 6 = 0 :=
    low_before_nine_zero q 6 h6
      (row_bit q L hq 6 (Nat.le_of_lt (active_index L 6 hL (by decide)))) hl7
  have hl5 : carry q 5 = 0 :=
    low_before_nine_zero q 5 h5
      (row_bit q L hq 5 (Nat.le_of_lt (active_index L 5 hL (by decide)))) hl6
  have hl4 : carry q 4 = 0 :=
    low_before_nine_zero q 4 h4
      (row_bit q L hq 4 (Nat.le_of_lt (active_index L 4 hL (by decide)))) hl5
  have hl3 : carry q 3 = 0 :=
    low_before_nine_zero q 3 h3
      (row_bit q L hq 3 (Nat.le_of_lt (active_index L 3 hL (by decide)))) hl4
  have hl10 : carry q 10 = 1 := by
    rw [low_step q 9, h9, hl9] <;> decide
  have hh9 : carry q (L - 9) = 1 := by
    rw [high_step q L 9 (active_index L 9 hL (by decide)) hq, h9]
    exact large_div 16 _ (by decide) (by decide)
      (row_bit q L hq _ (Nat.sub_le L 10))
  have hh10 : carry q (L - 10) = 0 := by
    rw [high_step q L 10 (active_index L 10 hL (by decide)) hq, h10]
    exact small_div 8 _ (by decide)
      (row_bit q L hq _ (Nat.sub_le L 11))
  have hh8 : carry q (L - 8) = 1 :=
    (high_nine_transfer q L 8 (active_index L 8 hL (by decide)) hq h8).trans hh9
  have hh7 : carry q (L - 7) = 1 :=
    (high_nine_transfer q L 7 (active_index L 7 hL (by decide)) hq h7).trans hh8
  have hh6 : carry q (L - 6) = 1 :=
    (high_nine_transfer q L 6 (active_index L 6 hL (by decide)) hq h6).trans hh7
  have hh5 : carry q (L - 5) = 1 :=
    (high_nine_transfer q L 5 (active_index L 5 hL (by decide)) hq h5).trans hh6
  have hh4 : carry q (L - 4) = 1 :=
    (high_nine_transfer q L 4 (active_index L 4 hL (by decide)) hq h4).trans hh5
  have hh3 : carry q (L - 3) = 1 :=
    (high_nine_transfer q L 3 (active_index L 3 hL (by decide)) hq h3).trans hh4
  have hB3 : nextColumns q L 3 = 17 := by
    rw [grow_step q L 2 (active_index L 3 hL (by decide)) hq hg,
      h3, hl3, h2, hh3] <;> decide
  have hB4 : nextColumns q L 4 = 9 := by
    rw [grow_step q L 3 (active_index L 4 hL (by decide)) hq hg,
      h4, hl4, h3, hh4] <;> decide
  have hB5 : nextColumns q L 5 = 9 := by
    rw [grow_step q L 4 (active_index L 5 hL (by decide)) hq hg,
      h5, hl5, h4, hh5] <;> decide
  have hB6 : nextColumns q L 6 = 9 := by
    rw [grow_step q L 5 (active_index L 6 hL (by decide)) hq hg,
      h6, hl6, h5, hh6] <;> decide
  have hB7 : nextColumns q L 7 = 9 := by
    rw [grow_step q L 6 (active_index L 7 hL (by decide)) hq hg,
      h7, hl7, h6, hh7] <;> decide
  have hB8 : nextColumns q L 8 = 9 := by
    rw [grow_step q L 7 (active_index L 8 hL (by decide)) hq hg,
      h8, hl8, h7, hh8] <;> decide
  have hB9 : nextColumns q L 9 = 6 := by
    rw [grow_step q L 8 (active_index L 9 hL (by decide)) hq hg,
      h9, hl9, h8, hh9] <;> decide
  have hB10 : nextColumns q L 10 = 15 := by
    rw [grow_step q L 9 (active_index L 10 hL (by decide)) hq hg,
      h10, hl10, h9, hh10] <;> decide
  exact same_future_six_fifteen_impossible (nextColumns q L) (L + 1)
    (grown_width L hL) hB h0 h1 hsmall hB3 hB4 hB5 hB6 hB7 hB8 hB9 hB10

private theorem actual_q_three_four_five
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
    Q (columnSum d L) L 3 = 9 ∧ Q (columnSum d L) L 4 = 9 ∧
    Q (columnSum d L) L 5 = 9 := by
  intro hUfour hUfive
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_, _, _, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8) (hUfour ▸ hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_, _, _, _, _, _, hQthree, hQfour, hQfive, _⟩ := hEight
      exact ⟨hQthree,hQfour,hQfive⟩
    · exact False.elim ((by decide : (8 : Nat) ≠ 9) (hUfive.symm.trans hNine.1))

private theorem actual_q_two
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
    (p : Nat → Nat) (W : Nat) (hp : Canonical (orbit 196 (t - 1)) p W) :
    Q (columnSum d L) L 2 = 7 := by
  have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
  rw [htime] at horbit
  have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
    exact horbit.symm
  have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hstep]
    exact hcan
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hpal8 : Palindrome
      (step (step (step (step (step (step (step (step (orbit 196 (t - 1)))))))))) := by
    simpa only [hstep] using hpal7
  exact OuterElevenResidualComposition.canonical_successor_two_forces_third_seven
    (orbit 196 (t - 1)) p d W L hp htarget hL
    hcU hcT hcR hQ hg h0 h1 h2 hpal8 hQone

private theorem q_admissible (U : Nat → Nat) (L : Nat) (hU : Admissible L U)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) : Admissible L (Q U L) := by
  have hT : Admissible L (T U L) := by
    simpa only [nextWidth, hcU, if_true] using NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [nextWidth, hcT, if_true] using NormalizationBridge.admissible_next (T U L) L hT
  simpa only [nextWidth, hcR, if_true] using NormalizationBridge.admissible_next (R U L) L hR

/-- Original17/14 actual-history contract, strengthened from87 to85 alternatives.
All five branch restrictions remain implications in the conclusion. -/
theorem actual196_0001000_ten_eight_four_nine_sixteen_eighty_five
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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 16 →
    17 ≤ L ∧ columnSum d L 6 = 3 ∧ Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧
    Q (columnSum d L) L 8 = 9 ∧ carry (Q (columnSum d L) L) 9 = 0 ∧
    9 ≤ columnSum d L 10 ∧ columnSum d L 10 ≤ 18 ∧
    SixteenTenthSupport (columnSum d L 10) (Q (columnSum d L) L 9) ∧
    SixteenIncomingEleventhSupport (columnSum d L 10) (columnSum d L 11) ∧
    ((columnSum d L 10) = 18 → (columnSum d L 11) ≤ 9) ∧
    SixteenEleventhEightyFiveSupport (columnSum d L 10) (Q (columnSum d L) L 9) (columnSum d L 11) (Q (columnSum d L) L 10) ∧
    (Q (columnSum d L) L 9 = 16 → Q (columnSum d L) L 10 ≠ 8) ∧
    (columnSum d L 10 = 17 → Q (columnSum d L) L 10 = 9) ∧
    SixteenEleventhCarrySupport (columnSum d L 10) (Q (columnSum d L) L 9) (columnSum d L 11) (Q (columnSum d L) L 10)
      (carry (columnSum d L) (L - 11)) (carry (T (columnSum d L) L) (L - 11)) (carry (R (columnSum d L) L) (L - 11))
      (carry (columnSum d L) (L - 12)) (carry (T (columnSum d L) L) (L - 12)) (carry (R (columnSum d L) L) (L - 12))
      (Q (columnSum d L) L 11) (carry (Q (columnSum d L) L) (L - 11)) (carry (Q (columnSum d L) L) (L - 10)) ∧
    (∃ (a p : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
      15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
      (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧
      (columnSum a V 9 = 2 ∨ columnSum a V 9 = 11) ∧
      columnSum p W 8 = 8 ∧ columnSum p W 9 = 8 ∧
      1 ≤ columnSum p W 10 ∧ columnSum p W 10 ≤ 12 ∧
      carry (columnSum a V) 9 = (columnSum a V 8 + 1) / 10 ∧
      carry (columnSum p W) 9 = 0 ∧ carry (columnSum p W) 10 = 0 ∧
      columnSum d L 10 = columnSum p W 10 % 10 + 8 +
        carry (columnSum p W) (W - 10) ∧
      carry (columnSum p W) (W - 10) =
        (columnSum p W 10 + carry (columnSum p W) (W - 11)) / 10 ∧
      carry (columnSum a V) 10 = columnSum a V 9 / 10 ∧
      carry (columnSum p W) 11 = columnSum p W 10 / 10 ∧
      columnSum d L 11 = (columnSum p W 11 + carry (columnSum p W) 11) % 10 +
        (columnSum p W 10 + carry (columnSum p W) (W - 11)) % 10 ∧
      carry (columnSum p W) (W - 11) =
        (columnSum p W 11 + carry (columnSum p W) (W - 12)) / 10) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightFourNineSixteenEleventh.actual196_0001000_ten_eight_four_nine_sixteen_eleventh
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hL17,hUsix,hQsix,hQseven,hQeight,hLowQ9,hU10lo,hU10hi,
    hCurrent,hIncoming,hEighteen,hOldSupport,hCuts,hHistory⟩ := hPrior
  have hHistorySaved := hHistory
  obtain ⟨_a,p,_V,W,_ha,hp,_hRest⟩ := hHistory
  have hQtwo := actual_q_two t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone p W hp
  obtain ⟨hQthree,hQfour,hQfive⟩ :=
    actual_q_three_four_five t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hUfour hUfive
  have hUad : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hQad := q_admissible (columnSum d L) L hUad hcU hcT hcR
  have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hExcluded : Q (columnSum d L) L 9 = 16 → Q (columnSum d L) L 10 ≠ 8 := by
    intro hQnine hQten
    exact q_sixteen_eight_impossible (Q (columnSum d L) L) L
      (weakened_width L hL17) hQad hg h0 h1 hFuture.2
      hQtwo hQthree hQfour hQfive hQsix hQseven hQeight hLowQ9 hQnine hQten
  have hSupport := refine_eighty_five (columnSum d L 10) (Q (columnSum d L) L 9)
    (columnSum d L 11) (Q (columnSum d L) L 10) hOldSupport hExcluded
  have hSeventeen : columnSum d L 10 = 17 → Q (columnSum d L) L 10 = 9 := by
    intro hw
    exact refined_seventeen _ _ _ _ hSupport hw
  exact ⟨hL17,hUsix,hQsix,hQseven,hQeight,hLowQ9,hU10lo,hU10hi,
    hCurrent,hIncoming,hEighteen,hSupport,hExcluded,hSeventeen,hCuts,hHistorySaved⟩

#print axioms actual196_0001000_ten_eight_four_nine_sixteen_eighty_five

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport
