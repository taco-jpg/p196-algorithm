import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenExclusion

/-!
SOURCE_ONLY_UNCOMPILED. This consumer retains the complete FourteenExclusion
conclusion, the original seventeen binders and fourteen premises, and the five
original branch implications. The surviving (9,5,9,0) branch has five joint
fourteenth-column rows. Each row binds U13, U14, T14, R14, Q14 and the SAME
reflected U/T/R cuts at L-15 and Q cut at L-14. The future B/C conclusion
retains its actual reflected cuts.

The proof uses one accepted Eighteen A/P witness, both actual growing joins,
and the actual B/C/D history. Width is derived internally from the original
palindrome hypothesis. Three additional incoming/future contradictions are
combined with the prior U13=17 -> U14!=16 exclusion. No separate scalar
witnesses, model execution, or native compilation are claimed. All source-only
tail dependencies and the selected ZeroTail repair remain explicit in metadata.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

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



private theorem small_sum_div (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega



private theorem zero_nine_carry (b : Nat) (hb : b ≤ 1)
    (h : 0 = (9 + b) / 10) : b = 0 := by omega


private theorem one_nine_carry (b : Nat) (hb : b ≤ 1)
    (h : 1 = (9 + b) / 10) : b = 1 := by omega


private theorem remainder_nine (p : Nat) (hp : 9 ≤ p) (hp' : p ≤ 13)
    (h : 9 = p % 10) : p = 9 := by omega


private theorem zero_eleven_predecessor (p b : Nat) (hp : p ≤ 18) (hb : b ≤ 1)
    (hz : 0 = p % 10) (hc : 1 = (p + b) / 10) : p = 10 := by omega


private theorem zero_twelfth_predecessor (p b : Nat) (hp : p ≤ 18) (hb : b ≤ 1)
    (h : 0 = (p + 1) % 10 + (10 + b) % 10) : p = 9 ∧ b = 0 := by
  have he : (10 + b) % 10 = b := by omega
  rw [he] at h
  omega


private theorem a10_cases (a x l b : Nat) (ha : a = 3 ∨ a = 12)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 9 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 6 ∨ x = 15 := by
  have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlow : (3 + l) / 10 = 0 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega
  · subst a
    have hlow : (12 + l) / 10 = 1 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega


private theorem a11_cases (a x l b : Nat) (ha : a = 6 ∨ a = 15)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 10 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 4 ∨ x = 13 := by
  have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlow : (6 + l) / 10 = 0 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega
  · subst a
    have hlow : (15 + l) / 10 = 1 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega


private theorem a12_cases (a x l b : Nat) (ha : a = 4 ∨ a = 13)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 9 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 5 ∨ x = 14 := by
  have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlow : (4 + l) / 10 = 0 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega
  · subst a
    have hlow : (13 + l) / 10 = 1 := by omega
    rw [hlow] at h
    rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega


private theorem incoming_prefix
    (P U : Nat → Nat) (W L : Nat) (hW : 16 ≤ W) (_hLW : L = W + 1)
    (hP : Admissible W P) (_hU : Admissible L U)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP8 : P 8 = 8) (hP9 : P 9 = 9)
    (hP10lo : 9 ≤ P 10) (hP10hi : P 10 ≤ 13)
    (hU10eq : U 10 = P 10 % 10) (hPCut10 : carry P (W - 10) = 1)
    (hU10 : U 10 = 9) (hU11 : U 11 = 0) :
    P 10 = 9 ∧ P 11 = 10 ∧ carry P 12 = 1 ∧ carry P (W - 11) = 1 := by
  have hi8 : 8 < W := Nat.lt_of_lt_of_le (by decide : 8 < 16) hW
  have hi10 : 10 < W := Nat.lt_of_lt_of_le (by decide : 10 < 16) hW
  have hi11 : 11 < W := Nat.lt_of_lt_of_le (by decide : 11 < 16) hW
  have hi12 : 12 < W := Nat.lt_of_lt_of_le (by decide : 12 < 16) hW
  have hi13 : 13 < W := Nat.lt_of_lt_of_le (by decide : 13 < 16) hW
  have hP10 : P 10 = 9 := by
    rw [hU10] at hU10eq
    exact remainder_nine _ hP10lo hP10hi hU10eq
  have hLow9 : carry P 9 = 0 := by
    rw [low_step P 8, hP8]
    exact small_sum_div 8 _ (by decide) (row_bit P W hP 8 (Nat.le_of_lt hi8))
  have hLow10 : carry P 10 = 0 := by
    rw [low_step P 9, hP9, hLow9]
  have hLow11 : carry P 11 = 0 := by
    rw [low_step P 10, hP10, hLow10]
  have hPCut11 : carry P (W - 11) = 1 := by
    have h : carry P (W - 10) = (P 10 + carry P (W - 11)) / 10 :=
      high_step P W 10 hi10 hP
    rw [hPCut10, hP10] at h
    exact one_nine_carry _ (row_bit P W hP _ (Nat.sub_le W 11)) h
  have hP11mod : 0 = P 11 % 10 := by
    have h : nextColumns P W 11 = (P 11 + carry P 11) % 10 +
        (P 10 + carry P (W - 11)) % 10 :=
      grow_step P W 10 hi11 hP hGrowP
    rw [hPU 11 (Nat.lt_trans hi11 (Nat.lt_succ_self W)),
      hU11, hLow11, hP10, hPCut11] at h
    exact h
  have hP11 : P 11 = 10 := by
    have h : carry P (W - 11) = (P 11 + carry P (W - 12)) / 10 :=
      high_step P W 11 hi11 hP
    rw [hPCut11] at h
    exact zero_eleven_predecessor _ _ (hP.2.2.1 11 hi11)
      (row_bit P W hP _ (Nat.sub_le W 12)) hP11mod h
  have hLow12 : carry P 12 = 1 := by
    rw [low_step P 11, hP11, hLow11]
  exact ⟨hP10, hP11, hLow12, hPCut11⟩


private theorem a11_delay_bounds (a b : Nat) (ha : a = 4 ∨ a = 13) (hb : b ≤ 1) :
    3 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 5 := by
  rcases ha with ha | ha <;> subst a <;> omega


private theorem parent_next_bounds
    (A P : Nat → Nat) (V i lo hi : Nat) (hIndex : i + 1 < V)
    (hA : Admissible V A) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hlo : lo ≤ (A i + carry A (V - (i + 1))) % 10)
    (hhi : (A i + carry A (V - (i + 1))) % 10 ≤ hi) :
    lo ≤ P (i + 1) ∧ P (i + 1) ≤ 9 + hi := by
  have h := grow_step A V i hIndex hA hGrowA
  rw [hAP (i + 1) (Nat.lt_trans hIndex (Nat.lt_succ_self V))] at h
  have hm : (A (i + 1) + carry A (i + 1)) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  omega


private theorem ancestor_common
    (A P : Nat → Nat) (V : Nat) (hV : 15 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA9 : A 9 = 3 ∨ A 9 = 12)
    (hP10 : P 10 = 9) (hP11 : P 11 = 10) :
    (A 10 = 6 ∨ A 10 = 15) ∧ (A 11 = 4 ∨ A 11 = 13) ∧ 3 ≤ P 12 := by
  have hi9 : 9 < V := Nat.lt_of_lt_of_le (by decide : 9 < 15) hV
  have hi10 : 10 < V := Nat.lt_of_lt_of_le (by decide : 10 < 15) hV
  have hi11 : 11 < V := Nat.lt_of_lt_of_le (by decide : 11 < 15) hV
  have hi12 : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 15) hV
  have hi13 : 13 < V := Nat.lt_of_lt_of_le (by decide : 13 < 15) hV
  have hA10 : A 10 = 6 ∨ A 10 = 15 := by
    have h : nextColumns A V 10 = (A 10 + carry A 10) % 10 +
        (A 9 + carry A (V - 10)) % 10 :=
      grow_step A V 9 hi10 hA hGrowA
    rw [hAP 10 (Nat.lt_trans hi10 (Nat.lt_succ_self V)), hP10,
      low_step A 9, high_step A V 10 hi10 hA] at h
    exact a10_cases _ _ _ _ hA9 (hA.2.2.1 10 hi10)
      (row_bit A V hA 9 (Nat.le_of_lt hi9))
      (row_bit A V hA _ (Nat.sub_le V 11)) h
  have hA11 : A 11 = 4 ∨ A 11 = 13 := by
    have h : nextColumns A V 11 = (A 11 + carry A 11) % 10 +
        (A 10 + carry A (V - 11)) % 10 :=
      grow_step A V 10 hi11 hA hGrowA
    rw [hAP 11 (Nat.lt_trans hi11 (Nat.lt_succ_self V)), hP11,
      low_step A 10, high_step A V 11 hi11 hA] at h
    exact a11_cases _ _ _ _ hA10 (hA.2.2.1 11 hi11)
      (row_bit A V hA 10 (Nat.le_of_lt hi10))
      (row_bit A V hA _ (Nat.sub_le V 12)) h
  have hDelay := a11_delay_bounds _ _ hA11
    (row_bit A V hA _ (Nat.sub_le V 12))
  have hBounds := parent_next_bounds A P V 11 3 5 hi12 hA hGrowA hAP
    hDelay.1 hDelay.2
  exact ⟨hA10, hA11, hBounds.1⟩


private theorem ancestor_twelve_nine
    (A P : Nat → Nat) (V : Nat) (hV : 15 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPrev : A 11 = 4 ∨ A 11 = 13) (hP : P 12 = 9) : A 12 = 5 ∨ A 12 = 14 := by
  have hi : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 15) hV
  have hp : 11 < V := Nat.lt_of_lt_of_le (by decide : 11 < 15) hV
  have h : nextColumns A V 12 = (A 12 + carry A 12) % 10 +
      (A 11 + carry A (V - 12)) % 10 :=
    grow_step A V 11 hi hA hGrowA
  rw [hAP 12 (Nat.lt_trans hi (Nat.lt_succ_self V)), hP,
    low_step A 11, high_step A V 12 hi hA] at h
  exact a12_cases _ _ _ _ hPrev (hA.2.2.1 12 hi)
    (row_bit A V hA 11 (Nat.le_of_lt hp))
    (row_bit A V hA _ (Nat.sub_le V 13)) h


private abbrev FutureB (U : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (Q U L) L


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

private theorem indexL (L i : Nat) (hL : 17 ≤ L) (hi : i < 17) : i < L :=
  Nat.lt_of_lt_of_le hi hL

private theorem indexB (L i : Nat) (hL : 17 ≤ L) (hi : i < 18) :
    i < L + 1 := by omega

private theorem a13_after_seven_cases (a x l b : Nat)
    (ha : a = 5 ∨ a = 14) (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 7 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 2 ∨ x = 11 := by
  have hq : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlo : (5 + l) / 10 = 0 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega
  · subst a
    have hlo : (14 + l) / 10 = 1 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega


private theorem a13_delay_bounds (a b : Nat)
    (ha : a = 2 ∨ a = 11) (hb : b ≤ 1) :
    1 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 3 := by
  rcases ha with ha | ha <;> subst a <;> omega


private theorem seventeen_after_nine (p b : Nat)
    (he : 17 = (p + 1) % 10 + 9) (hc : 0 = (p + b) / 10) :
    p = 7 := by omega


private theorem actual_width_room
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t + 7))) : 27 ≤ L := by
  have ht : 94 ≤ t := by
    by_cases hsmall : t + 7 ≤ 100
    · exact False.elim ((Lychrel196.no_palindrome_through_100 (t + 7) hsmall) hpal)
    · omega
  obtain ⟨e, W, hC, hLower, _hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  have hWL : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 t) e W hC).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 t) d L hcan)
  rw [hWL] at hLower
  omega


private theorem small_remainder (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) % 10 = x + b := by omega

private theorem nine_quotient_eq (b c : Nat) (hc : c ≤ 1)
    (he : b = (9 + c) / 10) : b = c := by omega

private theorem successor_cut_zero (u b : Nat) (hu : u = 17)
    (he : u = 17 + b) : b = 0 := by omega

private theorem successor_cut_one (u b : Nat) (hu : u = 18)
    (he : u = 17 + b) : b = 1 := by omega

private theorem ancestor_width_room (V W L : Nat)
    (hL : 27 ≤ L) (hWV : W = V + 1) (hLW : L = W + 1) :
    16 ≤ V ∧ 16 ≤ W := by omega

private def FutureFourteenCases (b c sb sc : Nat) : Prop :=
  (b = 1 ∧ (c = 3 ∨ c = 4)) ∨
  (b = 4 ∧ c = 9 ∧ sb = 0 ∧ sc = 0) ∨
  (b = 9 ∧ c = 9 ∧ sb = 0 ∧ sc = 0)

private theorem future_fourteen_scalar (b c d sb sc lc : Nat)
    (hb : 1 ≤ b) (hbq : b + sb ≤ 9) (hcq : c + sc ≤ 9)
    (hsb : sb ≤ 1) (hsc : sc ≤ 1) (hlc : lc ≤ 1)
    (hC : c = (b + 1) % 10 + (b + sb) % 10)
    (hD : d = (c + lc) % 10 + (c + sc) % 10)
    (hDsmall : d ≤ 9) : FutureFourteenCases b c sb sc := by
  by_cases hb9 : b = 9
  · have hsb0 : sb = 0 := by omega
    rw [hb9, hsb0] at hC
    have hc9 : c = 9 := hC
    have hsc0 : sc = 0 := by omega
    exact Or.inr (Or.inr ⟨hb9, hc9, hsb0, hsc0⟩)
  · have hblt : b + 1 < 10 := by omega
    have hbsl : b + sb < 10 := by omega
    rw [Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hbsl] at hC
    by_cases hc9 : c = 9
    · have hb4 : b = 4 := by omega
      have hsb0 : sb = 0 := by omega
      have hsc0 : sc = 0 := by omega
      exact Or.inr (Or.inl ⟨hb4, hc9, hsb0, hsc0⟩)
    · have hclt : c + lc < 10 := by omega
      have hcsl : c + sc < 10 := by omega
      rw [Nat.mod_eq_of_lt hclt, Nat.mod_eq_of_lt hcsl] at hD
      have hb1 : b = 1 := by omega
      have hc34 : c = 3 ∨ c = 4 := by omega
      exact Or.inl ⟨hb1, hc34⟩

private def FirstQFourteen (q k : Nat) : Prop :=
  (q = 2 ∧ k = 0) ∨ (q = 7 ∧ k = 0) ∨
  (q = 11 ∧ k = 1) ∨ (q = 16 ∧ k = 1)

private def SecondQFourteen (q k : Nat) : Prop :=
  (q = 2 ∧ k = 0) ∨ (q = 7 ∧ k = 0) ∨ (q = 9 ∧ k = 0) ∨
  (q = 11 ∧ k = 1) ∨ (q = 16 ∧ k = 1)

private theorem first_q_fourteen (q k e b : Nat)
    (hq : q ≤ 18) (hk : k ≤ 1) (he : e ≤ 1)
    (hcut : k = (q + e) / 10)
    (hB : b = q % 10 + (2 + k) % 10)
    (hb : b = 1 ∨ b = 4 ∨ b = 9) : FirstQFourteen q k := by
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hb with hb | hb | hb
  · subst b
    have hFalse : False := by omega
    exact False.elim hFalse
  · subst b
    rcases hk01 with hk0 | hk1
    · have hq2 : q = 2 := by omega
      exact Or.inl ⟨hq2, hk0⟩
    · have hq11 : q = 11 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hq11, hk1⟩))
  · subst b
    rcases hk01 with hk0 | hk1
    · have hq7 : q = 7 := by omega
      exact Or.inr (Or.inl ⟨hq7, hk0⟩)
    · have hq16 : q = 16 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨hq16, hk1⟩))

private theorem second_q_fourteen (q k e b : Nat)
    (hq : q ≤ 18) (hk : k ≤ 1) (he : e ≤ 1)
    (hcut : k = (q + e) / 10)
    (hB : b = (q + 1) % 10 + (11 + k) % 10)
    (hb : b = 1 ∨ b = 4 ∨ b = 9) : SecondQFourteen q k := by
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hb with hb | hb | hb
  · subst b
    have hk0 : k = 0 := by omega
    have hq9 : q = 9 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hq9, hk0⟩))
  · subst b
    rcases hk01 with hk0 | hk1
    · have hq2 : q = 2 := by omega
      exact Or.inl ⟨hq2, hk0⟩
    · have hq11 : q = 11 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq11, hk1⟩)))
  · subst b
    rcases hk01 with hk0 | hk1
    · have hq7 : q = 7 := by omega
      exact Or.inr (Or.inl ⟨hq7, hk0⟩)
    · have hq16 : q = 16 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq16, hk1⟩)))

private def RawFirstFourteen (u t r q a b c k : Nat) : Prop :=
  (u = 14 ∧ t = 9 ∧ r = 0 ∧ q = 2 ∧ a = 0 ∧ b = 1 ∧ c = 1 ∧ k = 0) ∨
  (u = 15 ∧ t = 11 ∧ r = 3 ∧ q = 7 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ k = 0) ∨
  (u = 15 ∧ t = 12 ∧ r = 5 ∧ q = 11 ∧ a = 1 ∧ b = 0 ∧ c = 0 ∧ k = 1) ∨
  (u = 16 ∧ t = 13 ∧ r = 7 ∧ q = 16 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ k = 1)

private theorem raw_first_fourteen_scalar (u t r q a b c k : Nat)
    (hu : u ≤ 18) (ht : t ≤ 18) (_hr : r ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 1 = (u + a) / 10) (hT : 1 = (t + b) / 10)
    (hR : 0 = (r + c) / 10)
    (hTe : t = (u + 1) % 10 + (u + a) % 10)
    (hRe : r = (t + 1) % 10 + (t + b) % 10)
    (hQe : q = (r + 1) % 10 + (r + c) % 10)
    (hcase : FirstQFourteen q k) : RawFirstFourteen u t r q a b c k := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hcase with hcase | hcase | hcase | hcase
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 14 ∧ t = 9 ∧ r = 0 ∧ a = 0 ∧ b = 1 ∧ c = 1 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inl ⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 15 ∧ t = 11 ∧ r = 3 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inr (Or.inl ⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩)
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 15 ∧ t = 12 ∧ r = 5 ∧ a = 1 ∧ b = 0 ∧ c = 0 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inr (Or.inr (Or.inl ⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩))
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 16 ∧ t = 13 ∧ r = 7 ∧ a = 0 ∧ b = 0 ∧ c = 1 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inr (Or.inr (Or.inr (⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩)))

private def RawSecondFourteen (u t r q a b c k : Nat) : Prop :=
  (u = 16 ∧ t = 14 ∧ r = 10 ∧ q = 2 ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ k = 0) ∨
  (u = 17 ∧ t = 16 ∧ r = 13 ∧ q = 7 ∧ a = 1 ∧ b = 0 ∧ c = 0 ∧ k = 0) ∨
  (u = 17 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0 ∧ k = 0) ∨
  (u = 18 ∧ t = 17 ∧ r = 15 ∧ q = 11 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ k = 1) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ k = 1)

private theorem raw_second_fourteen_scalar (u t r q a b c k : Nat)
    (_hu : u ≤ 18) (ht : t ≤ 18) (hr : r ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 1 = (u + a) / 10) (hT : 1 = (t + b) / 10)
    (hR : 1 = (r + c) / 10)
    (hTe : t = (u + 1) % 10 + (u + a) % 10)
    (hRe : r = (t + 1) % 10 + (t + b) % 10)
    (hQe : q = (r + 1) % 10 + (r + c) % 10)
    (hcase : SecondQFourteen q k) : RawSecondFourteen u t r q a b c k := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hcase with hcase | hcase | hcase | hcase | hcase
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 16 ∧ t = 14 ∧ r = 10 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inl ⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 17 ∧ t = 16 ∧ r = 13 ∧ a = 1 ∧ b = 0 ∧ c = 0 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inr (Or.inl ⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩)
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 17 ∧ t = 16 ∧ r = 14 ∧ a = 1 ∧ b = 1 ∧ c = 0 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inr (Or.inr (Or.inl ⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩))
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 18 ∧ t = 17 ∧ r = 15 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩)))
  · obtain ⟨hq, hk⟩ := hcase
    subst q
    subst k
    have hvals : u = 18 ∧ t = 18 ∧ r = 17 ∧ a = 1 ∧ b = 0 ∧ c = 1 := by
      rcases ha01 with ha0 | ha1 <;> subst a
      all_goals rcases hb01 with hb0 | hb1 <;> subst b
      all_goals rcases hc01 with hc0 | hc1 <;> subst c
      all_goals repeat' apply And.intro
      all_goals omega
    obtain ⟨hu, ht, hr, ha, hb, hc⟩ := hvals
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hu, ht, hr, hq, ha, hb, hc, rfl⟩))))

private theorem eighteen_after_nine (p b : Nat)
    (he : 18 = (p + 1) % 10 + 9) (hc : 0 = (p + b) / 10) :
    p = 8 := by omega

private theorem fifteen_after_seven (p b c : Nat)
    (hp : p ≤ 12) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : 15 = p % 10 + 7 + b) (hcut : b = (p + c) / 10) :
    p = 8 ∧ b = 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with hb' | hb' <;> subst b <;> omega

private theorem seventeen_after_eight (p b c : Nat)
    (hp : p ≤ 13) (hb : b ≤ 1) (_hc : c ≤ 1)
    (he : 17 = p % 10 + 8 + b) (hcut : b = (p + c) / 10) :
    p = 9 ∧ b = 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with hb' | hb' <;> subst b <;> omega

private theorem eighteen_after_eight (p b c : Nat)
    (hp : p ≤ 13) (hb : b ≤ 1) (_hc : c ≤ 1)
    (he : 18 = p % 10 + 8 + b) (hcut : b = (p + c) / 10) :
    p = 9 ∧ b = 1 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with hb' | hb' <;> subst b <;> omega

private theorem a13_after_eight_cases (a x l b : Nat)
    (ha : a = 5 ∨ a = 14) (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 8 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 3 ∨ x = 12 := by
  have hq : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlo : (5 + l) / 10 = 0 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega
  · subst a
    have hlo : (14 + l) / 10 = 1 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega

private theorem a14_after_eight_cases (a x l b : Nat)
    (ha : a = 2 ∨ a = 11) (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 8 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 6 ∨ x = 15 := by
  have hq : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlo : (2 + l) / 10 = 0 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega
  · subst a
    have hlo : (11 + l) / 10 = 1 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega

private theorem a14_after_nine_second_cases (a x l b : Nat)
    (ha : a = 3 ∨ a = 12) (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : 9 = (x + (a + l) / 10) % 10 + (a + (x + b) / 10) % 10) :
    x = 6 ∨ x = 15 := by
  have hq : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases ha with ha | ha
  · subst a
    have hlo : (3 + l) / 10 = 0 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega
  · subst a
    have hlo : (12 + l) / 10 = 1 := by omega
    rcases hq with hq | hq <;> rw [hlo, hq] at h <;> omega

private theorem a13_second_delay_bounds (a b : Nat)
    (ha : a = 3 ∨ a = 12) (hb : b ≤ 1) :
    2 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 4 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem a14_six_fifteen_delay_bounds (a b : Nat)
    (ha : a = 6 ∨ a = 15) (hb : b ≤ 1) :
    5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 7 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem first_u15_nine_scalar (p u b c d : Nat)
    (_hp : 5 ≤ p) (hb : b ≤ 1)
    (_hP : b = (p + c) / 10) (hU : 0 = (u + d) / 10)
    (he : u = p % 10 + 8 + b) : u = 9 := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with hb0 | hb1 <;> subst b <;> omega

private theorem second_u15_lower_scalar (p u c : Nat)
    (hp : 5 ≤ p) (hP : 0 = (p + c) / 10)
    (he : u = p % 10 + 9) : 14 ≤ u := by omega

private theorem third_u15_nine_scalar (p u c d : Nat)
    (_hp : p ≤ 16) (_hP : 1 = (p + c) / 10)
    (hU : 1 = (u + d) / 10) (hd : d ≤ 1)
    (he : u = p % 10) : u = 9 := by omega

private theorem ancestor_thirteen_seven
    (A P : Nat → Nat) (V : Nat) (hV : 16 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA12 : A 12 = 5 ∨ A 12 = 14) (hP13 : P 13 = 7) :
    A 13 = 2 ∨ A 13 = 11 := by
  have hi12 : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 16) hV
  have hi13 : 13 < V := Nat.lt_of_lt_of_le (by decide : 13 < 16) hV
  have h : nextColumns A V 13 = (A 13 + carry A 13) % 10 +
      (A 12 + carry A (V - 13)) % 10 :=
    grow_step A V 12 hi13 hA hGrowA
  rw [hAP 13 (Nat.lt_trans hi13 (Nat.lt_succ_self V)), hP13,
    low_step A 12, high_step A V 13 hi13 hA] at h
  exact a13_after_seven_cases _ _ _ _ hA12 (hA.2.2.1 13 hi13)
    (row_bit A V hA 12 (Nat.le_of_lt hi12))
    (row_bit A V hA _ (Nat.sub_le V 14)) h

private theorem ancestor_thirteen_eight
    (A P : Nat → Nat) (V : Nat) (hV : 16 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA12 : A 12 = 5 ∨ A 12 = 14) (hP13 : P 13 = 8) :
    A 13 = 3 ∨ A 13 = 12 := by
  have hi12 : 12 < V := Nat.lt_of_lt_of_le (by decide : 12 < 16) hV
  have hi13 : 13 < V := Nat.lt_of_lt_of_le (by decide : 13 < 16) hV
  have h : nextColumns A V 13 = (A 13 + carry A 13) % 10 +
      (A 12 + carry A (V - 13)) % 10 :=
    grow_step A V 12 hi13 hA hGrowA
  rw [hAP 13 (Nat.lt_trans hi13 (Nat.lt_succ_self V)), hP13,
    low_step A 12, high_step A V 13 hi13 hA] at h
  exact a13_after_eight_cases _ _ _ _ hA12 (hA.2.2.1 13 hi13)
    (row_bit A V hA 12 (Nat.le_of_lt hi12))
    (row_bit A V hA _ (Nat.sub_le V 14)) h

private theorem ancestor_fourteen_eight
    (A P : Nat → Nat) (V : Nat) (hV : 16 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA13 : A 13 = 2 ∨ A 13 = 11) (hP14 : P 14 = 8) :
    A 14 = 6 ∨ A 14 = 15 := by
  have hi13 : 13 < V := Nat.lt_of_lt_of_le (by decide : 13 < 16) hV
  have hi14 : 14 < V := Nat.lt_of_lt_of_le (by decide : 14 < 16) hV
  have h : nextColumns A V 14 = (A 14 + carry A 14) % 10 +
      (A 13 + carry A (V - 14)) % 10 :=
    grow_step A V 13 hi14 hA hGrowA
  rw [hAP 14 (Nat.lt_trans hi14 (Nat.lt_succ_self V)), hP14,
    low_step A 13, high_step A V 14 hi14 hA] at h
  exact a14_after_eight_cases _ _ _ _ hA13 (hA.2.2.1 14 hi14)
    (row_bit A V hA 13 (Nat.le_of_lt hi13))
    (row_bit A V hA _ (Nat.sub_le V 15)) h

private theorem ancestor_fourteen_nine_second
    (A P : Nat → Nat) (V : Nat) (hV : 16 ≤ V) (hA : Admissible V A)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA13 : A 13 = 3 ∨ A 13 = 12) (hP14 : P 14 = 9) :
    A 14 = 6 ∨ A 14 = 15 := by
  have hi13 : 13 < V := Nat.lt_of_lt_of_le (by decide : 13 < 16) hV
  have hi14 : 14 < V := Nat.lt_of_lt_of_le (by decide : 14 < 16) hV
  have h : nextColumns A V 14 = (A 14 + carry A 14) % 10 +
      (A 13 + carry A (V - 14)) % 10 :=
    grow_step A V 13 hi14 hA hGrowA
  rw [hAP 14 (Nat.lt_trans hi14 (Nat.lt_succ_self V)), hP14,
    low_step A 13, high_step A V 14 hi14 hA] at h
  exact a14_after_nine_second_cases _ _ _ _ hA13 (hA.2.2.1 14 hi14)
    (row_bit A V hA 13 (Nat.le_of_lt hi13))
    (row_bit A V hA _ (Nat.sub_le V 15)) h

private theorem incoming_thirteen_prefix
    (A P U : Nat → Nat) (V W L : Nat)
    (hV : 16 ≤ V) (hW : 16 ≤ W) (hLW : L = W + 1)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA9 : A 9 = 3 ∨ A 9 = 12) (hP8 : P 8 = 8) (hP9 : P 9 = 9)
    (hP10lo : 9 ≤ P 10) (hP10hi : P 10 ≤ 13)
    (hU10eq : U 10 = P 10 % 10) (hPCut10 : carry P (W - 10) = 1)
    (hU10 : U 10 = 9) (hU11 : U 11 = 0) (hU12 : U 12 = 0) :
    P 12 = 9 ∧ carry P 13 = 1 ∧ carry P (W - 13) = 0 ∧
      (A 12 = 5 ∨ A 12 = 14) := by
  have hi12 : 12 < W := Nat.lt_of_lt_of_le (by decide : 12 < 16) hW
  obtain ⟨hP10, hP11, hPLow12, _hPCut11⟩ :=
    incoming_prefix P U W L hW hLW hP hU hGrowP hPU
      hP8 hP9 hP10lo hP10hi hU10eq hPCut10 hU10 hU11
  have hEmit12 : nextColumns P W 12 = (P 12 + carry P 12) % 10 +
      (P 11 + carry P (W - 12)) % 10 :=
    grow_step P W 11 hi12 hP hGrowP
  rw [hPU 12 (Nat.lt_trans hi12 (Nat.lt_succ_self W)),
    hU12, hPLow12, hP11] at hEmit12
  obtain ⟨hP12, hPCut12⟩ := zero_twelfth_predecessor _ _ (hP.2.2.1 12 hi12)
    (row_bit P W hP _ (Nat.sub_le W 12)) hEmit12
  have hPLow13 : carry P 13 = 1 := by
    rw [low_step P 12, hP12, hPLow12]
  have hHigh12 : carry P (W - 12) = (P 12 + carry P (W - 13)) / 10 :=
    high_step P W 12 hi12 hP
  rw [hPCut12, hP12] at hHigh12
  have hPCut13 : carry P (W - 13) = 0 :=
    zero_nine_carry _ (row_bit P W hP _ (Nat.sub_le W 13)) hHigh12
  have hV15 : 15 ≤ V := Nat.le_trans (by decide : 15 ≤ 16) hV
  obtain ⟨_hA10, hA11, _hP12Lower⟩ :=
    ancestor_common A P V hV15 hA hGrowA hAP hA9 hP10 hP11
  have hA12 : A 12 = 5 ∨ A 12 = 14 :=
    ancestor_twelve_nine A P V hV15 hA hGrowA hAP hA11 hP12
  exact ⟨hP12, hPLow13, hPCut13, hA12⟩

private theorem incoming_first_fifteen_nine
    (A P U : Nat → Nat) (V W L : Nat)
    (hV : 16 ≤ V) (hW : 16 ≤ W) (hL : 17 ≤ L)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP12 : P 12 = 9) (hPLow13 : carry P 13 = 1)
    (hPCut13 : carry P (W - 13) = 0) (hA12 : A 12 = 5 ∨ A 12 = 14)
    (hU13 : U 13 = 17) (hU14 : U 14 = 15)
    (hUHigh15 : carry U (L - 15) = 0) : U 15 = 9 := by
  have hi13 : 13 < W := Nat.lt_of_lt_of_le (by decide : 13 < 16) hW
  have hi14 : 14 < W := Nat.lt_of_lt_of_le (by decide : 14 < 16) hW
  have hi15 : 15 < W := Nat.lt_of_lt_of_le (by decide : 15 < 16) hW
  have hEmit13 : nextColumns P W 13 = (P 13 + carry P 13) % 10 +
      (P 12 + carry P (W - 13)) % 10 :=
    grow_step P W 12 hi13 hP hGrowP
  rw [hPU 13 (Nat.lt_trans hi13 (Nat.lt_succ_self W)),
    hU13, hPLow13, hP12, hPCut13] at hEmit13
  have hHigh13 : carry P (W - 13) = (P 13 + carry P (W - 14)) / 10 :=
    high_step P W 13 hi13 hP
  rw [hPCut13] at hHigh13
  have hP13 : P 13 = 7 := seventeen_after_nine _ _ hEmit13 hHigh13
  have hPLow14 : carry P 14 = 0 := by
    rw [low_step P 13, hP13, hPLow13]
  have hA13 : A 13 = 2 ∨ A 13 = 11 :=
    ancestor_thirteen_seven A P V hV hA hGrowA hAP hA12 hP13
  have hDelay13 := a13_delay_bounds _ _ hA13
    (row_bit A V hA _ (Nat.sub_le V 14))
  have hP14Bounds := parent_next_bounds A P V 13 1 3
    (Nat.lt_of_lt_of_le (by decide : 14 < 16) hV) hA hGrowA hAP
    hDelay13.1 hDelay13.2
  have hEmit14 : nextColumns P W 14 = (P 14 + carry P 14) % 10 +
      (P 13 + carry P (W - 14)) % 10 :=
    grow_step P W 13 hi14 hP hGrowP
  rw [hPU 14 (Nat.lt_trans hi14 (Nat.lt_succ_self W)),
    hU14, hPLow14, hP13] at hEmit14
  have hPBit14 := row_bit P W hP _ (Nat.sub_le W 14)
  have hPBit15 := row_bit P W hP _ (Nat.sub_le W 15)
  have hHigh14 : carry P (W - 14) = (P 14 + carry P (W - 15)) / 10 :=
    high_step P W 14 hi14 hP
  rw [Nat.add_zero, small_remainder 7 _ (by decide) hPBit14] at hEmit14
  have he14 : 15 = P 14 % 10 + 7 + carry P (W - 14) :=
    hEmit14.trans (Nat.add_assoc _ _ _).symm
  obtain ⟨hP14, _hPCut14⟩ :=
    fifteen_after_seven _ _ _ hP14Bounds.2 hPBit14 hPBit15 he14 hHigh14
  have hPLow15 : carry P 15 = 0 := by
    rw [low_step P 14, hP14, hPLow14]
  have hA14 : A 14 = 6 ∨ A 14 = 15 :=
    ancestor_fourteen_eight A P V hV hA hGrowA hAP hA13 hP14
  have hDelay14 := a14_six_fifteen_delay_bounds _ _ hA14
    (row_bit A V hA _ (Nat.sub_le V 15))
  have hP15Bounds := parent_next_bounds A P V 14 5 7
    (Nat.lt_of_lt_of_le (by decide : 15 < 16) hV) hA hGrowA hAP
    hDelay14.1 hDelay14.2
  have hEmit15 : nextColumns P W 15 = (P 15 + carry P 15) % 10 +
      (P 14 + carry P (W - 15)) % 10 :=
    grow_step P W 14 hi15 hP hGrowP
  rw [hPU 15 (Nat.lt_trans hi15 (Nat.lt_succ_self W)), hPLow15, hP14] at hEmit15
  rw [Nat.add_zero, small_remainder 8 _ (by decide) hPBit15] at hEmit15
  have he15 : U 15 = P 15 % 10 + 8 + carry P (W - 15) :=
    hEmit15.trans (Nat.add_assoc _ _ _).symm
  have hHigh15 : carry P (W - 15) = (P 15 + carry P (W - 16)) / 10 :=
    high_step P W 15 hi15 hP
  have hUHigh : carry U (L - 15) = (U 15 + carry U (L - 16)) / 10 :=
    high_step U L 15 (indexL L 15 hL (by decide)) hU
  rw [hUHigh15] at hUHigh
  exact first_u15_nine_scalar _ _ _ _ _ hP15Bounds.1 hPBit15 hHigh15 hUHigh he15

private theorem incoming_second_fourteenth_data
    (A P U : Nat → Nat) (V W : Nat)
    (hV : 16 ≤ V) (hW : 16 ≤ W)
    (hA : Admissible V A) (hP : Admissible W P)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP12 : P 12 = 9) (hPLow13 : carry P 13 = 1)
    (hPCut13 : carry P (W - 13) = 0) (hA12 : A 12 = 5 ∨ A 12 = 14)
    (hU13 : U 13 = 18) (hU14 : U 14 = 17 ∨ U 14 = 18) :
    5 ≤ P 15 ∧ P 15 ≤ 16 ∧ U 14 = 17 + carry P (W - 15) ∧
    U 15 = P 15 % 10 + (9 + carry P (W - 15)) % 10 := by
  have hi13 : 13 < W := Nat.lt_of_lt_of_le (by decide : 13 < 16) hW
  have hi14 : 14 < W := Nat.lt_of_lt_of_le (by decide : 14 < 16) hW
  have hi15 : 15 < W := Nat.lt_of_lt_of_le (by decide : 15 < 16) hW
  have hEmit13 : nextColumns P W 13 = (P 13 + carry P 13) % 10 +
      (P 12 + carry P (W - 13)) % 10 :=
    grow_step P W 12 hi13 hP hGrowP
  rw [hPU 13 (Nat.lt_trans hi13 (Nat.lt_succ_self W)),
    hU13, hPLow13, hP12, hPCut13] at hEmit13
  have hHigh13 : carry P (W - 13) = (P 13 + carry P (W - 14)) / 10 :=
    high_step P W 13 hi13 hP
  rw [hPCut13] at hHigh13
  have hP13 : P 13 = 8 := eighteen_after_nine _ _ hEmit13 hHigh13
  have hPLow14 : carry P 14 = 0 := by
    rw [low_step P 13, hP13, hPLow13]
  have hA13 : A 13 = 3 ∨ A 13 = 12 :=
    ancestor_thirteen_eight A P V hV hA hGrowA hAP hA12 hP13
  have hDelay13 := a13_second_delay_bounds _ _ hA13
    (row_bit A V hA _ (Nat.sub_le V 14))
  have hP14Bounds := parent_next_bounds A P V 13 2 4
    (Nat.lt_of_lt_of_le (by decide : 14 < 16) hV) hA hGrowA hAP
    hDelay13.1 hDelay13.2
  have hEmit14 : nextColumns P W 14 = (P 14 + carry P 14) % 10 +
      (P 13 + carry P (W - 14)) % 10 :=
    grow_step P W 13 hi14 hP hGrowP
  rw [hPU 14 (Nat.lt_trans hi14 (Nat.lt_succ_self W)), hPLow14, hP13] at hEmit14
  have hPBit14 := row_bit P W hP _ (Nat.sub_le W 14)
  have hPBit15 := row_bit P W hP _ (Nat.sub_le W 15)
  have hHigh14 : carry P (W - 14) = (P 14 + carry P (W - 15)) / 10 :=
    high_step P W 14 hi14 hP
  rw [Nat.add_zero, small_remainder 8 _ (by decide) hPBit14] at hEmit14
  have he14 : U 14 = P 14 % 10 + 8 + carry P (W - 14) :=
    hEmit14.trans (Nat.add_assoc _ _ _).symm
  have hP14 : P 14 = 9 := by
    rcases hU14 with h17 | h18
    · rw [h17] at he14
      exact (seventeen_after_eight _ _ _ hP14Bounds.2 hPBit14 hPBit15 he14 hHigh14).1
    · rw [h18] at he14
      exact (eighteen_after_eight _ _ _ hP14Bounds.2 hPBit14 hPBit15 he14 hHigh14).1
  rw [hP14] at hHigh14
  have hEqualCut : carry P (W - 14) = carry P (W - 15) :=
    nine_quotient_eq _ _ hPBit15 hHigh14
  have hU14eq : U 14 = 17 + carry P (W - 15) := by
    rw [hP14, hEqualCut] at he14
    exact he14
  have hPLow15 : carry P 15 = 0 := by
    rw [low_step P 14, hP14, hPLow14]
  have hA14 : A 14 = 6 ∨ A 14 = 15 :=
    ancestor_fourteen_nine_second A P V hV hA hGrowA hAP hA13 hP14
  have hDelay14 := a14_six_fifteen_delay_bounds _ _ hA14
    (row_bit A V hA _ (Nat.sub_le V 15))
  have hP15Bounds := parent_next_bounds A P V 14 5 7
    (Nat.lt_of_lt_of_le (by decide : 15 < 16) hV) hA hGrowA hAP
    hDelay14.1 hDelay14.2
  have hEmit15 : nextColumns P W 15 = (P 15 + carry P 15) % 10 +
      (P 14 + carry P (W - 15)) % 10 :=
    grow_step P W 14 hi15 hP hGrowP
  rw [hPU 15 (Nat.lt_trans hi15 (Nat.lt_succ_self W)), hPLow15, hP14] at hEmit15
  exact ⟨hP15Bounds.1, hP15Bounds.2, hU14eq, hEmit15⟩

private theorem large_low_one (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N)
    (hlo : 11 ≤ q i) (hhi : q i ≤ 18) : carry q (i + 1) = 1 := by
  rw [low_step q i]
  have hb := row_bit q N hq i (Nat.le_of_lt hi)
  omega

private theorem actual_future_fourteen
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (FutureB U L))
    (hC : Admissible (L + 1) (T (FutureB U L) (L + 1)))
    (hg : carry (Q U L) L = 1)
    (hcB : carry (FutureB U L) (L + 1) = 0)
    (hcC : carry (T (FutureB U L) (L + 1)) (L + 1) = 0)
    (hQ11 : Q U L 11 = 7) (hQ12 : Q U L 12 = 7)
    (hQ13 : Q U L 13 = 2 ∨ Q U L 13 = 11)
    (hB13 : FutureB U L 13 = 9)
    (hBHigh14 : carry (FutureB U L) (L + 1 - 14) = 0)
    (hCHigh14 : carry (T (FutureB U L) (L + 1)) (L + 1 - 14) = 0)
    (hD14 : R (FutureB U L) (L + 1) 14 ≤ 9) :
    FutureFourteenCases (FutureB U L 14) (T (FutureB U L) (L + 1) 14)
      (carry (FutureB U L) (L + 1 - 15))
      (carry (T (FutureB U L) (L + 1)) (L + 1 - 15)) := by
  have hQLow12 : carry (Q U L) 12 = 0 := by
    rw [low_step (Q U L) 11, hQ11]
    exact small_sum_div 7 _ (by decide)
      (row_bit (Q U L) L hQ 11 (Nat.le_of_lt (indexL L 11 hL (by decide))))
  have hQHigh12 : carry (Q U L) (L - 12) = 0 := by
    rw [high_step (Q U L) L 12 (indexL L 12 hL (by decide)) hQ, hQ12]
    exact small_sum_div 7 _ (by decide)
      (row_bit (Q U L) L hQ _ (Nat.sub_le L 13))
  have hB12 : FutureB U L 12 = 14 := by
    have h : FutureB U L 12 =
        (Q U L 12 + carry (Q U L) 12) % 10 +
        (Q U L 11 + carry (Q U L) (L - 12)) % 10 :=
      grow_step (Q U L) L 11 (indexL L 12 hL (by decide)) hQ hg
    rw [hQ12, hQLow12, hQ11, hQHigh12] at h
    exact h
  have hBLow13 : carry (FutureB U L) 13 = 1 :=
    large_low_one (FutureB U L) (L + 1) 12 hB
      (indexB L 12 hL (by decide)) (by rw [hB12]; decide) (by rw [hB12]; decide)
  have hBLow14 : carry (FutureB U L) 14 = 1 := by
    rw [low_step (FutureB U L) 13, hB13, hBLow13]
  have hBstep : FutureB U L 14 =
      (Q U L 14 + carry (Q U L) 14) % 10 +
      (Q U L 13 + carry (Q U L) (L - 14)) % 10 :=
    grow_step (Q U L) L 13 (indexL L 14 hL (by decide)) hQ hg
  have hBLower : 1 ≤ FutureB U L 14 := by
    have hb := row_bit (Q U L) L hQ _ (Nat.sub_le L 14)
    rcases hQ13 with hq | hq <;> rw [hq] at hBstep <;> omega
  have hBH : carry (FutureB U L) (L + 1 - 14) =
      (FutureB U L 14 + carry (FutureB U L) (L + 1 - 15)) / 10 :=
    high_step (FutureB U L) (L + 1) 14 (indexB L 14 hL (by decide)) hB
  have hCH : carry (T (FutureB U L) (L + 1)) (L + 1 - 14) =
      (T (FutureB U L) (L + 1) 14 +
        carry (T (FutureB U L) (L + 1)) (L + 1 - 15)) / 10 :=
    high_step (T (FutureB U L) (L + 1)) (L + 1) 14
      (indexB L 14 hL (by decide)) hC
  rw [hBHigh14] at hBH
  rw [hCHigh14] at hCH
  have hCstep : T (FutureB U L) (L + 1) 14 =
      (FutureB U L 14 + 1) % 10 +
      (FutureB U L 14 + carry (FutureB U L) (L + 1 - 15)) % 10 := by
    have h := ng_step (FutureB U L) (L + 1) 14
      (indexB L 14 hL (by decide)) hB hcB
    rw [hBLow14] at h
    exact h
  have hDstep : R (FutureB U L) (L + 1) 14 =
      (T (FutureB U L) (L + 1) 14 + carry (T (FutureB U L) (L + 1)) 14) % 10 +
      (T (FutureB U L) (L + 1) 14 +
        carry (T (FutureB U L) (L + 1)) (L + 1 - 15)) % 10 :=
    ng_step (T (FutureB U L) (L + 1)) (L + 1) 14
      (indexB L 14 hL (by decide)) hC hcC
  exact future_fourteen_scalar _ _ _ _ _ _ hBLower (by omega) (by omega)
    (row_bit (FutureB U L) (L + 1) hB _ (Nat.sub_le (L + 1) 15))
    (row_bit (T (FutureB U L) (L + 1)) (L + 1) hC _ (Nat.sub_le (L + 1) 15))
    (row_bit (T (FutureB U L) (L + 1)) (L + 1) hC 14
      (Nat.le_of_lt (indexB L 14 hL (by decide))))
    hCstep hDstep hD14

private theorem actual_raw_first_fourteen
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hU13 : U 13 = 17) (hT13 : T U L 13 = 15)
    (hR13 : R U L 13 = 11) (hQ13 : Q U L 13 = 2)
    (hUHigh14 : carry U (L - 14) = 1)
    (hTHigh14 : carry (T U L) (L - 14) = 1)
    (hRHigh14 : carry (R U L) (L - 14) = 0)
    (hBcases : FutureB U L 14 = 1 ∨ FutureB U L 14 = 4 ∨ FutureB U L 14 = 9) :
    RawFirstFourteen (U 14) (T U L 14) (R U L 14) (Q U L 14)
      (carry U (L - 15)) (carry (T U L) (L - 15))
      (carry (R U L) (L - 15)) (carry (Q U L) (L - 14)) := by
  have hi13 := indexL L 13 hL (by decide)
  have hi14 := indexL L 14 hL (by decide)
  have hULow14 : carry U 14 = 1 :=
    large_low_one U L 13 hU hi13 (by rw [hU13]; decide) (by rw [hU13]; decide)
  have hTLow14 : carry (T U L) 14 = 1 :=
    large_low_one (T U L) L 13 hT hi13 (by rw [hT13]; decide) (by rw [hT13]; decide)
  have hRLow14 : carry (R U L) 14 = 1 :=
    large_low_one (R U L) L 13 hR hi13 (by rw [hR13]; decide) (by rw [hR13]; decide)
  have hQLow14 : carry (Q U L) 14 = 0 := by
    rw [low_step (Q U L) 13, hQ13]
    have hb := row_bit (Q U L) L hQ 13 (Nat.le_of_lt hi13)
    omega
  have hBstep : FutureB U L 14 =
      (Q U L 14 + carry (Q U L) 14) % 10 +
      (Q U L 13 + carry (Q U L) (L - 14)) % 10 :=
    grow_step (Q U L) L 13 hi14 hQ hg
  rw [hQLow14, hQ13, Nat.add_zero] at hBstep
  have hQHigh : carry (Q U L) (L - 14) =
      (Q U L 14 + carry (Q U L) (L - 15)) / 10 :=
    high_step (Q U L) L 14 hi14 hQ
  have hQcases := first_q_fourteen _ _ _ _ (hQ.2.2.1 14 hi14)
    (row_bit (Q U L) L hQ _ (Nat.sub_le L 14))
    (row_bit (Q U L) L hQ _ (Nat.sub_le L 15)) hQHigh hBstep hBcases
  have hUH : carry U (L - 14) = (U 14 + carry U (L - 15)) / 10 :=
    high_step U L 14 hi14 hU
  have hTH : carry (T U L) (L - 14) =
      (T U L 14 + carry (T U L) (L - 15)) / 10 :=
    high_step (T U L) L 14 hi14 hT
  have hRH : carry (R U L) (L - 14) =
      (R U L 14 + carry (R U L) (L - 15)) / 10 :=
    high_step (R U L) L 14 hi14 hR
  rw [hUHigh14] at hUH
  rw [hTHigh14] at hTH
  rw [hRHigh14] at hRH
  have hTe : T U L 14 = (U 14 + 1) % 10 +
      (U 14 + carry U (L - 15)) % 10 := by
    have h := ng_step U L 14 hi14 hU hcU
    rw [hULow14] at h
    exact h
  have hRe : R U L 14 = (T U L 14 + 1) % 10 +
      (T U L 14 + carry (T U L) (L - 15)) % 10 := by
    have h := ng_step (T U L) L 14 hi14 hT hcT
    rw [hTLow14] at h
    exact h
  have hQe : Q U L 14 = (R U L 14 + 1) % 10 +
      (R U L 14 + carry (R U L) (L - 15)) % 10 := by
    have h := ng_step (R U L) L 14 hi14 hR hcR
    rw [hRLow14] at h
    exact h
  exact raw_first_fourteen_scalar _ _ _ _ _ _ _ _
    (hU.2.2.1 14 hi14) (hT.2.2.1 14 hi14) (hR.2.2.1 14 hi14)
    (row_bit U L hU _ (Nat.sub_le L 15))
    (row_bit (T U L) L hT _ (Nat.sub_le L 15))
    (row_bit (R U L) L hR _ (Nat.sub_le L 15))
    hUH hTH hRH hTe hRe hQe hQcases

private theorem actual_raw_second_fourteen
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hU13 : U 13 = 18) (hT13 : T U L 13 = 17)
    (hR13 : R U L 13 = 15) (hQ13 : Q U L 13 = 11)
    (hUHigh14 : carry U (L - 14) = 1)
    (hTHigh14 : carry (T U L) (L - 14) = 1)
    (hRHigh14 : carry (R U L) (L - 14) = 1)
    (hBcases : FutureB U L 14 = 1 ∨ FutureB U L 14 = 4 ∨ FutureB U L 14 = 9) :
    RawSecondFourteen (U 14) (T U L 14) (R U L 14) (Q U L 14)
      (carry U (L - 15)) (carry (T U L) (L - 15))
      (carry (R U L) (L - 15)) (carry (Q U L) (L - 14)) := by
  have hi13 := indexL L 13 hL (by decide)
  have hi14 := indexL L 14 hL (by decide)
  have hULow14 : carry U 14 = 1 :=
    large_low_one U L 13 hU hi13 (by rw [hU13]; decide) (by rw [hU13]; decide)
  have hTLow14 : carry (T U L) 14 = 1 :=
    large_low_one (T U L) L 13 hT hi13 (by rw [hT13]; decide) (by rw [hT13]; decide)
  have hRLow14 : carry (R U L) 14 = 1 :=
    large_low_one (R U L) L 13 hR hi13 (by rw [hR13]; decide) (by rw [hR13]; decide)
  have hQLow14 : carry (Q U L) 14 = 1 := by
    rw [low_step (Q U L) 13, hQ13]
    have hb := row_bit (Q U L) L hQ 13 (Nat.le_of_lt hi13)
    omega
  have hBstep : FutureB U L 14 =
      (Q U L 14 + carry (Q U L) 14) % 10 +
      (Q U L 13 + carry (Q U L) (L - 14)) % 10 :=
    grow_step (Q U L) L 13 hi14 hQ hg
  rw [hQLow14, hQ13] at hBstep
  have hQHigh : carry (Q U L) (L - 14) =
      (Q U L 14 + carry (Q U L) (L - 15)) / 10 :=
    high_step (Q U L) L 14 hi14 hQ
  have hQcases := second_q_fourteen _ _ _ _ (hQ.2.2.1 14 hi14)
    (row_bit (Q U L) L hQ _ (Nat.sub_le L 14))
    (row_bit (Q U L) L hQ _ (Nat.sub_le L 15)) hQHigh hBstep hBcases
  have hUH : carry U (L - 14) = (U 14 + carry U (L - 15)) / 10 :=
    high_step U L 14 hi14 hU
  have hTH : carry (T U L) (L - 14) =
      (T U L 14 + carry (T U L) (L - 15)) / 10 :=
    high_step (T U L) L 14 hi14 hT
  have hRH : carry (R U L) (L - 14) =
      (R U L 14 + carry (R U L) (L - 15)) / 10 :=
    high_step (R U L) L 14 hi14 hR
  rw [hUHigh14] at hUH
  rw [hTHigh14] at hTH
  rw [hRHigh14] at hRH
  have hTe : T U L 14 = (U 14 + 1) % 10 +
      (U 14 + carry U (L - 15)) % 10 := by
    have h := ng_step U L 14 hi14 hU hcU
    rw [hULow14] at h
    exact h
  have hRe : R U L 14 = (T U L 14 + 1) % 10 +
      (T U L 14 + carry (T U L) (L - 15)) % 10 := by
    have h := ng_step (T U L) L 14 hi14 hT hcT
    rw [hTLow14] at h
    exact h
  have hQe : Q U L 14 = (R U L 14 + 1) % 10 +
      (R U L 14 + carry (R U L) (L - 15)) % 10 := by
    have h := ng_step (R U L) L 14 hi14 hR hcR
    rw [hRLow14] at h
    exact h
  exact raw_second_fourteen_scalar _ _ _ _ _ _ _ _
    (hU.2.2.1 14 hi14) (hT.2.2.1 14 hi14) (hR.2.2.1 14 hi14)
    (row_bit U L hU _ (Nat.sub_le L 15))
    (row_bit (T U L) L hT _ (Nat.sub_le L 15))
    (row_bit (R U L) L hR _ (Nat.sub_le L 15))
    hUH hTH hRH hTe hRe hQe hQcases

private theorem lower_fourteen_nine_scalar (u t a b : Nat)
    (hu : 14 ≤ u) (hu' : u ≤ 18) (ha : a ≤ 1)
    (he : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 0 = (t + b) / 10) : t = 9 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with ha0 | ha1 <;> subst a <;> omega

private theorem future_nine_zero (b c sb sc : Nat)
    (h : FutureFourteenCases b c sb sc) (hb : b = 9) : sb = 0 := by
  rcases h with h | h | h
  · omega
  · omega
  · exact h.2.2.1

private theorem qseven_future_fourteen_nine
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hQ : Admissible L (Q U L)) (hg : carry (Q U L) L = 1)
    (hQ13 : Q U L 13 = 2 ∨ Q U L 13 = 11)
    (hQ14 : Q U L 14 = 7) (hk14 : carry (Q U L) (L - 14) = 0) :
    FutureB U L 14 = 9 := by
  have hBit13 := row_bit (Q U L) L hQ 13
    (Nat.le_of_lt (indexL L 13 hL (by decide)))
  have hLow : carry (Q U L) 14 = (Q U L 13 + carry (Q U L) 13) / 10 :=
    low_step (Q U L) 13
  have h : FutureB U L 14 =
      (Q U L 14 + carry (Q U L) 14) % 10 +
      (Q U L 13 + carry (Q U L) (L - 14)) % 10 :=
    grow_step (Q U L) L 13 (indexL L 14 hL (by decide)) hQ hg
  rw [hQ14, hk14] at h
  rcases hQ13 with hQ13 | hQ13
  · rw [hQ13] at hLow h
    have hLow0 : carry (Q U L) 14 = 0 := by omega
    rw [hLow0] at h
    exact h
  · rw [hQ13] at hLow h
    have hLow1 : carry (Q U L) 14 = 1 := by omega
    rw [hLow1] at h
    exact h

private theorem qseven_zero_b_fifteen_impossible
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (FutureB U L))
    (hg : carry (Q U L) L = 1)
    (hQ14 : Q U L 14 = 7) (hQ15 : Q U L 15 = 9 ∨ Q U L 15 = 18)
    (hBHigh15 : carry (FutureB U L) (L + 1 - 15) = 0) : False := by
  have hQLow15 : carry (Q U L) 15 = 0 := by
    rw [low_step (Q U L) 14, hQ14]
    exact small_sum_div 7 _ (by decide)
      (row_bit (Q U L) L hQ 14 (Nat.le_of_lt (indexL L 14 hL (by decide))))
  have hBit15 := row_bit (Q U L) L hQ _ (Nat.sub_le L 15)
  have hBstep : FutureB U L 15 =
      (Q U L 15 + carry (Q U L) 15) % 10 +
      (Q U L 14 + carry (Q U L) (L - 15)) % 10 :=
    grow_step (Q U L) L 14 (indexL L 15 hL (by decide)) hQ hg
  rw [hQLow15, hQ14, Nat.add_zero] at hBstep
  have hBH : carry (FutureB U L) (L + 1 - 15) =
      (FutureB U L 15 + carry (FutureB U L) (L + 1 - 16)) / 10 :=
    high_step (FutureB U L) (L + 1) 15 (indexB L 15 hL (by decide)) hB
  rw [hBHigh15] at hBH
  rcases hQ15 with hQ15 | hQ15 <;> rw [hQ15] at hBstep <;> omega

private theorem zero_three_cuts_fifteen
    (U : Nat → Nat) (L ell : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU15 : U 15 = 9) (hULow15 : carry U 15 = 1)
    (hTLow15 : carry (T U L) 15 = 1) (hRLow15 : carry (R U L) 15 = ell)
    (hUHigh15 : carry U (L - 15) = 0)
    (hTHigh15 : carry (T U L) (L - 15) = 0)
    (hRHigh15 : carry (R U L) (L - 15) = 0) :
    Q U L 15 = (9 + ell) % 10 + 9 := by
  have hi15 := indexL L 15 hL (by decide)
  have hUH : carry U (L - 15) = (U 15 + carry U (L - 16)) / 10 :=
    high_step U L 15 hi15 hU
  rw [hUHigh15, hU15] at hUH
  have hUCut16 : carry U (L - 16) = 0 :=
    zero_nine_carry _ (row_bit U L hU _ (Nat.sub_le L 16)) hUH
  have hT15 : T U L 15 = 9 := by
    have h := ng_step U L 15 hi15 hU hcU
    rw [hU15, hULow15, hUCut16] at h
    exact h
  have hTH : carry (T U L) (L - 15) =
      (T U L 15 + carry (T U L) (L - 16)) / 10 :=
    high_step (T U L) L 15 hi15 hT
  rw [hTHigh15, hT15] at hTH
  have hTCut16 : carry (T U L) (L - 16) = 0 :=
    zero_nine_carry _ (row_bit (T U L) L hT _ (Nat.sub_le L 16)) hTH
  have hR15 : R U L 15 = 9 := by
    have h := ng_step (T U L) L 15 hi15 hT hcT
    rw [hT15, hTLow15, hTCut16] at h
    exact h
  have hRH : carry (R U L) (L - 15) =
      (R U L 15 + carry (R U L) (L - 16)) / 10 :=
    high_step (R U L) L 15 hi15 hR
  rw [hRHigh15, hR15] at hRH
  have hRCut16 : carry (R U L) (L - 16) = 0 :=
    zero_nine_carry _ (row_bit (R U L) L hR _ (Nat.sub_le L 16)) hRH
  have h := ng_step (R U L) L 15 hi15 hR hcR
  rw [hR15, hRLow15, hRCut16] at h
  exact h

private theorem second_seven_fifteen_nine
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU14 : U 14 = 17) (hT14 : T U L 14 = 16) (hR14 : R U L 14 = 13)
    (hU15 : 14 ≤ U 15)
    (hTHigh15 : carry (T U L) (L - 15) = 0)
    (hRHigh15 : carry (R U L) (L - 15) = 0) : Q U L 15 = 9 := by
  have hi14 := indexL L 14 hL (by decide)
  have hi15 := indexL L 15 hL (by decide)
  have hULow15 : carry U 15 = 1 :=
    large_low_one U L 14 hU hi14 (by rw [hU14]; decide) (by rw [hU14]; decide)
  have hTLow15 : carry (T U L) 15 = 1 :=
    large_low_one (T U L) L 14 hT hi14 (by rw [hT14]; decide) (by rw [hT14]; decide)
  have hRLow15 : carry (R U L) 15 = 1 :=
    large_low_one (R U L) L 14 hR hi14 (by rw [hR14]; decide) (by rw [hR14]; decide)
  have hTe : T U L 15 = (U 15 + 1) % 10 + (U 15 + carry U (L - 16)) % 10 := by
    have h := ng_step U L 15 hi15 hU hcU
    rw [hULow15] at h
    exact h
  have hTH : carry (T U L) (L - 15) =
      (T U L 15 + carry (T U L) (L - 16)) / 10 :=
    high_step (T U L) L 15 hi15 hT
  rw [hTHigh15] at hTH
  have hT15 : T U L 15 = 9 := lower_fourteen_nine_scalar _ _ _ _
    hU15 (hU.2.2.1 15 hi15) (row_bit U L hU _ (Nat.sub_le L 16)) hTe hTH
  rw [hT15] at hTH
  have hTCut16 : carry (T U L) (L - 16) = 0 :=
    zero_nine_carry _ (row_bit (T U L) L hT _ (Nat.sub_le L 16)) hTH
  have hR15 : R U L 15 = 9 := by
    have h := ng_step (T U L) L 15 hi15 hT hcT
    rw [hT15, hTLow15, hTCut16] at h
    exact h
  have hRH : carry (R U L) (L - 15) =
      (R U L 15 + carry (R U L) (L - 16)) / 10 :=
    high_step (R U L) L 15 hi15 hR
  rw [hRHigh15, hR15] at hRH
  have hRCut16 : carry (R U L) (L - 16) = 0 :=
    zero_nine_carry _ (row_bit (R U L) L hR _ (Nat.sub_le L 16)) hRH
  have h := ng_step (R U L) L 15 hi15 hR hcR
  rw [hR15, hRLow15, hRCut16] at h
  exact h

private theorem third_fifteen_nine_impossible
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hU14 : U 14 = 18) (hT14 : T U L 14 = 18)
    (hU15 : U 15 = 9)
    (hUHigh15 : carry U (L - 15) = 1)
    (hRHigh15 : carry (R U L) (L - 15) = 1) : False := by
  have hi14 := indexL L 14 hL (by decide)
  have hi15 := indexL L 15 hL (by decide)
  have hULow15 : carry U 15 = 1 :=
    large_low_one U L 14 hU hi14 (by rw [hU14]; decide) (by rw [hU14]; decide)
  have hTLow15 : carry (T U L) 15 = 1 :=
    large_low_one (T U L) L 14 hT hi14 (by rw [hT14]; decide) (by rw [hT14]; decide)
  have hUH : carry U (L - 15) = (U 15 + carry U (L - 16)) / 10 :=
    high_step U L 15 hi15 hU
  rw [hUHigh15, hU15] at hUH
  have hUCut16 : carry U (L - 16) = 1 :=
    one_nine_carry _ (row_bit U L hU _ (Nat.sub_le L 16)) hUH
  have hT15 : T U L 15 = 0 := by
    have h := ng_step U L 15 hi15 hU hcU
    rw [hU15, hULow15, hUCut16] at h
    exact h
  have hRe : R U L 15 = (T U L 15 + carry (T U L) 15) % 10 +
      (T U L 15 + carry (T U L) (L - 16)) % 10 :=
    ng_step (T U L) L 15 hi15 hT hcT
  rw [hT15, hTLow15] at hRe
  have hBit := row_bit (T U L) L hT _ (Nat.sub_le L 16)
  have hR15 : R U L 15 ≤ 2 := by omega
  have hRH : carry (R U L) (L - 15) =
      (R U L 15 + carry (R U L) (L - 16)) / 10 :=
    high_step (R U L) L 15 hi15 hR
  rw [hRHigh15] at hRH
  have hBitR := row_bit (R U L) L hR _ (Nat.sub_le L 16)
  omega

def FourteenthJointSupport (x u t r q a b c k : Nat) : Prop :=
  (x = 17 ∧ u = 14 ∧ t = 9 ∧ r = 0 ∧ q = 2 ∧ a = 0 ∧ b = 1 ∧ c = 1 ∧ k = 0) ∨
  (x = 17 ∧ u = 15 ∧ t = 12 ∧ r = 5 ∧ q = 11 ∧ a = 1 ∧ b = 0 ∧ c = 0 ∧ k = 1) ∨
  (x = 18 ∧ u = 16 ∧ t = 14 ∧ r = 10 ∧ q = 2 ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ k = 0) ∨
  (x = 18 ∧ u = 17 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0 ∧ k = 0) ∨
  (x = 18 ∧ u = 18 ∧ t = 17 ∧ r = 15 ∧ q = 11 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ k = 1)

private theorem joint_future_details
    (x u t r q a b c k prev low bf cf sb sc : Nat)
    (hrow : FourteenthJointSupport x u t r q a b c k)
    (hstate : (x = 17 ∧ prev = 2 ∧ low = 0) ∨ (x = 18 ∧ prev = 11 ∧ low = 1))
    (he : bf = (q + low) % 10 + (prev + k) % 10)
    (hfuture : FutureFourteenCases bf cf sb sc) :
    (q ≠ 9 → bf = 4 ∧ cf = 9 ∧ sb = 0 ∧ sc = 0) ∧
    (q = 9 → bf = 1 ∧ (cf = 3 ∨ cf = 4)) := by
  have hBchoice : (q ≠ 9 → bf = 4) ∧ (q = 9 → bf = 1) := by
    rcases hrow with
      ⟨hx, hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hx, hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hx, hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hx, hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hx, hu, ht, hr, hq, ha, hb, hc, hk⟩
    all_goals rcases hstate with ⟨hx', hp, hl⟩ | ⟨hx', hp, hl⟩
    all_goals rw [hq, hk, hp, hl] at he
    all_goals constructor <;> intro h <;> omega
  constructor
  · intro hq
    have hb4 := hBchoice.1 hq
    rcases hfuture with ⟨hb1, hc34⟩ | ⟨hb4', hc9, hs, ht⟩ | ⟨hb9, hc9, hs, ht⟩
    · omega
    · exact ⟨hb4, hc9, hs, ht⟩
    · omega
  · intro hq
    have hb1 := hBchoice.2 hq
    rcases hfuture with ⟨hb1', hc34⟩ | ⟨hb4, hc9, hs, ht⟩ | ⟨hb9, hc9, hs, ht⟩
    · exact ⟨hb1, hc34⟩
    · omega
    · omega

private theorem actual_fourteenth_joint
    (A P U : Nat → Nat) (V W L : Nat)
    (hV : 16 ≤ V) (hW : 16 ≤ W) (hL : 17 ≤ L) (hLW : L = W + 1)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQad : Admissible L (Q U L)) (hB : Admissible (L + 1) (FutureB U L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA9 : A 9 = 3 ∨ A 9 = 12) (hP8 : P 8 = 8) (hP9 : P 9 = 9)
    (hP10lo : 9 ≤ P 10) (hP10hi : P 10 ≤ 13)
    (hU10eq : U 10 = P 10 % 10) (hPCut10 : carry P (W - 10) = 1)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hU10 : U 10 = 9) (hU11 : U 11 = 0) (hU12 : U 12 = 0)
    (hCases :
      (U 13 = 17 ∧ T U L 13 = 15 ∧ R U L 13 = 11 ∧ Q U L 13 = 2 ∧
        carry U (L - 14) = 1 ∧ carry (T U L) (L - 14) = 1 ∧
        carry (R U L) (L - 14) = 0) ∨
      (U 13 = 18 ∧ T U L 13 = 17 ∧ R U L 13 = 15 ∧ Q U L 13 = 11 ∧
        carry U (L - 14) = 1 ∧ carry (T U L) (L - 14) = 1 ∧
        carry (R U L) (L - 14) = 1))
    (hExcluded : U 13 = 17 → U 14 ≠ 16)
    (hFuture : FutureFourteenCases (FutureB U L 14) (T (FutureB U L) (L + 1) 14)
      (carry (FutureB U L) (L + 1 - 15))
      (carry (T (FutureB U L) (L + 1)) (L + 1 - 15))) :
    FourteenthJointSupport (U 13) (U 14) (T U L 14) (R U L 14) (Q U L 14)
      (carry U (L - 15)) (carry (T U L) (L - 15))
      (carry (R U L) (L - 15)) (carry (Q U L) (L - 14)) := by
  obtain ⟨hP12, hPLow13, hPCut13, hA12⟩ :=
    incoming_thirteen_prefix A P U V W L hV hW hLW hA hP hU
      hGrowA hGrowP hAP hPU hA9 hP8 hP9 hP10lo hP10hi
      hU10eq hPCut10 hU10 hU11 hU12
  have hBcases : FutureB U L 14 = 1 ∨ FutureB U L 14 = 4 ∨ FutureB U L 14 = 9 := by
    rcases hFuture with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have hQ13cases : Q U L 13 = 2 ∨ Q U L 13 = 11 := by
    rcases hCases with h | h
    · exact Or.inl h.2.2.2.1
    · exact Or.inr h.2.2.2.1
  have hSevenCut : Q U L 14 = 7 → carry (Q U L) (L - 14) = 0 →
      carry (FutureB U L) (L + 1 - 15) = 0 := by
    intro hQ14 hk14
    have hB14 := qseven_future_fourteen_nine U L hL hQad hg hQ13cases hQ14 hk14
    exact future_nine_zero _ _ _ _ hFuture hB14
  rcases hCases with hFirst | hSecond
  · obtain ⟨hU13, hT13, hR13, hQ13, hUHigh14, hTHigh14, hRHigh14⟩ := hFirst
    have hRaw := actual_raw_first_fourteen U L hL hU hT hR hQad hcU hcT hcR hg
      hU13 hT13 hR13 hQ13 hUHigh14 hTHigh14 hRHigh14 hBcases
    rcases hRaw with
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩
    · exact Or.inl ⟨hU13, hu, ht, hr, hq, ha, hb, hc, hk⟩
    · have hU15 : U 15 = 9 :=
        incoming_first_fifteen_nine A P U V W L hV hW hL hA hP hU
          hGrowA hGrowP hAP hPU hP12 hPLow13 hPCut13 hA12 hU13 hu ha
      have hi14 := indexL L 14 hL (by decide)
      have hULow15 : carry U 15 = 1 :=
        large_low_one U L 14 hU hi14 (by rw [hu]; decide) (by rw [hu]; decide)
      have hTLow15 : carry (T U L) 15 = 1 :=
        large_low_one (T U L) L 14 hT hi14 (by rw [ht]; decide) (by rw [ht]; decide)
      have hRLow15 : carry (R U L) 15 = 0 := by
        rw [low_step (R U L) 14, hr]
        exact small_sum_div 3 _ (by decide)
          (row_bit (R U L) L hR 14 (Nat.le_of_lt hi14))
      have hQ15 : Q U L 15 = 18 :=
        zero_three_cuts_fifteen U L 0 hL hU hT hR hcU hcT hcR
          hU15 hULow15 hTLow15 hRLow15 ha hb hc
      exact False.elim (qseven_zero_b_fifteen_impossible U L hL hQad hB hg
        hq (Or.inr hQ15) (hSevenCut hq hk))
    · exact Or.inr (Or.inl ⟨hU13, hu, ht, hr, hq, ha, hb, hc, hk⟩)
    · exact False.elim (hExcluded hU13 hu)
  · obtain ⟨hU13, hT13, hR13, hQ13, hUHigh14, hTHigh14, hRHigh14⟩ := hSecond
    have hRaw := actual_raw_second_fourteen U L hL hU hT hR hQad hcU hcT hcR hg
      hU13 hT13 hR13 hQ13 hUHigh14 hTHigh14 hRHigh14 hBcases
    rcases hRaw with
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩ |
      ⟨hu, ht, hr, hq, ha, hb, hc, hk⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hU13, hu, ht, hr, hq, ha, hb, hc, hk⟩))
    · obtain ⟨hP15lo, _hP15hi, hU14eq, he15⟩ :=
        incoming_second_fourteenth_data A P U V W hV hW hA hP hGrowA hGrowP
          hAP hPU hP12 hPLow13 hPCut13 hA12 hU13 (Or.inl hu)
      have hPCut15 : carry P (W - 15) = 0 := successor_cut_zero _ _ hu hU14eq
      have hPH : carry P (W - 15) = (P 15 + carry P (W - 16)) / 10 :=
        high_step P W 15 (Nat.lt_of_lt_of_le (by decide : 15 < 16) hW) hP
      rw [hPCut15] at hPH he15
      have hU15lo : 14 ≤ U 15 := second_u15_lower_scalar _ _ _ hP15lo hPH he15
      have hQ15 : Q U L 15 = 9 := second_seven_fifteen_nine U L hL hU hT hR
        hcU hcT hcR hu ht hr hU15lo hb hc
      exact False.elim (qseven_zero_b_fifteen_impossible U L hL hQad hB hg
        hq (Or.inl hQ15) (hSevenCut hq hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hU13, hu, ht, hr, hq, ha, hb, hc, hk⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hU13, hu, ht, hr, hq, ha, hb, hc, hk⟩)))
    · obtain ⟨_hP15lo, hP15hi, hU14eq, he15⟩ :=
        incoming_second_fourteenth_data A P U V W hV hW hA hP hGrowA hGrowP
          hAP hPU hP12 hPLow13 hPCut13 hA12 hU13 (Or.inr hu)
      have hPCut15 : carry P (W - 15) = 1 := successor_cut_one _ _ hu hU14eq
      have hPH : carry P (W - 15) = (P 15 + carry P (W - 16)) / 10 :=
        high_step P W 15 (Nat.lt_of_lt_of_le (by decide : 15 < 16) hW) hP
      rw [hPCut15] at hPH he15
      have hUH : carry U (L - 15) = (U 15 + carry U (L - 16)) / 10 :=
        high_step U L 15 (indexL L 15 hL (by decide)) hU
      rw [ha] at hUH
      have he15' : U 15 = P 15 % 10 := he15
      have hU15 : U 15 = 9 := third_u15_nine_scalar _ _ _ _ hP15hi hPH hUH
        (row_bit U L hU _ (Nat.sub_le L 16)) he15'
      exact False.elim (third_fifteen_nine_impossible U L hL hU hT hR
        hcU hcT hu ht hU15 ha hc)

theorem actual196_0001000_ten_eight_eighteen_fourteenth_support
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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →
    (
    (
    (
    (
    (
    (
    OuterElevenTenEightEighteenTenthSupport.EighteenTenthSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 = 9 → columnSum d L 11 ≤ 9) ∧
    Q (columnSum d L) L 9 ≠ 9 ∧
    (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6) ∧
    ThirtyOneSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10))
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 11 = 0 ∧ Q (columnSum d L) L 11 = 7 ∧
      carry (columnSum d L) (L - 12) = 0 ∧
      carry (T (columnSum d L) L) (L - 12) = 0 ∧
      carry (R (columnSum d L) L) (L - 12) = 0 ∧
      columnSum d L 12 ≤ 2)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 12 = 0 →
      Q (columnSum d L) L 12 = 7 ∧
      carry (columnSum d L) (L - 13) = 1 ∧
      carry (T (columnSum d L) L) (L - 13) = 1 ∧
      carry (R (columnSum d L) L) (L - 13) = 1)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 12 = 0 ∧ Q (columnSum d L) L 12 = 7 ∧
      carry (columnSum d L) (L - 13) = 1 ∧
      carry (T (columnSum d L) L) (L - 13) = 1 ∧
      carry (R (columnSum d L) L) (L - 13) = 1)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      ((columnSum d L 13 = 17 ∧ T (columnSum d L) L 13 = 15 ∧
        R (columnSum d L) L 13 = 11 ∧ Q (columnSum d L) L 13 = 2 ∧
        carry (columnSum d L) (L - 14) = 1 ∧
        carry (T (columnSum d L) L) (L - 14) = 1 ∧
        carry (R (columnSum d L) L) (L - 14) = 0) ∨
       (columnSum d L 13 = 18 ∧ T (columnSum d L) L 13 = 17 ∧
        R (columnSum d L) L 13 = 15 ∧ Q (columnSum d L) L 13 = 11 ∧
        carry (columnSum d L) (L - 14) = 1 ∧
        carry (T (columnSum d L) L) (L - 14) = 1 ∧
        carry (R (columnSum d L) L) (L - 14) = 1)) ∧
      nextColumns (Q (columnSum d L) L) L 13 = 9 ∧
      T (nextColumns (Q (columnSum d L) L) L) (L + 1) 13 = 9 ∧
      carry (nextColumns (Q (columnSum d L) L) L) (L + 1 - 14) = 0 ∧
      carry (T (nextColumns (Q (columnSum d L) L) L) (L + 1))
        (L + 1 - 14) = 0)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 13 = 17 → columnSum d L 14 ≠ 16)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      FourteenthJointSupport (columnSum d L 13) (columnSum d L 14)
        (T (columnSum d L) L 14) (R (columnSum d L) L 14) (Q (columnSum d L) L 14)
        (carry (columnSum d L) (L - 15)) (carry (T (columnSum d L) L) (L - 15))
        (carry (R (columnSum d L) L) (L - 15)) (carry (Q (columnSum d L) L) (L - 14)) ∧
      (Q (columnSum d L) L 14 ≠ 9 →
        nextColumns (Q (columnSum d L) L) L 14 = 4 ∧
        T (nextColumns (Q (columnSum d L) L) L) (L + 1) 14 = 9 ∧
        carry (nextColumns (Q (columnSum d L) L) L) (L + 1 - 15) = 0 ∧
        carry (T (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1 - 15) = 0) ∧
      (Q (columnSum d L) L 14 = 9 →
        nextColumns (Q (columnSum d L) L) L 14 = 1 ∧
        (T (nextColumns (Q (columnSum d L) L) L) (L + 1) 14 = 3 ∨
          T (nextColumns (Q (columnSum d L) L) L) (L + 1) 14 = 4))) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightEighteenFourteenExclusion.actual196_0001000_ten_eight_eighteen_fourteen_exclusion
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrior, ?_⟩
  intro hUten hQnine hQten hk
  obtain ⟨hU11, hQ11, _hUHigh12, _hTHigh12, _hRHigh12, _hU12Bound⟩ :=
    hPrior.1.1.1.1.2 hUten hQnine hQten hk
  obtain ⟨hU12, hQ12, _hUHigh13, _hTHigh13, _hRHigh13⟩ :=
    hPrior.1.1.2 hUten hQnine hQten hk
  obtain ⟨hCases, hB13, _hC13, hBHigh14, hCHigh14⟩ :=
    hPrior.1.2 hUten hQnine hQten hk
  have hExcluded := hPrior.2 hUten hQnine hQten hk
  have hEarlier :=
    OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hLseventeen, _hQsix, _hQseven, _hQeight, _hPaired,
    a, p, V, W, ha, hp, _hVold, hWV, hLW, hGrowA, hGrowP, hAP, hPU,
    _hA8, hA9, hP8, hP9, hP10lo, hP10hi, hU10eq, hPCut10⟩ := hEarlier
  obtain ⟨hV, hW⟩ := ancestor_width_room V W L (actual_width_room t d L hcan hpal) hWV hLW
  have hA : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have hP : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  have hQad : Admissible L (Q (columnSum d L) L) := by
    simpa only [nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hR
  have hB : Admissible (L + 1) (FutureB (columnSum d L) L) := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next (Q (columnSum d L) L) L hQad
  have hC : Admissible (L + 1) (T (FutureB (columnSum d L) L) (L + 1)) := by
    simpa only [nextWidth, h0, if_true] using
      NormalizationBridge.admissible_next (FutureB (columnSum d L) L) (L + 1) hB
  have hQ13cases : Q (columnSum d L) L 13 = 2 ∨ Q (columnSum d L) L 13 = 11 := by
    rcases hCases with h | h
    · exact Or.inl h.2.2.2.1
    · exact Or.inr h.2.2.2.1
  have hActualFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hFuture := actual_future_fourteen (columnSum d L) L hLseventeen hQad hB hC
    hg h0 h1 hQ11 hQ12 hQ13cases hB13 hBHigh14 hCHigh14
    (hActualFuture.2 14 (indexB L 14 hLseventeen (by decide)))
  have hRows := actual_fourteenth_joint
    (columnSum a V) (columnSum p W) (columnSum d L) V W L
    hV hW hLseventeen hLW hA hP hU hT hR hQad hB
    hGrowA hGrowP hAP hPU hA9 hP8 hP9 hP10lo hP10hi hU10eq hPCut10
    hcU hcT hcR hg hUten hU11 hU12 hCases hExcluded hFuture
  have hState :
      (columnSum d L 13 = 17 ∧ Q (columnSum d L) L 13 = 2 ∧
        carry (Q (columnSum d L) L) 14 = 0) ∨
      (columnSum d L 13 = 18 ∧ Q (columnSum d L) L 13 = 11 ∧
        carry (Q (columnSum d L) L) 14 = 1) := by
    rcases hCases with h | h
    · have hQ13 : Q (columnSum d L) L 13 = 2 := h.2.2.2.1
      have hLow : carry (Q (columnSum d L) L) 14 = 0 := by
        rw [low_step (Q (columnSum d L) L) 13, hQ13]
        exact small_sum_div 2 _ (by decide) (row_bit (Q (columnSum d L) L) L hQad 13
          (Nat.le_of_lt (indexL L 13 hLseventeen (by decide))))
      exact Or.inl ⟨h.1, hQ13, hLow⟩
    · have hQ13 : Q (columnSum d L) L 13 = 11 := h.2.2.2.1
      have hLow : carry (Q (columnSum d L) L) 14 = 1 :=
        large_low_one (Q (columnSum d L) L) L 13 hQad
          (indexL L 13 hLseventeen (by decide))
          (by rw [hQ13]; decide) (by rw [hQ13]; decide)
      exact Or.inr ⟨h.1, hQ13, hLow⟩
  have hBstep : FutureB (columnSum d L) L 14 =
      (Q (columnSum d L) L 14 + carry (Q (columnSum d L) L) 14) % 10 +
      (Q (columnSum d L) L 13 + carry (Q (columnSum d L) L) (L - 14)) % 10 :=
    grow_step (Q (columnSum d L) L) L 13 (indexL L 14 hLseventeen (by decide)) hQad hg
  have hDetails := joint_future_details _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hRows hState hBstep hFuture
  exact ⟨hRows, hDetails⟩

#print axioms actual196_0001000_ten_eight_eighteen_fourteenth_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport
