import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME accepted A -> P -> U history forces U11 <= 9 whenever U10 = 9.
On Q9 = 9 the actual reflected U/T carries then force Q10 <= 4.
The accepted Tenth theorem requires Q10 = 5 or Q10 = 6 on that branch.
Both original Q9 = 9 tuples are therefore excluded symbolically.

The original seventeen binders, fourteen premises, and five conclusion
implications are retained. The full accepted33 conclusion is retained,
together with the literal31 subset and the actual incoming bound.
No finite model, old proof stage, provider, or native computation is rerun.
Only the already accepted Tenth module is imported.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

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

private theorem width_sixteen (V W : Nat) (hV : 15 ≤ V) (hW : W = V + 1) :
    16 ≤ W := by
  omega

private theorem nine_predecessor (p : Nat) (hp : 9 ≤ p) (hp' : p ≤ 13)
    (h : 9 = p % 10) : p = 9 := by
  omega

private theorem nine_carry_one (b : Nat) (hb : b ≤ 1)
    (h : 1 = (9 + b) / 10) : b = 1 := by
  omega

private theorem incoming_nine_saturated (x b : Nat) (hx : x ≤ 9) (hb : b ≤ 1)
    (h : 1 = (x + b) / 10) : x = 9 ∧ b = 1 := by
  omega

private theorem seventeen_div (b : Nat) (hb : b ≤ 1) :
    (17 + b) / 10 = 1 := by
  omega

private theorem one_emission_bound (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (1 + a) % 10 + (1 + b) % 10 ≤ 4 := by
  omega

private def PriorTail (w a q9 : Nat) : Prop :=
  (w = 0 ∧ a = 0 ∧ q9 = 5) ∨
  (w = 1 ∧ a = 0 ∧ (q9 = 5 ∨ q9 = 6)) ∨
  ((w = 2 ∨ w = 3) ∧ a = 0 ∧ q9 = 6) ∨
  (w = 9 ∧ ((a = 0 ∧ (q9 = 5 ∨ q9 = 6)) ∨ (a = 1 ∧ q9 = 9)))

private theorem paired_nine (w a q9 : Nat) (h : PriorTail w a q9) (hq : q9 = 9) :
    w = 9 ∧ a = 1 := by
  unfold PriorTail at h
  rcases h with h | h | h | h
  · omega
  · rcases h.2.2 with h5 | h6 <;> omega
  · omega
  · rcases h with ⟨hw, hlow | hhigh⟩
    · rcases hlow.2 with h5 | h6 <;> omega
    · exact ⟨hw, hhigh.1⟩

private theorem paired_five_six (w a q9 : Nat)
    (h : PriorTail w a q9) (hnot : q9 ≠ 9) : q9 = 5 ∨ q9 = 6 := by
  unfold PriorTail at h
  rcases h with h | h | h | h
  · exact Or.inl h.2.2
  · exact h.2.2
  · exact Or.inr h.2.2
  · rcases h.2 with hlow | hhigh
    · exact hlow.2
    · exact False.elim (hnot hhigh.2)

/-- This P is the single predecessor supplied by the accepted actual-history theorem. -/
private theorem incoming_eleven_at_most_nine
    (P U : Nat → Nat) (W : Nat) (hW : 16 ≤ W)
    (hP : Admissible W P) (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP8 : P 8 = 8) (hP9 : P 9 = 9)
    (hP10lo : 9 ≤ P 10) (hP10hi : P 10 ≤ 13)
    (hU10 : U 10 = P 10 % 10)
    (hPcut10 : carry P (W - 10) = 1) (hNine : U 10 = 9) :
    U 11 ≤ 9 := by
  have hi8 : 8 < W := Nat.lt_of_lt_of_le (by decide : 8 < 16) hW
  have hi10 : 10 < W := Nat.lt_of_lt_of_le (by decide : 10 < 16) hW
  have hi11 : 11 < W := Nat.lt_of_lt_of_le (by decide : 11 < 16) hW
  have hP10 : P 10 = 9 :=
    nine_predecessor (P 10) hP10lo hP10hi (hNine.symm.trans hU10)
  have hLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8]
    exact small_sum_div 8 (carry P 8) (by decide)
      (row_bit P W hP 8 (Nat.le_of_lt hi8))
  have hLow10 : carry P 10 = 0 := by
    rw [low_step P 9, hP9, hLow9]
  have hLow11 : carry P 11 = 0 := by
    rw [low_step P 10, hP10, hLow10]
  have hHigh10 : carry P (W - 10) =
      (P 10 + carry P (W - 11)) / 10 :=
    high_step P W 10 hi10 hP
  rw [hPcut10, hP10] at hHigh10
  have hHigh11 : carry P (W - 11) = 1 :=
    nine_carry_one (carry P (W - 11))
      (row_bit P W hP (W - 11) (Nat.sub_le W 11)) hHigh10
  have hEmit : nextColumns P W 11 =
      (P 11 + carry P 11) % 10 +
      (P 10 + carry P (W - 11)) % 10 :=
    grow_step P W 10 hi11 hP hGrowP
  rw [hPU 11 (Nat.lt_trans hi11 (Nat.lt_succ_self W)),
    hLow11, hP10, hHigh11] at hEmit
  have hU11 : U 11 = P 11 % 10 := hEmit
  rw [hU11]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))


/-- Every reflected bit here is a carry of the SAME U, T, or R row. -/
private theorem nine_q_tenth_at_most_four
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU7 : U 7 = 4) (hU8 : U 8 = 9) (hU9 : U 9 = 18)
    (hU10 : U 10 = 9) (hU11 : U 11 ≤ 9)
    (hUcut10 : carry U (L - 10) = 1) :
    Q U L 10 ≤ 4 := by
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 17) hL
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 17) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 17) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 17) hL
  have hLow8 : carry U 8 = 0 := by
    change (U 7 + carry U 7) / 10 = 0
    rw [hU7]
    exact small_sum_div 4 (carry U 7) (by decide)
      (row_bit U L hU 7 (Nat.le_of_lt hi7))
  have hLow9 : carry U 9 = 0 := by
    rw [low_step U 8, hU8, hLow8]
  have hLow10 : carry U 10 = 1 := by
    rw [low_step U 9, hU9, hLow9]
  have hLow11 : carry U 11 = 1 := by
    rw [low_step U 10, hU10, hLow10]
  have hHigh10 : carry U (L - 10) =
      (U 10 + carry U (L - 11)) / 10 :=
    high_step U L 10 hi10 hU
  rw [hUcut10, hU10] at hHigh10
  have hHigh11 : carry U (L - 11) = 1 :=
    nine_carry_one (carry U (L - 11))
      (row_bit U L hU (L - 11) (Nat.sub_le L 11)) hHigh10
  have hUHigh11 : carry U (L - 11) =
      (U 11 + carry U (L - 12)) / 10 :=
    high_step U L 11 hi11 hU
  rw [hHigh11] at hUHigh11
  obtain ⟨hEleven, hHigh12⟩ :=
    incoming_nine_saturated (U 11) (carry U (L - 12))
      hU11 (row_bit U L hU (L - 12) (Nat.sub_le L 12)) hUHigh11
  have hT11 : T U L 11 = 0 := by
    have h : T U L 11 = (U 11 + carry U 11) % 10 +
        (U 11 + carry U (L - 12)) % 10 :=
      ng_step U L 11 hi11 hU hcU
    rw [hEleven, hLow11, hHigh12] at h
    exact h
  have hTHigh11 : carry (T U L) (L - 11) = 0 := by
    have h : carry (T U L) (L - 11) =
        (T U L 11 + carry (T U L) (L - 12)) / 10 :=
      high_step (T U L) L 11 hi11 hT
    rw [hT11] at h
    exact h.trans (small_sum_div 0 (carry (T U L) (L - 12)) (by decide)
      (row_bit (T U L) L hT (L - 12) (Nat.sub_le L 12)))
  have hT9 : T U L 9 = 17 := by
    have h : T U L 9 = (U 9 + carry U 9) % 10 +
        (U 9 + carry U (L - 10)) % 10 :=
      ng_step U L 9 hi9 hU hcU
    rw [hU9, hLow9, hUcut10] at h
    exact h
  have hTLow10 : carry (T U L) 10 = 1 := by
    rw [low_step (T U L) 9, hT9]
    exact seventeen_div (carry (T U L) 9)
      (row_bit (T U L) L hT 9 (Nat.le_of_lt hi9))
  have hT10 : T U L 10 = 0 := by
    have h : T U L 10 = (U 10 + carry U 10) % 10 +
        (U 10 + carry U (L - 11)) % 10 :=
      ng_step U L 10 hi10 hU hcU
    rw [hU10, hLow10, hHigh11] at h
    exact h
  have hR10 : R U L 10 = 1 := by
    have h : R U L 10 = (T U L 10 + carry (T U L) 10) % 10 +
        (T U L 10 + carry (T U L) (L - 11)) % 10 :=
      ng_step (T U L) L 10 hi10 hT hcT
    rw [hT10, hTLow10, hTHigh11] at h
    exact h
  have hQ10 : Q U L 10 =
      (R U L 10 + carry (R U L) 10) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10 :=
    ng_step (R U L) L 10 hi10 hR hcR
  rw [hR10] at hQ10
  rw [hQ10]
  exact one_emission_bound (carry (R U L) 10) (carry (R U L) (L - 11))
    (row_bit (R U L) L hR 10 (Nat.le_of_lt hi10))
    (row_bit (R U L) L hR (L - 11) (Nat.sub_le L 11))

/-- Exact accepted33 list with only the two Q9=9 rows removed. -/
def thirtyOneRows : List (Nat × Nat × Nat × Nat) :=
  [
    (0, 5, 7, 0),
    (0, 5, 9, 0),
    (0, 5, 9, 1),
    (0, 5, 10, 1),
    (0, 5, 11, 1),
    (0, 5, 13, 1),
    (0, 5, 14, 1),
    (1, 5, 9, 0),
    (1, 5, 9, 1),
    (1, 5, 15, 1),
    (1, 5, 16, 1),
    (1, 5, 18, 1),
    (1, 6, 0, 0),
    (1, 6, 1, 0),
    (2, 6, 3, 0),
    (2, 6, 4, 0),
    (2, 6, 5, 0),
    (2, 6, 6, 0),
    (2, 6, 8, 0),
    (2, 6, 9, 0),
    (2, 6, 9, 1),
    (2, 6, 10, 1),
    (3, 6, 12, 1),
    (3, 6, 13, 1),
    (3, 6, 14, 1),
    (3, 6, 15, 1),
    (3, 6, 17, 1),
    (3, 6, 18, 1),
    (9, 5, 9, 0),
    (9, 5, 9, 1),
    (9, 6, 0, 0)
  ]

def ThirtyOneSupport (w q9 q10 k : Nat) : Prop :=
  (w, q9, q10, k) ∈ thirtyOneRows

private theorem remove_qnine_nine (w q9 q10 k : Nat)
    (h : OuterElevenTenEightEighteenTenthSupport.EighteenTenthSupport w q9 q10 k)
    (hnot : q9 ≠ 9) : ThirtyOneSupport w q9 q10 k := by
  have hm := h.1
  change (w, q9, q10, k) ∈
    thirtyOneRows ++ [(9, 9, 5, 0), (9, 9, 6, 0)] at hm
  rcases List.mem_append.mp hm with hkeep | hbad
  · exact hkeep
  · rcases List.mem_cons.mp hbad with heq | hlast
    · have hq9 : q9 = 9 :=
        congrArg (fun x : Nat × Nat × Nat × Nat => x.2.1) heq
      exact False.elim (hnot hq9)
    · have heq := List.mem_singleton.mp hlast
      have hq9 : q9 = 9 :=
        congrArg (fun x : Nat × Nat × Nat × Nat => x.2.1) heq
      exact False.elim (hnot hq9)

theorem actual196_0001000_ten_eight_eighteen_qfive_six_support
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
    OuterElevenTenEightEighteenTenthSupport.EighteenTenthSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 = 9 → columnSum d L 11 ≤ 9) ∧
    Q (columnSum d L) L 9 ≠ 9 ∧
    (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6) ∧
    ThirtyOneSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightEighteenTenthSupport.actual196_0001000_ten_eight_eighteen_tenth_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  have hEarlier :=
    OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hLseventeen, _hQsix, _hQseven, _hQeight, hPaired,
      _a, p, V, W, _ha, hp, hV, hWV, _hLW, _hGrowA, hGrowP, _hAP, hPU,
      _hA8, _hA9, hP8, hP9, hP10lo, hP10hi, hU10eq, hPcut10⟩ := hEarlier
  have hP : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hW : 16 ≤ W := width_sixteen V W hV hWV
  have hIncoming : columnSum d L 10 = 9 → columnSum d L 11 ≤ 9 := by
    intro hNine
    exact incoming_eleven_at_most_nine (columnSum p W) (columnSum d L) W
      hW hP hGrowP hPU hP8 hP9 hP10lo hP10hi hU10eq hPcut10 hNine
  have hTail : PriorTail (columnSum d L 10)
      (carry (columnSum d L) (L - 10)) (Q (columnSum d L) L 9) := hPaired
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  have hNotNine : Q (columnSum d L) L 9 ≠ 9 := by
    intro hQnine
    obtain ⟨hUten, hUcut10⟩ := paired_nine (columnSum d L 10)
      (carry (columnSum d L) (L - 10)) (Q (columnSum d L) L 9) hTail hQnine
    have hQten := nine_q_tenth_at_most_four (columnSum d L) L hLseventeen
      hU hT hR hcU hcT hcR hUseven hUeight hUnine hUten (hIncoming hUten) hUcut10
    have hAllowed := (hOld.2 hUten hQnine).1
    rcases hAllowed with hFive | hSix
    · exact (by decide : ¬ (5 : Nat) ≤ 4) (hFive ▸ hQten)
    · exact (by decide : ¬ (6 : Nat) ≤ 4) (hSix ▸ hQten)
  refine ⟨hOld, hIncoming, hNotNine, ?_, ?_⟩
  · exact paired_five_six (columnSum d L 10)
      (carry (columnSum d L) (L - 10)) (Q (columnSum d L) L 9) hTail hNotNine
  · exact remove_qnine_nine (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) hOld hNotNine

#print axioms actual196_0001000_ten_eight_eighteen_qfive_six_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport
