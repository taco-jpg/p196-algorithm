import P196.Actual196NongrowthAdjacency.ZeroFourSixthCases

/-! Source only: the exact K=11 predecessor width is incompatible with
the same zero-four history. Existing width and sixth-case sources are unchanged.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourWidthTwelve

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem centre_filters_sixth
    (x q4 q5 a b c lowU lowT t : Nat)
    (hd : lowU ≤ 1) (he : lowT ≤ 1)
    (ha : a = (x+lowU)/10)
    (ht : t = (x+lowU)%10+(x+a)%10)
    (hb : b = (t+lowT)/10)
    (hCases :
      (q4 = 4 ∧
        ((x,q5,a,b,c) = (6,9,1,0,1) ∨
         (x,q5,a,b,c) = (7,5,0,1,1) ∨
         (x,q5,a,b,c) = (7,9,1,1,1) ∨
         (x,q5,a,b,c) = (8,14,1,0,0))) ∨
      (q4 = 13 ∧
        ((x,q5,a,b,c) = (9,5,1,1,1) ∨
         (x,q5,a,b,c) = (11,14,0,0,0)))) :
    q4 = 4 ∧ q5 = 5 := by
  simp only [Prod.mk.injEq] at hCases
  rcases hCases with ⟨h4, h⟩ | ⟨h13, h⟩
  · rcases h with h | h | h | h <;>
      rcases h with ⟨hx, hq, hau, hbt, hcr⟩ <;>
      constructor <;> omega
  · rcases h with h | h <;>
      rcases h with ⟨hx, hq, hau, hbt, hcr⟩ <;>
      constructor <;> omega

private theorem growing_twelve_prefix
    (q : Nat → Nat) (hq : Admissible 12 q)
    (q0 : q 0 = 11) (q1 : q 1 = 0) (q2 : q 2 = 4)
    (q3 : q 3 = 14) (q4 : q 4 = 4) (q5 : q 5 = 5)
    (hg : carry q 12 = 1) :
    nextColumns q 12 0 = 2 ∧ nextColumns q 12 1 = 2 ∧
    nextColumns q 12 2 = 4 ∧ nextColumns q 12 3 = 9 ∧
    nextColumns q 12 4 = 9 ∧ nextColumns q 12 5 = 9 ∧
    nextColumns q 12 6 = 10 := by
  have q6 : q 6 = 5 :=
    (hq.2.2.2.1 6 (by decide : 6 < 12)).trans q5
  have low0 : carry q 0 = 0 := rfl
  have low1 : carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [q0]
  have low2 : carry q 2 = 0 := by
    change (q 1+carry q 1)/10 = 0
    rw [q1, low1]
  have low3 : carry q 3 = 0 := by
    change (q 2+carry q 2)/10 = 0
    rw [q2, low2]
  have low4 : carry q 4 = 1 := by
    change (q 3+carry q 3)/10 = 1
    rw [q3, low3]
  have low5 : carry q 5 = 0 := by
    change (q 4+carry q 4)/10 = 0
    rw [q4, low4]
  have low6 : carry q 6 = 0 := by
    change (q 5+carry q 5)/10 = 0
    rw [q5, low5]
  have low7 : carry q 7 = 0 := by
    change (q 6+carry q 6)/10 = 0
    rw [q6, low6]
  have high8 : carry q 8 = 0 := by
    simpa only [q4, low7] using
      (folded_carry_transition q 12 4 (by decide) hq.2.2.2.1).2
  have high9 : carry q 9 = 1 := by
    simpa only [q3, high8] using
      (folded_carry_transition q 12 3 (by decide) hq.2.2.2.1).2
  have high10 : carry q 10 = 0 := by
    simpa only [q2, high9] using
      (folded_carry_transition q 12 2 (by decide) hq.2.2.2.1).2
  have high11 : carry q 11 = 0 := by
    simpa only [q1, high10] using
      (folded_carry_transition q 12 1 (by decide) hq.2.2.2.1).2

  have ext12 : extended q 12 12 = 1 := by
    simp only [extended, Nat.lt_irrefl, if_false, hg]
  have delay0 : extended q 12 11 = 1 := by
    simpa only [q0, high11] using
      folded_delay_update q 12 0 (by decide) hq.2.2.2.1
  have delay1 : extended q 12 10 = 0 := by
    simpa only [q1, high10] using
      folded_delay_update q 12 1 (by decide) hq.2.2.2.1
  have delay2 : extended q 12 9 = 5 := by
    simpa only [q2, high9] using
      folded_delay_update q 12 2 (by decide) hq.2.2.2.1
  have delay3 : extended q 12 8 = 4 := by
    simpa only [q3, high8] using
      folded_delay_update q 12 3 (by decide) hq.2.2.2.1
  have delay4 : extended q 12 7 = 4 := by
    simpa only [q4, low7] using
      folded_delay_update q 12 4 (by decide) hq.2.2.2.1
  have delay5 : extended q 12 6 = 5 := by
    simpa only [q5, low6] using
      folded_delay_update q 12 5 (by decide) hq.2.2.2.1
  have a0 : nextColumns q 12 0 = 2 := by
    simpa only [q0, low0, ext12] using
      folded_emission_overflow q 12 0 (by decide) hg
  have a1 : nextColumns q 12 1 = 2 := by
    simpa only [q1, low1, delay0] using
      folded_emission_overflow q 12 1 (by decide) hg
  have a2 : nextColumns q 12 2 = 4 := by
    simpa only [q2, low2, delay1] using
      folded_emission_overflow q 12 2 (by decide) hg
  have a3 : nextColumns q 12 3 = 9 := by
    simpa only [q3, low3, delay2] using
      folded_emission_overflow q 12 3 (by decide) hg
  have a4 : nextColumns q 12 4 = 9 := by
    simpa only [q4, low4, delay3] using
      folded_emission_overflow q 12 4 (by decide) hg
  have a5 : nextColumns q 12 5 = 9 := by
    simpa only [q5, low5, delay4] using
      folded_emission_overflow q 12 5 (by decide) hg
  have a6 : nextColumns q 12 6 = 10 := by
    simpa only [q6, low6, delay5] using
      folded_emission_overflow q 12 6 (by decide) hg
  exact ⟨a0, a1, a2, a3, a4, a5, a6⟩

private theorem ten_centre_forces_eighteen
    (A : Nat → Nat) (hAd : Admissible 13 A)
    (a0 : A 0 = 2) (a1 : A 1 = 2) (a2 : A 2 = 4)
    (a3 : A 3 = 9) (a4 : A 4 = 9) (a5 : A 5 = 9) (a6 : A 6 = 10)
    (hcA : carry A 13 = 0) (hcB : carry (nextColumns A 13) 13 = 0) :
    nextColumns (nextColumns A 13) 13 2 = 18 := by
  let B := nextColumns A 13
  have hBd : Admissible 13 B := by
    simpa only [nextWidth, hcA, if_true] using
      NormalizationBridge.admissible_next A 13 hAd
  have low0 : carry A 0 = 0 := rfl
  have low1 : carry A 1 = 0 := by
    change (A 0+0)/10 = 0
    rw [a0]
  have low2 : carry A 2 = 0 := by
    change (A 1+carry A 1)/10 = 0
    rw [a1, low1]
  have low3 : carry A 3 = 0 := by
    change (A 2+carry A 2)/10 = 0
    rw [a2, low2]
  have low4 : carry A 4 = 0 := by
    change (A 3+carry A 3)/10 = 0
    rw [a3, low3]
  have low5 : carry A 5 = 0 := by
    change (A 4+carry A 4)/10 = 0
    rw [a4, low4]
  have low6 : carry A 6 = 0 := by
    change (A 5+carry A 5)/10 = 0
    rw [a5, low5]
  have low7 : carry A 7 = 1 := by
    change (A 6+carry A 6)/10 = 1
    rw [a6, low6]
  have high8 : carry A 8 = 1 := by
    simpa only [a5, low7] using
      (folded_carry_transition A 13 5 (by decide) hAd.2.2.2.1).2
  have high9 : carry A 9 = 1 := by
    simpa only [a4, high8] using
      (folded_carry_transition A 13 4 (by decide) hAd.2.2.2.1).2
  have high10 : carry A 10 = 1 := by
    simpa only [a3, high9] using
      (folded_carry_transition A 13 3 (by decide) hAd.2.2.2.1).2
  have high11 : carry A 11 = 0 := by
    simpa only [a2, high10] using
      (folded_carry_transition A 13 2 (by decide) hAd.2.2.2.1).2
  have high12 : carry A 12 = 0 := by
    simpa only [a1, high11] using
      (folded_carry_transition A 13 1 (by decide) hAd.2.2.2.1).2

  have b0 : B 0 = 4 := by
    simpa only [a0, low0, high12] using
      folded_emission_no_overflow A 13 0 (by decide) hAd.2.2.2.1 hcA
  have b1 : B 1 = 4 := by
    simpa only [a1, low1, high11] using
      folded_emission_no_overflow A 13 1 (by decide) hAd.2.2.2.1 hcA
  have b2 : B 2 = 9 := by
    simpa only [a2, low2, high10] using
      folded_emission_no_overflow A 13 2 (by decide) hAd.2.2.2.1 hcA
  have b3 : B 3 = 9 := by
    simpa only [a3, low3, high9] using
      folded_emission_no_overflow A 13 3 (by decide) hAd.2.2.2.1 hcA
  have b4 : B 4 = 9 := by
    simpa only [a4, low4, high8] using
      folded_emission_no_overflow A 13 4 (by decide) hAd.2.2.2.1 hcA
  have b5 : B 5 = 9 := by
    simpa only [a5, low5, low7] using
      folded_emission_no_overflow A 13 5 (by decide) hAd.2.2.2.1 hcA
  have b6 : B 6 = 0 := by
    simpa only [a6, low6] using
      folded_emission_no_overflow A 13 6 (by decide) hAd.2.2.2.1 hcA
  have blow1 : carry B 1 = 0 := by
    change (B 0+0)/10 = 0
    rw [b0]
  have blow2 : carry B 2 = 0 := by
    change (B 1+carry B 1)/10 = 0
    rw [b1, blow1]
  have blow3 : carry B 3 = 0 := by
    change (B 2+carry B 2)/10 = 0
    rw [b2, blow2]
  have blow4 : carry B 4 = 0 := by
    change (B 3+carry B 3)/10 = 0
    rw [b3, blow3]
  have blow5 : carry B 5 = 0 := by
    change (B 4+carry B 4)/10 = 0
    rw [b4, blow4]
  have blow6 : carry B 6 = 0 := by
    change (B 5+carry B 5)/10 = 0
    rw [b5, blow5]
  have blow7 : carry B 7 = 0 := by
    change (B 6+carry B 6)/10 = 0
    rw [b6, blow6]
  have bhigh8 : carry B 8 = 0 := by
    simpa only [b5, blow7] using
      (folded_carry_transition B 13 5 (by decide) hBd.2.2.2.1).2
  have bhigh9 : carry B 9 = 0 := by
    simpa only [b4, bhigh8] using
      (folded_carry_transition B 13 4 (by decide) hBd.2.2.2.1).2
  have bhigh10 : carry B 10 = 0 := by
    simpa only [b3, bhigh9] using
      (folded_carry_transition B 13 3 (by decide) hBd.2.2.2.1).2
  simpa only [b2, blow2, bhigh10] using
    folded_emission_no_overflow B 13 2 (by decide) hBd.2.2.2.1 hcB

private theorem twelve_column_future_second
    (q : Nat → Nat) (hq : Admissible 12 q)
    (q0 : q 0 = 11) (q1 : q 1 = 0) (q2 : q 2 = 4)
    (q3 : q 3 = 14) (q4 : q 4 = 4) (q5 : q 5 = 5)
    (hg : carry q 12 = 1)
    (hA : carry (nextColumns q 12) 13 = 0)
    (hB : carry (nextColumns (nextColumns q 12) 13) 13 = 0) :
    nextColumns (nextColumns (nextColumns q 12) 13) 13 2 = 18 := by
  let A := nextColumns q 12
  have hAd : Admissible 13 A := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q 12 hq
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ :=
    growing_twelve_prefix q hq q0 q1 q2 q3 q4 q5 hg
  exact ten_centre_forces_eighteen A hAd a0 a1 a2 a3 a4 a5 a6 hA hB

private theorem eighteen_not_small (s : Nat) (he : s = 18) (hs : s ≤ 9) :
    False := by omega

private theorem twelve_of_eleven_ne (K : Nat) (h : 11 ≤ K) (hne : K ≠ 11) :
    12 ≤ K := by omega

private theorem width_eleven_impossible
    (P : Nat → Nat) (hP : Admissible 11 P) :
    let U := nextColumns P 11
    let L := nextWidth P 11
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    nextColumns (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) 2 ≤ 9 →
    False := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hgP : carry P 11 = 1 :=
    (ZeroFourWithPredecessor.same_history_with_predecessor P 11 hP (by decide)
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2).1
  obtain ⟨_, hOld, hCases⟩ :=
    ZeroFourSixthCases.same_history_correlated_sixth P 11 hP (by decide)
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hL : nextWidth P 11 = 12 := by
    simp only [nextWidth, hgP, Nat.one_ne_zero, if_false]
  simp only [hL] at hcU hcT hcR hQ0 hQone hQtwo hgQ hA hB hS2 hOld hCases
  let U := nextColumns P 11
  have hUd : Admissible 12 U := by
    simpa only [hL] using NormalizationBridge.admissible_next P 11 hP
  have hcu : carry U 12 = 0 := hcU
  have hct : carry (T U 12) 12 = 0 := hcT
  have hcr : carry (R U 12) 12 = 0 := hcR
  have hTd : Admissible 12 (T U 12) := by
    simpa only [T, nextWidth, hcu, if_true] using
      NormalizationBridge.admissible_next U 12 hUd
  have hRd : Admissible 12 (R U 12) := by
    simpa only [R, nextWidth, hct, if_true] using
      NormalizationBridge.admissible_next (T U 12) 12 hTd
  have hQd : Admissible 12 (Q U 12) := by
    simpa only [Q, nextWidth, hcr, if_true] using
      NormalizationBridge.admissible_next (R U 12) 12 hRd
  have q3 : Q U 12 3 = 14 :=
    congrArg (fun z : Nat × Nat × Nat × Nat × Nat => z.2.1) hOld
  have hCentreCases :
      (Q U 12 4 = 4 ∧
        ((U 5,Q U 12 5,carry U 6,carry (T U 12) 6,carry (R U 12) 6)
            = (6,9,1,0,1) ∨
         (U 5,Q U 12 5,carry U 6,carry (T U 12) 6,carry (R U 12) 6)
            = (7,5,0,1,1) ∨
         (U 5,Q U 12 5,carry U 6,carry (T U 12) 6,carry (R U 12) 6)
            = (7,9,1,1,1) ∨
         (U 5,Q U 12 5,carry U 6,carry (T U 12) 6,carry (R U 12) 6)
            = (8,14,1,0,0))) ∨
      (Q U 12 4 = 13 ∧
        ((U 5,Q U 12 5,carry U 6,carry (T U 12) 6,carry (R U 12) 6)
            = (9,5,1,1,1) ∨
         (U 5,Q U 12 5,carry U 6,carry (T U 12) 6,carry (R U 12) 6)
            = (11,14,0,0,0))) := by
    rcases hCases with ⟨hFifth, hSixth⟩ | ⟨hFifth, hSixth⟩
    · exact Or.inl
        ⟨congrArg (fun z : Nat × Nat × Nat × Nat × Nat × Nat => z.2.2.1) hFifth,
          hSixth⟩
    · exact Or.inr
        ⟨congrArg (fun z : Nat × Nat × Nat × Nat × Nat × Nat => z.2.2.1) hFifth,
          hSixth⟩

  have hd := carry_bounded U 12 hUd.2.2.1 5 (by decide : 5 ≤ 12)
  have he := carry_bounded (T U 12) 12 hTd.2.2.1 5 (by decide : 5 ≤ 12)
  have recU : carry U 6 = (U 5+carry U 5)/10 := rfl
  have recT : carry (T U 12) 6 = (T U 12 5+carry (T U 12) 5)/10 := rfl
  have eT : T U 12 5 =
      (U 5+carry U 5)%10+(U 5+carry U 6)%10 :=
    folded_emission_no_overflow U 12 5 (by decide) hUd.2.2.2.1 hcu
  obtain ⟨q4, q5⟩ := centre_filters_sixth (U 5) (Q U 12 4) (Q U 12 5)
    (carry U 6) (carry (T U 12) 6) (carry (R U 12) 6)
    (carry U 5) (carry (T U 12) 5) (T U 12 5)
    hd he recU eT recT hCentreCases
  have hEighteen := twelve_column_future_second (Q U 12) hQd
    hQ0 hQone hQtwo q3 q4 q5 hgQ hA hB
  exact eighteen_not_small _ hEighteen hS2

/-- The original same-history frame excludes K=11 and therefore has K>=12. -/
theorem same_history_width_ge_twelve
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K) :
    let U := nextColumns P K
    let L := nextWidth P K
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    nextColumns (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) 2 ≤ 9 →
    12 ≤ K := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hEleven := ZeroFourWidth.same_history_width_ge_eleven P K hP hK
    hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hne : K ≠ 11 := by
    intro he
    subst K
    exact width_eleven_impossible P hP
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  exact twelve_of_eleven_ne K hEleven hne

#print axioms same_history_width_ge_twelve

end P196.Actual196NongrowthAdjacency.ZeroFourWidthTwelve
