import P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness

/-!
SOURCE_ONLY_UNCOMPILED. The earlier fourteen-row forward certificate is unchanged.
This module excludes every admissible predecessor of its one complete qY word.
Growth is ruled out already by folded prefix[5,2]. Nongrowth at width53
forces the center coefficient17, contrary to the admissible even center.
Every positive numeric predecessor and every canonical split are covered;
the displayed Y is a closed corollary, including the zero input case.
No exclusion of all group3 words or actual196 first-hit theorem is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem low_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)

private theorem g_emission (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :
    nextColumns q L i = output q i + backOutput q L (i-1) := by
  have he := folded_emission_overflow q L i hi hg
  have hm : L-i < L := by omega
  have hind : L-1-(i-1) = L-i := by omega
  simpa only [output, backOutput, extended, if_pos hm, hind] using he

theorem growing_five_two_prefix_impossible
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : carry q L = 1)
    (hp : [nextColumns q L 0,nextColumns q L 1] = [5,2]) : False := by
  have h0 := congrArg (fun xs : List Nat => xs[0]!) hp
  change nextColumns q L 0 = 5 at h0
  have h1 := congrArg (fun xs : List Nat => xs[1]!) hp
  change nextColumns q L 1 = 2 at h1
  have hOuter := next_column_overflow_outer q L ha.1 hg
  have hBack := back_column_equation q L 0 ha.2.2.2.1 ha.1
  change backOutput q L 0 + 10 * backCarry q L 0 = q 0 + backCarry q L 1 at hBack
  have hBack0 : backCarry q L 0 = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hg
  have hBack1 := back_bit q L 1 ha
  have hLow1 := low_bit q L 1 ha (by omega)
  have hQ0 : q 0 = 14 := by omega
  have hEmit := g_emission q L 1 (by decide) (by omega) hg
  change nextColumns q L 1 = output q 1 + backOutput q L 0 at hEmit
  omega

private theorem nongrowing_center_impossible
    (q : Nat → Nat) (ha : Admissible 53 q) (hg : carry q 53 = 0)
    (hp : (List.range 53).map (nextColumns q 53) = [5,2,16,5,2,4,16,12,0,6,4,13,3,12,18,4,1,14,11,1,1,11,14,1,4,18,16,18,4,1,14,11,1,1,11,14,1,4,18,12,3,13,4,6,0,12,16,4,2,5,16,2,5]) : False := by
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q 53 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hg
  have hOut0 := congrArg (fun xs : List Nat => xs[0]!) hp
  change nextColumns q 53 0 = 5 at hOut0
  have hStep0 : q 0 = 2 ∧ carry q 1 = 0 ∧ backCarry q 53 1 = 1 := by
    have hRelation := ng_relation q 53 0 ha (by decide) hg
    change nextColumns q 53 0 + 10 * (carry q 1 + backCarry q 53 0) =
      2 * q 0 + carry q 0 + backCarry q 53 1 at hRelation
    have hLower := low_bounds q 0
    change 10 * carry q 1 ≤ q 0 + carry q 0 ∧
      q 0 + carry q 0 ≤ 10 * carry q 1 + 9 at hLower
    have hUpper := back_bounds q 53 0 ha (by decide)
    change 10 * backCarry q 53 0 ≤ q 0 + backCarry q 53 1 ∧
      q 0 + backCarry q 53 1 ≤ 10 * backCarry q 53 0 + 9 at hUpper
    have hLowBit := low_bit q 53 1 ha (by decide)
    have hBackBit := back_bit q 53 1 ha
    omega
  rcases hStep0 with ⟨hQ0, hLow1, hBack1⟩
  have hOut1 := congrArg (fun xs : List Nat => xs[1]!) hp
  change nextColumns q 53 1 = 2 at hOut1
  have hStep1 : q 1 = 11 ∧ carry q 2 = 1 ∧ backCarry q 53 2 = 0 := by
    have hRelation := ng_relation q 53 1 ha (by decide) hg
    change nextColumns q 53 1 + 10 * (carry q 2 + backCarry q 53 1) =
      2 * q 1 + carry q 1 + backCarry q 53 2 at hRelation
    have hLower := low_bounds q 1
    change 10 * carry q 2 ≤ q 1 + carry q 1 ∧
      q 1 + carry q 1 ≤ 10 * carry q 2 + 9 at hLower
    have hUpper := back_bounds q 53 1 ha (by decide)
    change 10 * backCarry q 53 1 ≤ q 1 + backCarry q 53 2 ∧
      q 1 + backCarry q 53 2 ≤ 10 * backCarry q 53 1 + 9 at hUpper
    have hLowBit := low_bit q 53 2 ha (by decide)
    have hBackBit := back_bit q 53 2 ha
    omega
  rcases hStep1 with ⟨hQ1, hLow2, hBack2⟩
  have hOut2 := congrArg (fun xs : List Nat => xs[2]!) hp
  change nextColumns q 53 2 = 16 at hOut2
  have hStep2 : q 2 = 7 ∧ carry q 3 = 0 ∧ backCarry q 53 3 = 1 := by
    have hRelation := ng_relation q 53 2 ha (by decide) hg
    change nextColumns q 53 2 + 10 * (carry q 3 + backCarry q 53 2) =
      2 * q 2 + carry q 2 + backCarry q 53 3 at hRelation
    have hLower := low_bounds q 2
    change 10 * carry q 3 ≤ q 2 + carry q 2 ∧
      q 2 + carry q 2 ≤ 10 * carry q 3 + 9 at hLower
    have hUpper := back_bounds q 53 2 ha (by decide)
    change 10 * backCarry q 53 2 ≤ q 2 + backCarry q 53 3 ∧
      q 2 + backCarry q 53 3 ≤ 10 * backCarry q 53 2 + 9 at hUpper
    have hLowBit := low_bit q 53 3 ha (by decide)
    have hBackBit := back_bit q 53 3 ha
    omega
  rcases hStep2 with ⟨hQ2, hLow3, hBack3⟩
  have hOut3 := congrArg (fun xs : List Nat => xs[3]!) hp
  change nextColumns q 53 3 = 5 at hOut3
  have hStep3 : q 3 = 12 ∧ carry q 4 = 1 ∧ backCarry q 53 4 = 1 := by
    have hRelation := ng_relation q 53 3 ha (by decide) hg
    change nextColumns q 53 3 + 10 * (carry q 4 + backCarry q 53 3) =
      2 * q 3 + carry q 3 + backCarry q 53 4 at hRelation
    have hLower := low_bounds q 3
    change 10 * carry q 4 ≤ q 3 + carry q 3 ∧
      q 3 + carry q 3 ≤ 10 * carry q 4 + 9 at hLower
    have hUpper := back_bounds q 53 3 ha (by decide)
    change 10 * backCarry q 53 3 ≤ q 3 + backCarry q 53 4 ∧
      q 3 + backCarry q 53 4 ≤ 10 * backCarry q 53 3 + 9 at hUpper
    have hLowBit := low_bit q 53 4 ha (by decide)
    have hBackBit := back_bit q 53 4 ha
    omega
  rcases hStep3 with ⟨hQ3, hLow4, hBack4⟩
  have hOut4 := congrArg (fun xs : List Nat => xs[4]!) hp
  change nextColumns q 53 4 = 2 at hOut4
  have hStep4 : q 4 = 10 ∧ carry q 5 = 1 ∧ backCarry q 53 5 = 1 := by
    have hRelation := ng_relation q 53 4 ha (by decide) hg
    change nextColumns q 53 4 + 10 * (carry q 5 + backCarry q 53 4) =
      2 * q 4 + carry q 4 + backCarry q 53 5 at hRelation
    have hLower := low_bounds q 4
    change 10 * carry q 5 ≤ q 4 + carry q 4 ∧
      q 4 + carry q 4 ≤ 10 * carry q 5 + 9 at hLower
    have hUpper := back_bounds q 53 4 ha (by decide)
    change 10 * backCarry q 53 4 ≤ q 4 + backCarry q 53 5 ∧
      q 4 + backCarry q 53 5 ≤ 10 * backCarry q 53 4 + 9 at hUpper
    have hLowBit := low_bit q 53 5 ha (by decide)
    have hBackBit := back_bit q 53 5 ha
    omega
  rcases hStep4 with ⟨hQ4, hLow5, hBack5⟩
  have hOut5 := congrArg (fun xs : List Nat => xs[5]!) hp
  change nextColumns q 53 5 = 4 at hOut5
  have hStep5 : q 5 = 11 ∧ carry q 6 = 1 ∧ backCarry q 53 6 = 1 := by
    have hRelation := ng_relation q 53 5 ha (by decide) hg
    change nextColumns q 53 5 + 10 * (carry q 6 + backCarry q 53 5) =
      2 * q 5 + carry q 5 + backCarry q 53 6 at hRelation
    have hLower := low_bounds q 5
    change 10 * carry q 6 ≤ q 5 + carry q 5 ∧
      q 5 + carry q 5 ≤ 10 * carry q 6 + 9 at hLower
    have hUpper := back_bounds q 53 5 ha (by decide)
    change 10 * backCarry q 53 5 ≤ q 5 + backCarry q 53 6 ∧
      q 5 + backCarry q 53 6 ≤ 10 * backCarry q 53 5 + 9 at hUpper
    have hLowBit := low_bit q 53 6 ha (by decide)
    have hBackBit := back_bit q 53 6 ha
    omega
  rcases hStep5 with ⟨hQ5, hLow6, hBack6⟩
  have hOut6 := congrArg (fun xs : List Nat => xs[6]!) hp
  change nextColumns q 53 6 = 16 at hOut6
  have hStep6 : q 6 = 17 ∧ carry q 7 = 1 ∧ backCarry q 53 7 = 1 := by
    have hRelation := ng_relation q 53 6 ha (by decide) hg
    change nextColumns q 53 6 + 10 * (carry q 7 + backCarry q 53 6) =
      2 * q 6 + carry q 6 + backCarry q 53 7 at hRelation
    have hLower := low_bounds q 6
    change 10 * carry q 7 ≤ q 6 + carry q 6 ∧
      q 6 + carry q 6 ≤ 10 * carry q 7 + 9 at hLower
    have hUpper := back_bounds q 53 6 ha (by decide)
    change 10 * backCarry q 53 6 ≤ q 6 + backCarry q 53 7 ∧
      q 6 + backCarry q 53 7 ≤ 10 * backCarry q 53 6 + 9 at hUpper
    have hLowBit := low_bit q 53 7 ha (by decide)
    have hBackBit := back_bit q 53 7 ha
    omega
  rcases hStep6 with ⟨hQ6, hLow7, hBack7⟩
  have hOut7 := congrArg (fun xs : List Nat => xs[7]!) hp
  change nextColumns q 53 7 = 12 at hOut7
  have hStep7 : q 7 = 15 ∧ carry q 8 = 1 ∧ backCarry q 53 8 = 1 := by
    have hRelation := ng_relation q 53 7 ha (by decide) hg
    change nextColumns q 53 7 + 10 * (carry q 8 + backCarry q 53 7) =
      2 * q 7 + carry q 7 + backCarry q 53 8 at hRelation
    have hLower := low_bounds q 7
    change 10 * carry q 8 ≤ q 7 + carry q 7 ∧
      q 7 + carry q 7 ≤ 10 * carry q 8 + 9 at hLower
    have hUpper := back_bounds q 53 7 ha (by decide)
    change 10 * backCarry q 53 7 ≤ q 7 + backCarry q 53 8 ∧
      q 7 + backCarry q 53 8 ≤ 10 * backCarry q 53 7 + 9 at hUpper
    have hLowBit := low_bit q 53 8 ha (by decide)
    have hBackBit := back_bit q 53 8 ha
    omega
  rcases hStep7 with ⟨hQ7, hLow8, hBack8⟩
  have hOut8 := congrArg (fun xs : List Nat => xs[8]!) hp
  change nextColumns q 53 8 = 0 at hOut8
  have hStep8 : q 8 = 9 ∧ carry q 9 = 1 ∧ backCarry q 53 9 = 1 := by
    have hRelation := ng_relation q 53 8 ha (by decide) hg
    change nextColumns q 53 8 + 10 * (carry q 9 + backCarry q 53 8) =
      2 * q 8 + carry q 8 + backCarry q 53 9 at hRelation
    have hLower := low_bounds q 8
    change 10 * carry q 9 ≤ q 8 + carry q 8 ∧
      q 8 + carry q 8 ≤ 10 * carry q 9 + 9 at hLower
    have hUpper := back_bounds q 53 8 ha (by decide)
    change 10 * backCarry q 53 8 ≤ q 8 + backCarry q 53 9 ∧
      q 8 + backCarry q 53 9 ≤ 10 * backCarry q 53 8 + 9 at hUpper
    have hLowBit := low_bit q 53 9 ha (by decide)
    have hBackBit := back_bit q 53 9 ha
    omega
  rcases hStep8 with ⟨hQ8, hLow9, hBack9⟩
  have hOut9 := congrArg (fun xs : List Nat => xs[9]!) hp
  change nextColumns q 53 9 = 6 at hOut9
  have hStep9 : q 9 = 12 ∧ carry q 10 = 1 ∧ backCarry q 53 10 = 1 := by
    have hRelation := ng_relation q 53 9 ha (by decide) hg
    change nextColumns q 53 9 + 10 * (carry q 10 + backCarry q 53 9) =
      2 * q 9 + carry q 9 + backCarry q 53 10 at hRelation
    have hLower := low_bounds q 9
    change 10 * carry q 10 ≤ q 9 + carry q 9 ∧
      q 9 + carry q 9 ≤ 10 * carry q 10 + 9 at hLower
    have hUpper := back_bounds q 53 9 ha (by decide)
    change 10 * backCarry q 53 9 ≤ q 9 + backCarry q 53 10 ∧
      q 9 + backCarry q 53 10 ≤ 10 * backCarry q 53 9 + 9 at hUpper
    have hLowBit := low_bit q 53 10 ha (by decide)
    have hBackBit := back_bit q 53 10 ha
    omega
  rcases hStep9 with ⟨hQ9, hLow10, hBack10⟩
  have hOut10 := congrArg (fun xs : List Nat => xs[10]!) hp
  change nextColumns q 53 10 = 4 at hOut10
  have hStep10 : q 10 = 11 ∧ carry q 11 = 1 ∧ backCarry q 53 11 = 1 := by
    have hRelation := ng_relation q 53 10 ha (by decide) hg
    change nextColumns q 53 10 + 10 * (carry q 11 + backCarry q 53 10) =
      2 * q 10 + carry q 10 + backCarry q 53 11 at hRelation
    have hLower := low_bounds q 10
    change 10 * carry q 11 ≤ q 10 + carry q 10 ∧
      q 10 + carry q 10 ≤ 10 * carry q 11 + 9 at hLower
    have hUpper := back_bounds q 53 10 ha (by decide)
    change 10 * backCarry q 53 10 ≤ q 10 + backCarry q 53 11 ∧
      q 10 + backCarry q 53 11 ≤ 10 * backCarry q 53 10 + 9 at hUpper
    have hLowBit := low_bit q 53 11 ha (by decide)
    have hBackBit := back_bit q 53 11 ha
    omega
  rcases hStep10 with ⟨hQ10, hLow11, hBack11⟩
  have hOut11 := congrArg (fun xs : List Nat => xs[11]!) hp
  change nextColumns q 53 11 = 13 at hOut11
  have hStep11 : q 11 = 16 ∧ carry q 12 = 1 ∧ backCarry q 53 12 = 0 := by
    have hRelation := ng_relation q 53 11 ha (by decide) hg
    change nextColumns q 53 11 + 10 * (carry q 12 + backCarry q 53 11) =
      2 * q 11 + carry q 11 + backCarry q 53 12 at hRelation
    have hLower := low_bounds q 11
    change 10 * carry q 12 ≤ q 11 + carry q 11 ∧
      q 11 + carry q 11 ≤ 10 * carry q 12 + 9 at hLower
    have hUpper := back_bounds q 53 11 ha (by decide)
    change 10 * backCarry q 53 11 ≤ q 11 + backCarry q 53 12 ∧
      q 11 + backCarry q 53 12 ≤ 10 * backCarry q 53 11 + 9 at hUpper
    have hLowBit := low_bit q 53 12 ha (by decide)
    have hBackBit := back_bit q 53 12 ha
    omega
  rcases hStep11 with ⟨hQ11, hLow12, hBack12⟩
  have hOut12 := congrArg (fun xs : List Nat => xs[12]!) hp
  change nextColumns q 53 12 = 3 at hOut12
  have hStep12 : q 12 = 1 ∧ carry q 13 = 0 ∧ backCarry q 53 13 = 0 := by
    have hRelation := ng_relation q 53 12 ha (by decide) hg
    change nextColumns q 53 12 + 10 * (carry q 13 + backCarry q 53 12) =
      2 * q 12 + carry q 12 + backCarry q 53 13 at hRelation
    have hLower := low_bounds q 12
    change 10 * carry q 13 ≤ q 12 + carry q 12 ∧
      q 12 + carry q 12 ≤ 10 * carry q 13 + 9 at hLower
    have hUpper := back_bounds q 53 12 ha (by decide)
    change 10 * backCarry q 53 12 ≤ q 12 + backCarry q 53 13 ∧
      q 12 + backCarry q 53 13 ≤ 10 * backCarry q 53 12 + 9 at hUpper
    have hLowBit := low_bit q 53 13 ha (by decide)
    have hBackBit := back_bit q 53 13 ha
    omega
  rcases hStep12 with ⟨hQ12, hLow13, hBack13⟩
  have hOut13 := congrArg (fun xs : List Nat => xs[13]!) hp
  change nextColumns q 53 13 = 12 at hOut13
  have hStep13 : q 13 = 6 ∧ carry q 14 = 0 ∧ backCarry q 53 14 = 0 := by
    have hRelation := ng_relation q 53 13 ha (by decide) hg
    change nextColumns q 53 13 + 10 * (carry q 14 + backCarry q 53 13) =
      2 * q 13 + carry q 13 + backCarry q 53 14 at hRelation
    have hLower := low_bounds q 13
    change 10 * carry q 14 ≤ q 13 + carry q 13 ∧
      q 13 + carry q 13 ≤ 10 * carry q 14 + 9 at hLower
    have hUpper := back_bounds q 53 13 ha (by decide)
    change 10 * backCarry q 53 13 ≤ q 13 + backCarry q 53 14 ∧
      q 13 + backCarry q 53 14 ≤ 10 * backCarry q 53 13 + 9 at hUpper
    have hLowBit := low_bit q 53 14 ha (by decide)
    have hBackBit := back_bit q 53 14 ha
    omega
  rcases hStep13 with ⟨hQ13, hLow14, hBack14⟩
  have hOut14 := congrArg (fun xs : List Nat => xs[14]!) hp
  change nextColumns q 53 14 = 18 at hOut14
  have hStep14 : q 14 = 9 ∧ carry q 15 = 0 ∧ backCarry q 53 15 = 0 := by
    have hRelation := ng_relation q 53 14 ha (by decide) hg
    change nextColumns q 53 14 + 10 * (carry q 15 + backCarry q 53 14) =
      2 * q 14 + carry q 14 + backCarry q 53 15 at hRelation
    have hLower := low_bounds q 14
    change 10 * carry q 15 ≤ q 14 + carry q 14 ∧
      q 14 + carry q 14 ≤ 10 * carry q 15 + 9 at hLower
    have hUpper := back_bounds q 53 14 ha (by decide)
    change 10 * backCarry q 53 14 ≤ q 14 + backCarry q 53 15 ∧
      q 14 + backCarry q 53 15 ≤ 10 * backCarry q 53 14 + 9 at hUpper
    have hLowBit := low_bit q 53 15 ha (by decide)
    have hBackBit := back_bit q 53 15 ha
    omega
  rcases hStep14 with ⟨hQ14, hLow15, hBack15⟩
  have hOut15 := congrArg (fun xs : List Nat => xs[15]!) hp
  change nextColumns q 53 15 = 4 at hOut15
  have hStep15 : q 15 = 2 ∧ carry q 16 = 0 ∧ backCarry q 53 16 = 0 := by
    have hRelation := ng_relation q 53 15 ha (by decide) hg
    change nextColumns q 53 15 + 10 * (carry q 16 + backCarry q 53 15) =
      2 * q 15 + carry q 15 + backCarry q 53 16 at hRelation
    have hLower := low_bounds q 15
    change 10 * carry q 16 ≤ q 15 + carry q 15 ∧
      q 15 + carry q 15 ≤ 10 * carry q 16 + 9 at hLower
    have hUpper := back_bounds q 53 15 ha (by decide)
    change 10 * backCarry q 53 15 ≤ q 15 + backCarry q 53 16 ∧
      q 15 + backCarry q 53 16 ≤ 10 * backCarry q 53 15 + 9 at hUpper
    have hLowBit := low_bit q 53 16 ha (by decide)
    have hBackBit := back_bit q 53 16 ha
    omega
  rcases hStep15 with ⟨hQ15, hLow16, hBack16⟩
  have hOut16 := congrArg (fun xs : List Nat => xs[16]!) hp
  change nextColumns q 53 16 = 1 at hOut16
  have hStep16 : q 16 = 0 ∧ carry q 17 = 0 ∧ backCarry q 53 17 = 1 := by
    have hRelation := ng_relation q 53 16 ha (by decide) hg
    change nextColumns q 53 16 + 10 * (carry q 17 + backCarry q 53 16) =
      2 * q 16 + carry q 16 + backCarry q 53 17 at hRelation
    have hLower := low_bounds q 16
    change 10 * carry q 17 ≤ q 16 + carry q 16 ∧
      q 16 + carry q 16 ≤ 10 * carry q 17 + 9 at hLower
    have hUpper := back_bounds q 53 16 ha (by decide)
    change 10 * backCarry q 53 16 ≤ q 16 + backCarry q 53 17 ∧
      q 16 + backCarry q 53 17 ≤ 10 * backCarry q 53 16 + 9 at hUpper
    have hLowBit := low_bit q 53 17 ha (by decide)
    have hBackBit := back_bit q 53 17 ha
    omega
  rcases hStep16 with ⟨hQ16, hLow17, hBack17⟩
  have hOut17 := congrArg (fun xs : List Nat => xs[17]!) hp
  change nextColumns q 53 17 = 14 at hOut17
  have hStep17 : q 17 = 17 ∧ carry q 18 = 1 ∧ backCarry q 53 18 = 0 := by
    have hRelation := ng_relation q 53 17 ha (by decide) hg
    change nextColumns q 53 17 + 10 * (carry q 18 + backCarry q 53 17) =
      2 * q 17 + carry q 17 + backCarry q 53 18 at hRelation
    have hLower := low_bounds q 17
    change 10 * carry q 18 ≤ q 17 + carry q 17 ∧
      q 17 + carry q 17 ≤ 10 * carry q 18 + 9 at hLower
    have hUpper := back_bounds q 53 17 ha (by decide)
    change 10 * backCarry q 53 17 ≤ q 17 + backCarry q 53 18 ∧
      q 17 + backCarry q 53 18 ≤ 10 * backCarry q 53 17 + 9 at hUpper
    have hLowBit := low_bit q 53 18 ha (by decide)
    have hBackBit := back_bit q 53 18 ha
    omega
  rcases hStep17 with ⟨hQ17, hLow18, hBack18⟩
  have hOut18 := congrArg (fun xs : List Nat => xs[18]!) hp
  change nextColumns q 53 18 = 11 at hOut18
  have hStep18 : q 18 = 5 ∧ carry q 19 = 0 ∧ backCarry q 53 19 = 0 := by
    have hRelation := ng_relation q 53 18 ha (by decide) hg
    change nextColumns q 53 18 + 10 * (carry q 19 + backCarry q 53 18) =
      2 * q 18 + carry q 18 + backCarry q 53 19 at hRelation
    have hLower := low_bounds q 18
    change 10 * carry q 19 ≤ q 18 + carry q 18 ∧
      q 18 + carry q 18 ≤ 10 * carry q 19 + 9 at hLower
    have hUpper := back_bounds q 53 18 ha (by decide)
    change 10 * backCarry q 53 18 ≤ q 18 + backCarry q 53 19 ∧
      q 18 + backCarry q 53 19 ≤ 10 * backCarry q 53 18 + 9 at hUpper
    have hLowBit := low_bit q 53 19 ha (by decide)
    have hBackBit := back_bit q 53 19 ha
    omega
  rcases hStep18 with ⟨hQ18, hLow19, hBack19⟩
  have hOut19 := congrArg (fun xs : List Nat => xs[19]!) hp
  change nextColumns q 53 19 = 1 at hOut19
  have hStep19 : q 19 = 0 ∧ carry q 20 = 0 ∧ backCarry q 53 20 = 1 := by
    have hRelation := ng_relation q 53 19 ha (by decide) hg
    change nextColumns q 53 19 + 10 * (carry q 20 + backCarry q 53 19) =
      2 * q 19 + carry q 19 + backCarry q 53 20 at hRelation
    have hLower := low_bounds q 19
    change 10 * carry q 20 ≤ q 19 + carry q 19 ∧
      q 19 + carry q 19 ≤ 10 * carry q 20 + 9 at hLower
    have hUpper := back_bounds q 53 19 ha (by decide)
    change 10 * backCarry q 53 19 ≤ q 19 + backCarry q 53 20 ∧
      q 19 + backCarry q 53 20 ≤ 10 * backCarry q 53 19 + 9 at hUpper
    have hLowBit := low_bit q 53 20 ha (by decide)
    have hBackBit := back_bit q 53 20 ha
    omega
  rcases hStep19 with ⟨hQ19, hLow20, hBack20⟩
  have hOut20 := congrArg (fun xs : List Nat => xs[20]!) hp
  change nextColumns q 53 20 = 1 at hOut20
  have hStep20 : q 20 = 10 ∧ carry q 21 = 1 ∧ backCarry q 53 21 = 1 := by
    have hRelation := ng_relation q 53 20 ha (by decide) hg
    change nextColumns q 53 20 + 10 * (carry q 21 + backCarry q 53 20) =
      2 * q 20 + carry q 20 + backCarry q 53 21 at hRelation
    have hLower := low_bounds q 20
    change 10 * carry q 21 ≤ q 20 + carry q 20 ∧
      q 20 + carry q 20 ≤ 10 * carry q 21 + 9 at hLower
    have hUpper := back_bounds q 53 20 ha (by decide)
    change 10 * backCarry q 53 20 ≤ q 20 + backCarry q 53 21 ∧
      q 20 + backCarry q 53 21 ≤ 10 * backCarry q 53 20 + 9 at hUpper
    have hLowBit := low_bit q 53 21 ha (by decide)
    have hBackBit := back_bit q 53 21 ha
    omega
  rcases hStep20 with ⟨hQ20, hLow21, hBack21⟩
  have hOut21 := congrArg (fun xs : List Nat => xs[21]!) hp
  change nextColumns q 53 21 = 11 at hOut21
  have hStep21 : q 21 = 15 ∧ carry q 22 = 1 ∧ backCarry q 53 22 = 0 := by
    have hRelation := ng_relation q 53 21 ha (by decide) hg
    change nextColumns q 53 21 + 10 * (carry q 22 + backCarry q 53 21) =
      2 * q 21 + carry q 21 + backCarry q 53 22 at hRelation
    have hLower := low_bounds q 21
    change 10 * carry q 22 ≤ q 21 + carry q 21 ∧
      q 21 + carry q 21 ≤ 10 * carry q 22 + 9 at hLower
    have hUpper := back_bounds q 53 21 ha (by decide)
    change 10 * backCarry q 53 21 ≤ q 21 + backCarry q 53 22 ∧
      q 21 + backCarry q 53 22 ≤ 10 * backCarry q 53 21 + 9 at hUpper
    have hLowBit := low_bit q 53 22 ha (by decide)
    have hBackBit := back_bit q 53 22 ha
    omega
  rcases hStep21 with ⟨hQ21, hLow22, hBack22⟩
  have hOut22 := congrArg (fun xs : List Nat => xs[22]!) hp
  change nextColumns q 53 22 = 14 at hOut22
  have hStep22 : q 22 = 6 ∧ carry q 23 = 0 ∧ backCarry q 53 23 = 1 := by
    have hRelation := ng_relation q 53 22 ha (by decide) hg
    change nextColumns q 53 22 + 10 * (carry q 23 + backCarry q 53 22) =
      2 * q 22 + carry q 22 + backCarry q 53 23 at hRelation
    have hLower := low_bounds q 22
    change 10 * carry q 23 ≤ q 22 + carry q 22 ∧
      q 22 + carry q 22 ≤ 10 * carry q 23 + 9 at hLower
    have hUpper := back_bounds q 53 22 ha (by decide)
    change 10 * backCarry q 53 22 ≤ q 22 + backCarry q 53 23 ∧
      q 22 + backCarry q 53 23 ≤ 10 * backCarry q 53 22 + 9 at hUpper
    have hLowBit := low_bit q 53 23 ha (by decide)
    have hBackBit := back_bit q 53 23 ha
    omega
  rcases hStep22 with ⟨hQ22, hLow23, hBack23⟩
  have hOut23 := congrArg (fun xs : List Nat => xs[23]!) hp
  change nextColumns q 53 23 = 1 at hOut23
  have hStep23 : q 23 = 10 ∧ carry q 24 = 1 ∧ backCarry q 53 24 = 1 := by
    have hRelation := ng_relation q 53 23 ha (by decide) hg
    change nextColumns q 53 23 + 10 * (carry q 24 + backCarry q 53 23) =
      2 * q 23 + carry q 23 + backCarry q 53 24 at hRelation
    have hLower := low_bounds q 23
    change 10 * carry q 24 ≤ q 23 + carry q 23 ∧
      q 23 + carry q 23 ≤ 10 * carry q 24 + 9 at hLower
    have hUpper := back_bounds q 53 23 ha (by decide)
    change 10 * backCarry q 53 23 ≤ q 23 + backCarry q 53 24 ∧
      q 23 + backCarry q 53 24 ≤ 10 * backCarry q 53 23 + 9 at hUpper
    have hLowBit := low_bit q 53 24 ha (by decide)
    have hBackBit := back_bit q 53 24 ha
    omega
  rcases hStep23 with ⟨hQ23, hLow24, hBack24⟩
  have hOut24 := congrArg (fun xs : List Nat => xs[24]!) hp
  change nextColumns q 53 24 = 4 at hOut24
  have hStep24 : q 24 = 11 ∧ carry q 25 = 1 ∧ backCarry q 53 25 = 1 := by
    have hRelation := ng_relation q 53 24 ha (by decide) hg
    change nextColumns q 53 24 + 10 * (carry q 25 + backCarry q 53 24) =
      2 * q 24 + carry q 24 + backCarry q 53 25 at hRelation
    have hLower := low_bounds q 24
    change 10 * carry q 25 ≤ q 24 + carry q 24 ∧
      q 24 + carry q 24 ≤ 10 * carry q 25 + 9 at hLower
    have hUpper := back_bounds q 53 24 ha (by decide)
    change 10 * backCarry q 53 24 ≤ q 24 + backCarry q 53 25 ∧
      q 24 + backCarry q 53 25 ≤ 10 * backCarry q 53 24 + 9 at hUpper
    have hLowBit := low_bit q 53 25 ha (by decide)
    have hBackBit := back_bit q 53 25 ha
    omega
  rcases hStep24 with ⟨hQ24, hLow25, hBack25⟩
  have hOut25 := congrArg (fun xs : List Nat => xs[25]!) hp
  change nextColumns q 53 25 = 18 at hOut25
  have hStep25 : q 25 = 18 ∧ carry q 26 = 1 ∧ backCarry q 53 26 = 1 := by
    have hRelation := ng_relation q 53 25 ha (by decide) hg
    change nextColumns q 53 25 + 10 * (carry q 26 + backCarry q 53 25) =
      2 * q 25 + carry q 25 + backCarry q 53 26 at hRelation
    have hLower := low_bounds q 25
    change 10 * carry q 26 ≤ q 25 + carry q 25 ∧
      q 25 + carry q 25 ≤ 10 * carry q 26 + 9 at hLower
    have hUpper := back_bounds q 53 25 ha (by decide)
    change 10 * backCarry q 53 25 ≤ q 25 + backCarry q 53 26 ∧
      q 25 + backCarry q 53 26 ≤ 10 * backCarry q 53 25 + 9 at hUpper
    have hLowBit := low_bit q 53 26 ha (by decide)
    have hBackBit := back_bit q 53 26 ha
    omega
  rcases hStep25 with ⟨hQ25, hLow26, hBack26⟩
  have hCenter := congrArg (fun xs : List Nat => xs[26]!) hp
  change nextColumns q 53 26 = 16 at hCenter
  have hEmission := ng_emission q 53 26 hg
  change nextColumns q 53 26 = output q 26 + output q 26 at hEmission
  have hColumn := column_equation q 26
  change output q 26 + 10 * carry q 27 = q 26 + carry q 26 at hColumn
  have hCarry27 : carry q 27 = 1 := by
    simpa only [backCarry] using hBack26
  have hOdd : q 26 = 17 := by omega
  have hEven := ha.2.2.2.2 26 (by decide) (by decide)
  exact (by decide : (17 : Nat) % 2 ≠ 0)
    ((congrArg (fun v : Nat => v % 2) hOdd).symm.trans hEven)

theorem whole_y_word_no_folded_predecessor
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hWidth : nextWidth q L = 53)
    (hWord : (List.range 53).map (nextColumns q L) = [5,2,16,5,2,4,16,12,0,6,4,13,3,12,18,4,1,14,11,1,1,11,14,1,4,18,16,18,4,1,14,11,1,1,11,14,1,4,18,12,3,13,4,6,0,12,16,4,2,5,16,2,5]) : False := by
  have hBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hCases : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hCases with hg | hg
  · have hL : L = 53 := by simpa [nextWidth, hg] using hWidth
    subst L
    exact nongrowing_center_impossible q ha hg hWord
  · have hLength : L + 1 = 53 := by simpa [nextWidth, hg] using hWidth
    have hL : 2 ≤ L := by omega
    have h0 := congrArg (fun xs : List Nat => xs[0]!) hWord
    change nextColumns q L 0 = 5 at h0
    have h1 := congrArg (fun xs : List Nat => xs[1]!) hWord
    change nextColumns q L 1 = 2 at h1
    have hPrefix : [nextColumns q L 0,nextColumns q L 1] = [5,2] := by rw [h0, h1]
    exact growing_five_two_prefix_impossible q L ha hL hg hPrefix

theorem whole_y_word_no_numeric_predecessor
    : ¬ ∃ (n : Nat) (e : Nat → Nat), 0 < n ∧
      Canonical (Lychrel196.step n) e 53 ∧
      (List.range 53).map (columnSum e 53) = [5,2,16,5,2,4,16,12,0,6,4,13,3,12,18,4,1,14,11,1,1,11,14,1,4,18,16,18,4,1,14,11,1,1,11,14,1,4,18,12,3,13,4,6,0,12,16,4,2,5,16,2,5] := by
  rintro ⟨n, e, hn, he, hWord⟩
  obtain ⟨d, L, hc⟩ := canonical_exists n hn
  have ha : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible n d L hc
  obtain ⟨f, hf, hRep⟩ := representation_next n d (columnSum d L) L hc (fun _ _ => rfl)
  have hWidth : nextWidth (columnSum d L) L = 53 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (Lychrel196.step n) f (nextWidth (columnSum d L) L) hf).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (Lychrel196.step n) e 53 he)
  have hf53 : Canonical (Lychrel196.step n) f 53 := by simpa only [hWidth] using hf
  have hRep53 : ∀ i, i < 53 → columnSum f 53 i = nextColumns (columnSum d L) L i := by
    simpa only [hWidth] using hRep
  have hSame : ∀ i, i < 53 → columnSum f 53 i = columnSum e 53 i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums (Lychrel196.step n)
      (Lychrel196.step n) f e 53 hf53 he).mp rfl
  have hNext : ∀ i, i < 53 → nextColumns (columnSum d L) L i = columnSum e 53 i := by
    intro i hi
    exact (hRep53 i hi).symm.trans (hSame i hi)
  have hMap : (List.range 53).map (nextColumns (columnSum d L) L) =
      (List.range 53).map (columnSum e 53) := by
    change [nextColumns (columnSum d L) L 0,nextColumns (columnSum d L) L 1,nextColumns (columnSum d L) L 2,nextColumns (columnSum d L) L 3,nextColumns (columnSum d L) L 4,nextColumns (columnSum d L) L 5,nextColumns (columnSum d L) L 6,nextColumns (columnSum d L) L 7,nextColumns (columnSum d L) L 8,nextColumns (columnSum d L) L 9,nextColumns (columnSum d L) L 10,nextColumns (columnSum d L) L 11,nextColumns (columnSum d L) L 12,nextColumns (columnSum d L) L 13,nextColumns (columnSum d L) L 14,nextColumns (columnSum d L) L 15,nextColumns (columnSum d L) L 16,nextColumns (columnSum d L) L 17,nextColumns (columnSum d L) L 18,nextColumns (columnSum d L) L 19,nextColumns (columnSum d L) L 20,nextColumns (columnSum d L) L 21,nextColumns (columnSum d L) L 22,nextColumns (columnSum d L) L 23,nextColumns (columnSum d L) L 24,nextColumns (columnSum d L) L 25,nextColumns (columnSum d L) L 26,nextColumns (columnSum d L) L 27,nextColumns (columnSum d L) L 28,nextColumns (columnSum d L) L 29,nextColumns (columnSum d L) L 30,nextColumns (columnSum d L) L 31,nextColumns (columnSum d L) L 32,nextColumns (columnSum d L) L 33,nextColumns (columnSum d L) L 34,nextColumns (columnSum d L) L 35,nextColumns (columnSum d L) L 36,nextColumns (columnSum d L) L 37,nextColumns (columnSum d L) L 38,nextColumns (columnSum d L) L 39,nextColumns (columnSum d L) L 40,nextColumns (columnSum d L) L 41,nextColumns (columnSum d L) L 42,nextColumns (columnSum d L) L 43,nextColumns (columnSum d L) L 44,nextColumns (columnSum d L) L 45,nextColumns (columnSum d L) L 46,nextColumns (columnSum d L) L 47,nextColumns (columnSum d L) L 48,nextColumns (columnSum d L) L 49,nextColumns (columnSum d L) L 50,nextColumns (columnSum d L) L 51,nextColumns (columnSum d L) L 52] =
      [columnSum e 53 0,columnSum e 53 1,columnSum e 53 2,columnSum e 53 3,columnSum e 53 4,columnSum e 53 5,columnSum e 53 6,columnSum e 53 7,columnSum e 53 8,columnSum e 53 9,columnSum e 53 10,columnSum e 53 11,columnSum e 53 12,columnSum e 53 13,columnSum e 53 14,columnSum e 53 15,columnSum e 53 16,columnSum e 53 17,columnSum e 53 18,columnSum e 53 19,columnSum e 53 20,columnSum e 53 21,columnSum e 53 22,columnSum e 53 23,columnSum e 53 24,columnSum e 53 25,columnSum e 53 26,columnSum e 53 27,columnSum e 53 28,columnSum e 53 29,columnSum e 53 30,columnSum e 53 31,columnSum e 53 32,columnSum e 53 33,columnSum e 53 34,columnSum e 53 35,columnSum e 53 36,columnSum e 53 37,columnSum e 53 38,columnSum e 53 39,columnSum e 53 40,columnSum e 53 41,columnSum e 53 42,columnSum e 53 43,columnSum e 53 44,columnSum e 53 45,columnSum e 53 46,columnSum e 53 47,columnSum e 53 48,columnSum e 53 49,columnSum e 53 50,columnSum e 53 51,columnSum e 53 52]
    rw [hNext 0 (by decide),hNext 1 (by decide),hNext 2 (by decide),hNext 3 (by decide),hNext 4 (by decide),hNext 5 (by decide),hNext 6 (by decide),hNext 7 (by decide),hNext 8 (by decide),hNext 9 (by decide),hNext 10 (by decide),hNext 11 (by decide),hNext 12 (by decide),hNext 13 (by decide),hNext 14 (by decide),hNext 15 (by decide),hNext 16 (by decide),hNext 17 (by decide),hNext 18 (by decide),hNext 19 (by decide),hNext 20 (by decide),hNext 21 (by decide),hNext 22 (by decide),hNext 23 (by decide),hNext 24 (by decide),hNext 25 (by decide),hNext 26 (by decide),hNext 27 (by decide),hNext 28 (by decide),hNext 29 (by decide),hNext 30 (by decide),hNext 31 (by decide),hNext 32 (by decide),hNext 33 (by decide),hNext 34 (by decide),hNext 35 (by decide),hNext 36 (by decide),hNext 37 (by decide),hNext 38 (by decide),hNext 39 (by decide),hNext 40 (by decide),hNext 41 (by decide),hNext 42 (by decide),hNext 43 (by decide),hNext 44 (by decide),hNext 45 (by decide),hNext 46 (by decide),hNext 47 (by decide),hNext 48 (by decide),hNext 49 (by decide),hNext 50 (by decide),hNext 51 (by decide),hNext 52 (by decide)]
  exact whole_y_word_no_folded_predecessor (columnSum d L) L ha hWidth (hMap.trans hWord)

theorem displayed_y_no_numeric_predecessor
    : ¬ ∃ n : Nat, Lychrel196.step n = 52952499064939941991199149890052002500930400037000700 := by
  rintro ⟨n, hStep⟩
  by_cases hZero : n = 0
  · subst n
    exact (by decide : Lychrel196.step 0 ≠ 52952499064939941991199149890052002500930400037000700) hStep
  · have hn : 0 < n := by omega
    have hRow := P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness.complete_fourteen_row_mod99_realization.1
    have hCan : Canonical (Lychrel196.step n) P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness.digitsY 53 := by
      simpa only [hStep] using hRow.1
    exact whole_y_word_no_numeric_predecessor
      ⟨n, P196.Direct196Nongrowth.GroupThreeFourteenRowModNinetyNineWitness.digitsY, hn, hCan, hRow.2.2.1⟩

#print axioms growing_five_two_prefix_impossible
#print axioms whole_y_word_no_folded_predecessor
#print axioms whole_y_word_no_numeric_predecessor
#print axioms displayed_y_no_numeric_predecessor
end P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction
