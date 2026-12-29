import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Growing outputs beginning [10,0] or [10,9]
have third coefficient at most10. Canonical [10,0/9,11] therefore forces
nongrowth with the complete SAME output map retained. -/
namespace P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

private theorem fringe_carry_equations (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) :
    carry q (i+1)=(q i+carry q i)/10 ∧
      backCarry q N i=(q i+backCarry q N (i+1))/10 := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem fringe_growing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi0 : 0 < i) (hi : i < N)
    (hGrow : carry q N = 1) :
    nextColumns q N i + 10 * (carry q (i + 1) + backCarry q N (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q N i := by
  have hIndex : N - (i - 1) = N - i + 1 := by omega
  simpa only [backCarry,hIndex] using
    next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hGrow

private theorem canonical_next_map (n s : Nat) (b d : Nat → Nat) (K L : Nat)
    (hb : Canonical (orbit n s) b K)
    (hd : Canonical (orbit n (s + 1)) d L) :
    nextWidth (columnSum b K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i := by
  let q : Nat → Nat := columnSum b K
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n s) b q K hb
    (fun _ _ => rfl)
  have hdStep : Canonical (step (orbit n s)) d L := hd
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n s)) f d (nextWidth q K) L hf hdStep
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by rw [hw]; exact hi)).symm.trans
    (hcols i (by rw [hw]; exact hi))

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem scalar_ten_head (x c : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_he : 10+10*c=x+1) :
    x=9 ∧ c=0 := by omega

private theorem scalar_zero_second (x c b : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hb : b ≤ 1)
    (_he : 10*c=x) (_hr : 1=(x+b)/10) :
    x=10 ∧ c=1 := by omega

private theorem scalar_nine_second (x c b : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hb : b ≤ 1)
    (_he : 9+10*c=x) (_hr : 1=(x+b)/10) :
    x=9 ∧ c=0 ∧ b=1 := by omega

private theorem scalar_terminal_nine (b : Nat)
    (_hb : b≤1) (_he : 1=(9+b)/10) : b=1 := by omega

private theorem affine_second (y x c : Nat)
    (_he : y+10*(c+1)=x+9+0+1) : y+10*c=x := by omega

private theorem affine_zero_third (x c b y z : Nat)
    (_he : y+10*(c+1)=x+10+1+b)
    (_hz : z+10*c=x+1) (_hb : b≤1) (_hz9 : z≤9) :
    y≤10 := by omega

private theorem affine_nine_third (x c y z : Nat)
    (_he : y+10*(c+1)=x+9+0+1)
    (_hz : z+10*c=x+0) (_hz9 : z≤9) : y≤10 := by omega

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

private theorem input_width_three (q : Nat → Nat) (M L : Nat)
    (hWidth : nextWidth q M=L) (hL : 4≤L) : 3≤M := by
  unfold nextWidth at hWidth
  split at hWidth <;> omega

theorem growing_ten_zero_nine_third_le_ten (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 3 ≤ N) (hGrow : carry q N=1)
    (h0 : nextColumns q N 0=10)
    (h1 : nextColumns q N 1=0 ∨ nextColumns q N 1=9) :
    nextColumns q N 2 ≤ 10 := by
  have hIndex (i : Nat) (hi : i<3) : i<N :=
    Nat.lt_of_lt_of_le hi hN
  have hBit (i : Nat) : backCarry q N i ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-i) (Nat.sub_le N i)
  have hLow (i : Nat) (hi : i≤3) : carry q i ≤ 1 :=
    carry_bounded q N hq.2.2.1 i (Nat.le_trans hi hN)
  have hBack0 : backCarry q N 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hEq0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at hEq0
  obtain ⟨hQ0,hLow1⟩ := scalar_ten_head (q 0) (carry q 1)
    (hq.2.2.1 0 (hIndex 0 (by decide))) (hLow 1 (by decide)) hEq0
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0,hQ0] at hStep0
  have hBack1 : backCarry q N 1=1 :=
    scalar_terminal_nine (backCarry q N 1) (hBit 1) hStep0
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_growing_equation q N 1 hq (by decide)
    (hIndex 1 (by decide)) hGrow
  rw [hQ0,hLow1,hBack0,hBack1] at hEq1
  have hEq2 := fringe_growing_equation q N 2 hq (by decide)
    (hIndex 2 (by decide)) hGrow
  rw [hBack1] at hEq2
  have hColumn := column_equation q 2
  have hOutput := output_bounded q 2
  rcases h1 with hZero | hNine
  · rw [hZero] at hEq1
    have he : 10*carry q 2=q 1 := by
      simpa only [Nat.zero_add] using affine_second 0 (q 1) (carry q 2) hEq1
    obtain ⟨hQ1,hLow2⟩ := scalar_zero_second (q 1) (carry q 2)
      (backCarry q N 2) (hq.2.2.1 1 (hIndex 1 (by decide)))
      (hLow 2 (by decide)) (hBit 2) he hStep1
    rw [hQ1,hLow2] at hEq2
    rw [hLow2] at hColumn
    exact affine_zero_third (q 2) (carry q 3) (backCarry q N 2)
      (nextColumns q N 2) (output q 2) hEq2 hColumn (hBit 2) hOutput
  · rw [hNine] at hEq1
    have he : 9+10*carry q 2=q 1 :=
      affine_second 9 (q 1) (carry q 2) hEq1
    obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_nine_second (q 1) (carry q 2)
      (backCarry q N 2) (hq.2.2.1 1 (hIndex 1 (by decide)))
      (hLow 2 (by decide)) (hBit 2) he hStep1
    rw [hQ1,hLow2,hBack2] at hEq2
    rw [hLow2] at hColumn
    exact affine_nine_third (q 2) (carry q 3) (nextColumns q N 2)
      (output q 2) hEq2 hColumn hOutput

theorem numeric_ten_zero_nine_eleven_nongrowing
    (n t : Nat) (hn : 0<n) (ht : 1≤t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t-1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 3≤L)
    (hWord : columnSum l L 0=10 ∧
      (columnSum l L 1=0 ∨ columnSum l L 1=9) ∧ columnSum l L 2=11) :
    4≤L ∧ 4≤M ∧ carry (columnSum m M) M=0 ∧ M=L ∧
      nextWidth (columnSum m M) M=L ∧
      (∀ i, i<L → nextColumns (columnSum m M) M i=columnSum l L i) := by
  have _positiveSeed : 0<n := hn
  obtain ⟨h0,h1,h2⟩ := hWord
  have hlA : Admissible L (columnSum l L) :=
    NormalizationBridge.canonical_admissible (orbit n t) l L hl
  have hL4 : 4≤L := by
    by_cases hL3 : L=3
    · have hSym := hlA.2.2.2.1 0 (by omega)
      have hIndex : L-1-0=2 := by omega
      rw [hIndex] at hSym
      have hBad : (10 : Nat)=11 := h0.symm.trans (hSym.trans h2)
      exact False.elim ((by decide : (10 : Nat)≠11) hBad)
    · omega
  have hlNext : Canonical (orbit n ((t-1)+1)) l L := by
    rw [one_step_clock t ht]
    exact hl
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t-1) m l M L hm hlNext
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) m M hm
  have hM3 : 3≤M := input_width_three (columnSum m M) M L hWidth hL4
  have hOut0 := (hMap 0 (by omega)).trans h0
  have hOut1 : nextColumns (columnSum m M) M 1=0 ∨
      nextColumns (columnSum m M) M 1=9 := by
    rw [hMap 1 (by omega)]
    exact h1
  have hOut2 := (hMap 2 (by omega)).trans h2
  have hZero : carry (columnSum m M) M=0 := by
    by_cases h : carry (columnSum m M) M=0
    · exact h
    · have hBound := carry_bounded (columnSum m M) M hmA.2.2.1 M (Nat.le_refl M)
      have hGrow : carry (columnSum m M) M=1 :=
        bit_one (carry (columnSum m M) M) hBound h
      have hThird := growing_ten_zero_nine_third_le_ten
        (columnSum m M) M hmA hM3 hGrow hOut0 hOut1
      rw [hOut2] at hThird
      exact False.elim ((by decide : ¬ (11≤10)) hThird)
  have hML : M=L := by
    simpa only [nextWidth,hZero,if_pos] using hWidth
  have hM4 : 4≤M := by
    rw [hML]
    exact hL4
  exact ⟨hL4,hM4,hZero,hML,hWidth,hMap⟩

end P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound
