import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Direct196Nongrowth.OThreeNongrowingPCuts

/-!
Exact supplied-witness predecessor restrictions for the three O words
[10,0,2,0,9], [10,0,2,0,17], and [10,0,2,0,18].
The raw phase proofs use only the actual carry and column equations.
The canonical age-four theorem excludes the nongrowing phase through the
three saved rank-two roots, preserving the distinct old and four-node trees.
No predecessor search, rank propagation, or native check was run here.
-/
namespace P196.Direct196Nongrowth.OThreeRemainingPParents
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalZeroGap SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem five_room (N : Nat) (hN : 5 ≤ N) :
    1 < N ∧ 2 < N ∧ 3 < N ∧ 4 < N := by
  omega

private theorem scalar_outer_ten (x c : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (he : 10 + 10*c = x+1) :
    x = 9 ∧ c = 0 := by
  have hBit : c=0 ∨ c=1 := by omega
  rcases hBit with rfl | rfl <;> omega

private theorem scalar_outer_back (b : Nat)
    (hb : b ≤ 1) (he : 10 = 9+b) : b = 1 := by
  omega

private theorem scalar_zero_digit (x c : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (he : 10*c = x) :
    (x=0 ∧ c=0) ∨ (x=10 ∧ c=1) := by
  have hBit : c=0 ∨ c=1 := by omega
  rcases hBit with rfl | rfl <;> omega

private theorem scalar_two_after_zero (x c b : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1)
    (hLow : c=x/10) (he : 2+10*(c+1)=x+b) : False := by
  have hBit : c=0 ∨ c=1 := by omega
  rcases hBit with rfl | rfl <;> omega

private theorem scalar_two_after_ten (x c b r : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1) (hr : r ≤ 1)
    (hLow : c=(x+1)/10) (hBack : 10*b=x+r)
    (he : 2+10*(c+1)=x+10+1+b) :
    x=10 ∧ c=1 ∧ b=1 ∧ r=0 := by
  have hBit : b=0 ∨ b=1 := by omega
  rcases hBit with rfl | rfl <;> omega

private theorem scalar_nine_from_zero (x c : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (he : 10*c=x+1) :
    x=9 ∧ c=1 := by
  have hBit : c=0 ∨ c=1 := by omega
  rcases hBit with rfl | rfl <;> omega

private theorem scalar_nine_back_zero (b : Nat)
    (hb : b ≤ 1) (he : 0=(9+b)/10) : b=0 := by
  omega

private theorem scalar_growing_tail (y x c r : Nat)
    (hy : y=9 ∨ y=17 ∨ y=18)
    (hx : x ≤ 18) (hc : c ≤ 1) (hr : r ≤ 1)
    (hLow : c=(x+1)/10) (hBack : 0=(x+r)/10)
    (he : y+10*c=x+9+1) :
    (y=9 ∧ x=9 ∧ c=1 ∧ r=0) ∨
    (y=17 ∧ x=7 ∧ c=0) ∨
    (y=18 ∧ x=8 ∧ c=0) := by
  rcases hy with rfl | rfl | rfl <;> omega

private theorem scalar_nongrowing_tail (y x c r : Nat)
    (hy : y=9 ∨ y=17 ∨ y=18)
    (hx : x ≤ 18) (hc : c ≤ 1) (hr : r ≤ 1)
    (hLow : c=x/10) (hBack : 0=(x+r)/10)
    (he : y+10*c=2*x+r) :
    (y=9 ∧ x=4 ∧ c=0 ∧ r=1) ∨
    (y=17 ∧ x=8 ∧ c=0 ∧ r=1) ∨
    (y=18 ∧ x=9 ∧ c=0 ∧ r=0) := by
  rcases hy with rfl | rfl | rfl <;> omega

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

private theorem fringe_nongrowing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) (hZero : carry q N = 0) :
    nextColumns q N i + 10*(carry q (i+1)+backCarry q N i) =
      2*q i+carry q i+backCarry q N (i+1) := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hZero

theorem o_three_growing_profile
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (hWord : nextColumns q N 0=10 ∧ nextColumns q N 1=0 ∧
      nextColumns q N 2=2 ∧ nextColumns q N 3=0 ∧
      (nextColumns q N 4=9 ∨ nextColumns q N 4=17 ∨ nextColumns q N 4=18)) :
    q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
    carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
    backCarry q N 1=1 ∧ backCarry q N 2=1 ∧
    backCarry q N 3=0 ∧ backCarry q N 4=0 ∧ backCarry q N 5≤1 ∧
    ((nextColumns q N 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q N 5=0) ∨
     (nextColumns q N 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
     (nextColumns q N 4=18 ∧ q 4=8 ∧ carry q 5=0)) := by
  rcases hWord with ⟨h0,h1,h2,h3,h4⟩
  have hRoom := five_room N hN
  have hC1 := carry_bounded q N hq.2.2.1 1 (Nat.le_trans (by decide) hN)
  have hC2 := carry_bounded q N hq.2.2.1 2 (Nat.le_trans (by decide) hN)
  have hC3 := carry_bounded q N hq.2.2.1 3 (Nat.le_trans (by decide) hN)
  have hC4 := carry_bounded q N hq.2.2.1 4 (Nat.le_trans (by decide) hN)
  have hC5 := carry_bounded q N hq.2.2.1 5 hN
  have hB1 := backCarry_bounded q N 1 hq.2.2.1
  have hB2 := backCarry_bounded q N 2 hq.2.2.1
  have hB3 := backCarry_bounded q N 3 hq.2.2.1
  have hB4 := backCarry_bounded q N 4 hq.2.2.1
  have hB5 := backCarry_bounded q N 5 hq.2.2.1
  have hFirst := scalar_outer_ten (q 0) (carry q 1)
    (hq.2.2.1 0 hq.1) hC1
    (by simpa only [h0] using next_column_overflow_outer q N hq.1 hGrow)
  have hZero1 := next_zero_overflow q N 1 hq.1 hGrow
    (Nat.lt_trans hRoom.1 (Nat.lt_succ_self N)) h1
  have hBackZero0 : backOutput q N 0=0 := by
    simpa only [Nat.sub_self] using hZero1.2.2.2
  have hBackTop : backCarry q N 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hBack1 : backCarry q N 1=1 :=
    scalar_outer_back (backCarry q N 1) hB1
      (by simpa only [hBackZero0,hBackTop,hFirst.1,Nat.zero_add,Nat.mul_one]
        using back_column_equation q N 0 hq.2.2.2.1 hq.1)
  have hQ1Cases := scalar_zero_digit (q 1) (carry q 2)
    (hq.2.2.1 1 hRoom.1) hC2
    (by simpa only [hZero1.2.2.1,hFirst.2,Nat.zero_add,Nat.add_zero]
      using column_equation q 1)
  have hCarry2 := fringe_carry_equations q N 2 hq hRoom.2.1
  have hEmission2 := fringe_growing_equation q N 2 hq (by decide) hRoom.2.1 hGrow
  have hQ1 : q 1=10 ∧ carry q 2=1 := by
    rcases hQ1Cases with hZero | hTen
    · exact False.elim (scalar_two_after_zero (q 2) (carry q 3) (backCarry q N 2)
        (hq.2.2.1 2 hRoom.2.1) hC3 hB2
        (by simpa only [hZero.2,Nat.add_zero] using hCarry2.1)
        (by simpa only [h2,hBack1,hZero.1,hZero.2,Nat.add_zero] using hEmission2))
    · exact hTen
  have hZero3 := next_zero_overflow q N 3 hq.1 hGrow
    (Nat.lt_trans hRoom.2.2.1 (Nat.lt_succ_self N)) h3
  have hBackZero2 : backOutput q N 2=0 := by
    simpa only using hZero3.2.2.2
  have hQ2 := scalar_two_after_ten (q 2) (carry q 3)
    (backCarry q N 2) (backCarry q N 3)
    (hq.2.2.1 2 hRoom.2.1) hC3 hB2 hB3
    (by simpa only [hQ1.2] using hCarry2.1)
    (by simpa only [hBackZero2,Nat.zero_add]
      using back_column_equation q N 2 hq.2.2.2.1 hRoom.2.1)
    (by simpa only [h2,hBack1,hQ1.1,hQ1.2] using hEmission2)
  have hQ3 := scalar_nine_from_zero (q 3) (carry q 4)
    (hq.2.2.1 3 hRoom.2.2.1) hC4
    (by simpa only [hZero3.2.2.1,hQ2.2.1,Nat.zero_add]
      using column_equation q 3)
  have hCarry3 := fringe_carry_equations q N 3 hq hRoom.2.2.1
  have hBack4 : backCarry q N 4=0 :=
    scalar_nine_back_zero (backCarry q N 4) hB4
      (by simpa only [hQ2.2.2.2,hQ3.1] using hCarry3.2)
  have hCarry4 := fringe_carry_equations q N 4 hq hRoom.2.2.2
  have hTail := scalar_growing_tail (nextColumns q N 4) (q 4)
    (carry q 5) (backCarry q N 5) h4 (hq.2.2.1 4 hRoom.2.2.2) hC5 hB5
    (by simpa only [hQ3.2] using hCarry4.1)
    (by simpa only [hBack4] using hCarry4.2)
    (by simpa only [hQ2.2.2.2,hQ3.1,hQ3.2,hBack4,Nat.add_zero]
      using fringe_growing_equation q N 4 hq (by decide) hRoom.2.2.2 hGrow)
  exact ⟨hFirst.1,hQ1.1,hQ2.1,hQ3.1,hFirst.2,hQ1.2,hQ2.2.1,hQ3.2,
    hBack1,hQ2.2.2.1,hQ2.2.2.2,hBack4,hB5,hTail⟩

theorem o_three_nongrowing_profile
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hZero : carry q N = 0)
    (hWord : nextColumns q N 0=10 ∧ nextColumns q N 1=0 ∧
      nextColumns q N 2=2 ∧ nextColumns q N 3=0 ∧
      (nextColumns q N 4=9 ∨ nextColumns q N 4=17 ∨ nextColumns q N 4=18)) :
    q 0=5 ∧ q 1=0 ∧ q 2=1 ∧ q 3=0 ∧
    carry q 1=0 ∧ carry q 2=0 ∧ carry q 3=0 ∧ carry q 4=0 ∧
    backCarry q N 1=0 ∧ backCarry q N 2=0 ∧
    backCarry q N 3=0 ∧ backCarry q N 4=0 ∧
    ((nextColumns q N 4=9 ∧ q 4=4 ∧ carry q 5=0 ∧ backCarry q N 5=1) ∨
     (nextColumns q N 4=17 ∧ q 4=8 ∧ carry q 5=0 ∧ backCarry q N 5=1) ∨
     (nextColumns q N 4=18 ∧ q 4=9 ∧ carry q 5=0 ∧ backCarry q N 5=0)) := by
  rcases hWord with ⟨h0,h1,h2,h3,h4⟩
  have hRoom := five_room N hN
  have hQ0 := DecimalPrefixObstruction.even_no_overflow_inverse q N 0 5 hq hq.1
    hZero rfl (by simpa only [Nat.sub_zero] using hZero) h0
  have hQ1 := DecimalPrefixObstruction.even_no_overflow_inverse q N 1 0 hq hRoom.1
    hZero hQ0.2.1 (by simpa only [Nat.sub_zero] using hQ0.2.2) h1
  have hQ2 := DecimalPrefixObstruction.even_no_overflow_inverse q N 2 1 hq hRoom.2.1
    hZero hQ1.2.1 (by simpa only [Nat.sub_sub] using hQ1.2.2) h2
  have hQ3 := DecimalPrefixObstruction.even_no_overflow_inverse q N 3 0 hq hRoom.2.2.1
    hZero hQ2.2.1 (by simpa only [Nat.sub_sub] using hQ2.2.2) h3
  have hBack1 : backCarry q N 1=0 := by
    simpa only [backCarry,Nat.sub_zero] using hQ0.2.2
  have hBack2 : backCarry q N 2=0 := by
    simpa only [backCarry,Nat.sub_sub] using hQ1.2.2
  have hBack3 : backCarry q N 3=0 := by
    simpa only [backCarry,Nat.sub_sub] using hQ2.2.2
  have hBack4 : backCarry q N 4=0 := by
    simpa only [backCarry,Nat.sub_sub] using hQ3.2.2
  have hCarry4 := fringe_carry_equations q N 4 hq hRoom.2.2.2
  have hTail := scalar_nongrowing_tail (nextColumns q N 4) (q 4)
    (carry q 5) (backCarry q N 5) h4 (hq.2.2.1 4 hRoom.2.2.2)
    (carry_bounded q N hq.2.2.1 5 hN) (backCarry_bounded q N 5 hq.2.2.1)
    (by simpa only [hQ3.2.1,Nat.add_zero] using hCarry4.1)
    (by simpa only [hBack4] using hCarry4.2)
    (by simpa only [hQ3.2.1,hBack4,Nat.add_zero]
      using fringe_nongrowing_equation q N 4 hq hRoom.2.2.2 hZero)
  exact ⟨hQ0.1,hQ1.1,hQ2.1,hQ3.1,hQ0.2.1,hQ1.2.1,hQ2.2.1,hQ3.2.1,
    hBack1,hBack2,hBack3,hBack4,hTail⟩

private theorem tail_distinct (y : Nat) (hy : y=9 ∨ y=17 ∨ y=18) :
    y≠10 ∧ y≠0 ∧ y≠2 := by
  omega

private theorem small_output_width (L : Nat) (hL : 5 ≤ L) (hNine : ¬ 9 ≤ L) :
    L=5 ∨ L=6 ∨ L=7 ∨ L=8 := by
  omega

private theorem o_width_nine (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (hWord : q 0=10 ∧ q 1=0 ∧ q 2=2 ∧ q 3=0 ∧
      (q 4=9 ∨ q 4=17 ∨ q 4=18)) : 9 ≤ L := by
  rcases hWord with ⟨h0,h1,h2,h3,h4⟩
  have hTail := tail_distinct (q 4) h4
  by_cases hNine : 9 ≤ L
  · exact hNine
  · rcases small_output_width L hL hNine with rfl | rfl | rfl | rfl
    · have hSym := hq.2.2.2.1 0 (by decide)
      exact False.elim (hTail.1 (hSym.symm.trans h0))
    · have hSym := hq.2.2.2.1 1 (by decide)
      exact False.elim (hTail.2.1 (hSym.symm.trans h1))
    · have hSym := hq.2.2.2.1 2 (by decide)
      exact False.elim (hTail.2.2 (hSym.symm.trans h2))
    · have hSym := hq.2.2.2.1 3 (by decide)
      exact False.elim (hTail.2.1 (hSym.symm.trans h3))

private theorem input_width_eight (P O c : Nat) (hO : 9 ≤ O)
    (hWidth : (if c=0 then P else P+1)=O) : 8 ≤ P := by
  split at hWidth <;> omega

private theorem age_four_clock (t : Nat) (ht : 4 ≤ t) :
    (t-1)+1=t ∧ 3 ≤ t-1 := by
  omega

private theorem canonical_next_map
    (n s : Nat) (b d : Nat → Nat) (K L : Nat)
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

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

theorem o_three_remaining_p_parents
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (p o : Nat → Nat) (P O : Nat)
    (hp : Canonical (orbit n (t-1)) p P)
    (ho : Canonical (orbit n t) o O) (hO : 5 ≤ O)
    (hWord : columnSum o O 0=10 ∧ columnSum o O 1=0 ∧
      columnSum o O 2=2 ∧ columnSum o O 3=0 ∧
      (columnSum o O 4=9 ∨ columnSum o O 4=17 ∨ columnSum o O 4=18)) :
    let q := columnSum p P
    let u := columnSum o O
    9 ≤ O ∧ 8 ≤ P ∧ carry q P=1 ∧ O=P+1 ∧ nextWidth q P=O ∧
    (∀ i, i<O → nextColumns q P i=u i) ∧
    q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
    carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
    backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
    backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
    ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
     (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
     (u 4=18 ∧ q 4=8 ∧ carry q 5=0)) := by
  let q := columnSum p P
  let u := columnSum o O
  change 9 ≤ O ∧ 8 ≤ P ∧ carry q P=1 ∧ O=P+1 ∧ nextWidth q P=O ∧
    (∀ i, i<O → nextColumns q P i=u i) ∧
    q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
    carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
    backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
    backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
    ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
     (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
     (u 4=18 ∧ q 4=8 ∧ carry q 5=0))
  have hq : Admissible P q := NormalizationBridge.canonical_admissible _ p P hp
  have hu : Admissible O u := NormalizationBridge.canonical_admissible _ o O ho
  have hONine := o_width_nine u O hu hO hWord
  have hClock := age_four_clock t ht
  have hMap := canonical_next_map n (t-1) p o P O hp
    (by simpa only [hClock.1] using ho)
  have hPEight : 8 ≤ P :=
    input_width_eight P O (carry q P) hONine
      (by simpa only [nextWidth] using hMap.1)
  have hPFive : 5 ≤ P := Nat.le_trans (by decide) hPEight
  have hRoom := five_room O hO
  have hRawWord :
      nextColumns q P 0=10 ∧ nextColumns q P 1=0 ∧
      nextColumns q P 2=2 ∧ nextColumns q P 3=0 ∧
      (nextColumns q P 4=9 ∨ nextColumns q P 4=17 ∨ nextColumns q P 4=18) := by
    simpa only [hMap.2 0 hu.1,hMap.2 1 hRoom.1,hMap.2 2 hRoom.2.1,
      hMap.2 3 hRoom.2.2.1,hMap.2 4 hRoom.2.2.2] using hWord
  have hGrow : carry q P=1 := by
    by_cases hZero : carry q P=0
    · have hNot :=
        P196.Direct196Nongrowth.OThreeNongrowingPCuts.numeric_after_three_no_p_five_zero_one
          n (t-1) hn hClock.2 p P hp hPFive
      change ¬ (wordPrefix q 5=[5,0,1,0,4] ∨
        wordPrefix q 5=[5,0,1,0,8] ∨ wordPrefix q 5=[5,0,1,0,9]) at hNot
      apply False.elim
      apply hNot
      rcases o_three_nongrowing_profile q P hq hPFive hZero hRawWord with
        ⟨hq0,hq1,hq2,hq3,_,_,_,_,_,_,_,_,hTail⟩
      rcases hTail with hNine | hSeventeen | hEighteen
      · left
        simp only [wordPrefix,segment,hq0,hq1,hq2,hq3,hNine.2.1]
      · right; left
        simp only [wordPrefix,segment,hq0,hq1,hq2,hq3,hSeventeen.2.1]
      · right; right
        simp only [wordPrefix,segment,hq0,hq1,hq2,hq3,hEighteen.2.1]
    · exact bit_one (carry q P)
        (carry_bounded q P hq.2.2.1 P (Nat.le_refl P)) hZero
  have hWidth : O=P+1 := by
    simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hMap.1.symm
  refine ⟨hONine,hPEight,hGrow,hWidth,hMap.1,hMap.2,?_⟩
  simpa only [hMap.2 4 hRoom.2.2.2] using
    o_three_growing_profile q P hq hPFive hGrow hRawWord

end P196.Direct196Nongrowth.OThreeRemainingPParents
