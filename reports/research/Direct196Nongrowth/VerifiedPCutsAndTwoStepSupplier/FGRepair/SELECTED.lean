import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Five F-prefixes force a nongrowing SAME G predecessor.
Only canonical Foundation and its existing canonical-column transport provider
are imported. The saved eleven-row projection is provenance, not a proof input.
No prefix inverse, rank certificate, enumeration or occurrence claim is used.
Both supplied canonical witnesses are retained, including the age-one boundary.
The eleven alternatives are factored into correlated four/five/two groups.
-/

namespace P196.Direct196Nongrowth.FPrefixForcedNongrowing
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

private theorem fringe_nongrowing_equation (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) (hZero : carry q N=0) :
    nextColumns q N i+10*(carry q (i+1)+backCarry q N i) =
      2*q i+carry q i+backCarry q N (i+1) := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hZero

private theorem fringe_third_phase (x c s b : Nat)
    (hb : b≤1) (hc : c=x/10) (hr : s=(x+b)/10)
    (he : 4+10*(c+s)=2*x+b) :
    b=0 ∧ x=10*s+2 ∧ c=s := by
  omega

private theorem fringe_fourth_low_zero (x c b : Nat)
    (hb : b≤1) (hc : c=x/10) (_hr : 0=(x+b)/10)
    (he : 9+10*c=2*x+b) :
    x=4 ∧ c=0 ∧ b=1 := by
  omega

private theorem fringe_fourth_low_one (x c b : Nat)
    (hb : b≤1) (hc : c=(x+1)/10) (_hr : 0=(x+b)/10)
    (he : 9+10*c=2*x+1+b) :
    b=0 ∧ ((x=4 ∧ c=0) ∨ (x=9 ∧ c=1)) := by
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

private theorem f_rooms (N : Nat) (hN : 5 ≤ N) :
    1 < N ∧ 2 < N ∧ 3 < N ∧ 4 < N := by
  omega

private theorem f_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem f_short_width (L : Nat) (hL : 5 ≤ L) (hNot : ¬ 8 ≤ L) :
    L = 5 ∨ L = 6 ∨ L = 7 := by
  omega

private theorem f_tail_distinct (y : Nat)
    (hy : y = 18 ∨ y = 14 ∨ y = 9 ∨ y = 16) :
    y ≠ 12 ∧ y ≠ 4 := by
  omega

private theorem f_width_eight (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 12) (h2 : q 2 = 4) (h3 : q 3 = 9)
    (h4 : q 4 = 18 ∨ q 4 = 14 ∨ q 4 = 9 ∨ q 4 = 16) :
    8 ≤ L := by
  by_cases hEnough : 8 ≤ L
  · exact hEnough
  · have hTail := f_tail_distinct (q 4) h4
    rcases f_short_width L hL hEnough with rfl | rfl | rfl
    · have hs : q 0 = q 4 := ha.2.2.2.1 0 (by decide : 0 < 5)
      exact False.elim (hTail.1 (hs.symm.trans h0))
    · have hs : q 2 = q 3 := ha.2.2.2.1 2 (by decide : 2 < 6)
      exact False.elim ((by decide : ¬ (4 : Nat) = 9) (h2.symm.trans (hs.trans h3)))
    · have hs : q 2 = q 4 := ha.2.2.2.1 2 (by decide : 2 < 7)
      exact False.elim (hTail.2 (hs.symm.trans h2))

private theorem f_twelve_overflow_impossible (x c : Nat)
    (hc : c = x / 10) (he : 12 + 10 * c = x + 1) : False := by
  omega

private theorem f_twelve_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (h0 : nextColumns q N 0 = 12) :
    carry q N = 0 := by
  by_cases hZero : carry q N = 0
  · exact hZero
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    have hEq := next_column_overflow_outer q N hq.1 hGrow
    rw [h0] at hEq
    have hLow : carry q 1 = q 0 / 10 := rfl
    exact False.elim (f_twelve_overflow_impossible (q 0) (carry q 1) hLow hEq)

private theorem f_twelve_outer (x c b : Nat)
    (hb : b ≤ 1) (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 12 + 10 * c = 2 * x + b) :
    x = 6 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem f_second_phase (u x c b : Nat)
    (_hu : u = 7 ∨ u = 16) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : u + 10 * c = 2 * x + b) :
    c = 0 ∧ (u = 7 → x = 3 ∧ b = 1) ∧
      (u = 16 → x = 8 ∧ b = 0) := by
  omega

private theorem f_fifth_low_zero (y x c b : Nat)
    (hy : y = 18 ∨ y = 14 ∨ y = 9 ∨ y = 16) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : y + 10 * c = 2 * x + b) :
    (y = 18 ∧ x = 9 ∧ c = 0 ∧ b = 0) ∨
    (y = 14 ∧ x = 7 ∧ c = 0 ∧ b = 0) ∨
    (y = 9 ∧ x = 4 ∧ c = 0 ∧ b = 1) ∨
    (y = 16 ∧ x = 8 ∧ c = 0 ∧ b = 0) := by
  omega

private theorem f_fifth_low_one (y x c b : Nat)
    (hy : y = 18 ∨ y = 14 ∨ y = 9 ∨ y = 16) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10) (hr : 0 = (x + b) / 10)
    (he : y + 10 * c = 2 * x + 1 + b) :
    (y = 18 ∧ x = 8 ∧ c = 0 ∧ b = 1) ∨
    (y = 14 ∧ x = 6 ∧ c = 0 ∧ b = 1) ∨
    (y = 9 ∧ x = 4 ∧ c = 0 ∧ b = 0) ∨
    (y = 9 ∧ x = 9 ∧ c = 1 ∧ b = 0) ∨
    (y = 16 ∧ x = 7 ∧ c = 0 ∧ b = 1) := by
  have hBit : b = 0 ∨ b = 1 := by omega
  rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hBit with rfl | rfl <;> omega

private theorem f_fifth_back_one (x c b : Nat)
    (hb : b ≤ 1) (hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (he : 9 + 10 * (c + 1) = 2 * x + b) :
    (x = 9 ∧ c = 0 ∧ b = 1) ∨
    (x = 14 ∧ c = 1 ∧ b = 1) := by
  omega

private theorem f_prefix_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 12) (h2 : nextColumns q N 2 = 4)
    (h3 : nextColumns q N 3 = 9)
    (hFamily : ((nextColumns q N 1 = 7 ∧
       (nextColumns q N 4 = 18 ∨ nextColumns q N 4 = 14 ∨ nextColumns q N 4 = 9 ∨ nextColumns q N 4 = 16)) ∨
     (nextColumns q N 1 = 16 ∧ nextColumns q N 4 = 9))) :
    q 0 = 6 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 3 = 0 ∧
      ((nextColumns q N 1 = 7 ∧ q 1 = 3 ∧ q 2 = 12 ∧
        carry q 3 = 1 ∧ backCarry q N 2 = 1 ∧ backCarry q N 4 = 0 ∧
        ((q 3 = 4 ∧ carry q 4 = 0 ∧
          ((nextColumns q N 4 = 18 ∧ q 4 = 9 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 14 ∧ q 4 = 7 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 9 ∧ q 4 = 4 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 16 ∧ q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0))) ∨
         (q 3 = 9 ∧ carry q 4 = 1 ∧
          ((nextColumns q N 4 = 18 ∧ q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 14 ∧ q 4 = 6 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
           (nextColumns q N 4 = 9 ∧ q 4 = 4 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 0) ∨
           (nextColumns q N 4 = 16 ∧ q 4 = 7 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1))))) ∨
       (nextColumns q N 1 = 16 ∧ nextColumns q N 4 = 9 ∧ q 1 = 8 ∧ q 2 = 2 ∧ q 3 = 4 ∧
        carry q 3 = 0 ∧ carry q 4 = 0 ∧
        backCarry q N 2 = 0 ∧ backCarry q N 4 = 1 ∧
        ((q 4 = 9 ∧ carry q 5 = 0 ∧ backCarry q N 5 = 1) ∨
         (q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q N 5 = 1)))) := by
  obtain ⟨hOne,hTwo,hThree,hFour⟩ := f_rooms N hN
  have hLowZero : carry q 0 = 0 := rfl
  have hBackZero : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  obtain ⟨hCOne,hBZero⟩ := fringe_carry_equations q N 0 hq hq.1
  simp only [hLowZero,Nat.add_zero] at hCOne
  simp only [hBackZero] at hBZero
  have hEqZero := fringe_nongrowing_equation q N 0 hq hq.1 hZero
  simp only [h0,hLowZero,hBackZero,Nat.add_zero] at hEqZero
  obtain ⟨hQZero,hLowOne,hBackOne⟩ :=
    f_twelve_outer (q 0) (carry q 1) (backCarry q N 1)
      (backCarry_bounded q N 1 hq.2.2.1) hCOne hBZero hEqZero
  have hHead : nextColumns q N 1 = 7 ∨ nextColumns q N 1 = 16 :=
    hFamily.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨hCTwo,hBOne⟩ := fringe_carry_equations q N 1 hq hOne
  simp only [hLowOne,Nat.add_zero] at hCTwo
  simp only [hBackOne] at hBOne
  have hEqOne := fringe_nongrowing_equation q N 1 hq hOne hZero
  simp only [hLowOne,hBackOne,Nat.add_zero] at hEqOne
  obtain ⟨hLowTwo,hSeven,hSixteen⟩ :=
    f_second_phase (nextColumns q N 1) (q 1) (carry q 2)
      (backCarry q N 2) hHead (backCarry_bounded q N 2 hq.2.2.1)
      hCTwo hBOne hEqOne
  obtain ⟨hCThree,hBTwo⟩ := fringe_carry_equations q N 2 hq hTwo
  simp only [hLowTwo,Nat.add_zero] at hCThree
  have hEqTwo := fringe_nongrowing_equation q N 2 hq hTwo hZero
  simp only [h2,hLowTwo,Nat.add_zero] at hEqTwo
  obtain ⟨hBackThree,hQTwoForm,hLowThreeForm⟩ :=
    fringe_third_phase (q 2) (carry q 3) (backCarry q N 2)
      (backCarry q N 3) (backCarry_bounded q N 3 hq.2.2.1)
      hCThree hBTwo hEqTwo
  obtain ⟨hCFour,hBThree⟩ := fringe_carry_equations q N 3 hq hThree
  simp only [hBackThree] at hBThree
  have hEqThree := fringe_nongrowing_equation q N 3 hq hThree hZero
  simp only [h3,hBackThree,Nat.add_zero] at hEqThree
  have hBackFourBound := backCarry_bounded q N 4 hq.2.2.1
  obtain ⟨hCFive,hBFour⟩ := fringe_carry_equations q N 4 hq hFour
  have hEqFour := fringe_nongrowing_equation q N 4 hq hFour hZero
  have hBackFiveBound := backCarry_bounded q N 5 hq.2.2.1
  refine ⟨hQZero,hLowOne,hLowTwo,hBackOne,hBackThree,?_⟩
  rcases hFamily with ⟨hChildOne,hTail⟩ | ⟨hChildOne,hNine⟩
  · obtain ⟨hQOne,hBackTwo⟩ := hSeven hChildOne
    have hQTwo : q 2 = 12 := by
      simpa only [hBackTwo,Nat.mul_one] using hQTwoForm
    have hLowThree : carry q 3 = 1 := hLowThreeForm.trans hBackTwo
    simp only [hLowThree] at hCFour hEqThree
    obtain ⟨hBackFour,hLastPhases⟩ :=
      fringe_fourth_low_one (q 3) (carry q 4) (backCarry q N 4)
        hBackFourBound hCFour hBThree hEqThree
    refine Or.inl ⟨hChildOne,hQOne,hQTwo,hLowThree,hBackTwo,hBackFour,?_⟩
    rcases hLastPhases with ⟨hQThree,hLowFour⟩ | ⟨hQThree,hLowFour⟩
    · simp only [hLowFour,hBackFour,Nat.add_zero] at hCFive hBFour hEqFour
      have hFifth := f_fifth_low_zero (nextColumns q N 4) (q 4)
        (carry q 5) (backCarry q N 5) hTail hBackFiveBound hCFive hBFour hEqFour
      exact Or.inl ⟨hQThree,hLowFour,hFifth⟩
    · simp only [hLowFour,hBackFour,Nat.add_zero] at hCFive hBFour hEqFour
      have hFifth := f_fifth_low_one (nextColumns q N 4) (q 4)
        (carry q 5) (backCarry q N 5) hTail hBackFiveBound hCFive hBFour hEqFour
      exact Or.inr ⟨hQThree,hLowFour,hFifth⟩
  · obtain ⟨hQOne,hBackTwo⟩ := hSixteen hChildOne
    have hQTwo : q 2 = 2 := by
      simpa only [hBackTwo,Nat.mul_zero,Nat.zero_add] using hQTwoForm
    have hLowThree : carry q 3 = 0 := hLowThreeForm.trans hBackTwo
    simp only [hLowThree,Nat.add_zero] at hCFour hEqThree
    obtain ⟨hQThree,hLowFour,hBackFour⟩ :=
      fringe_fourth_low_zero (q 3) (carry q 4) (backCarry q N 4)
        hBackFourBound hCFour hBThree hEqThree
    simp only [hLowFour,hBackFour,Nat.add_zero] at hCFive hBFour
    simp only [hNine,hLowFour,hBackFour,Nat.add_zero] at hEqFour
    have hFifth := f_fifth_back_one (q 4) (carry q 5) (backCarry q N 5)
      hBackFiveBound hCFive hBFour hEqFour
    exact Or.inr ⟨hChildOne,hNine,hQOne,hQTwo,hQThree,hLowThree,
      hLowFour,hBackTwo,hBackFour,hFifth⟩

theorem f_prefix_forces_nongrowing_predecessor
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (g f : Nat → Nat) (K M : Nat)
    (hg : Canonical (orbit n (t - 1)) g K)
    (hf : Canonical (orbit n t) f M) (hM : 5 ≤ M)
    (hWord : columnSum f M 0 = 12 ∧ columnSum f M 2 = 4 ∧
      columnSum f M 3 = 9 ∧ ((columnSum f M 1 = 7 ∧
       (columnSum f M 4 = 18 ∨ columnSum f M 4 = 14 ∨ columnSum f M 4 = 9 ∨ columnSum f M 4 = 16)) ∨
     (columnSum f M 1 = 16 ∧ columnSum f M 4 = 9))) :
    8 ≤ K ∧ carry (columnSum g K) K = 0 ∧ K = M ∧
      (∀ i, i < M → nextColumns (columnSum g K) K i = columnSum f M i) ∧
      (columnSum g K) 0 = 6 ∧ carry (columnSum g K) 1 = 0 ∧ carry (columnSum g K) 2 = 0 ∧
      backCarry (columnSum g K) K 1 = 0 ∧ backCarry (columnSum g K) K 3 = 0 ∧
      ((columnSum f M 1 = 7 ∧ (columnSum g K) 1 = 3 ∧ (columnSum g K) 2 = 12 ∧
        carry (columnSum g K) 3 = 1 ∧ backCarry (columnSum g K) K 2 = 1 ∧ backCarry (columnSum g K) K 4 = 0 ∧
        (((columnSum g K) 3 = 4 ∧ carry (columnSum g K) 4 = 0 ∧
          ((columnSum f M 4 = 18 ∧ (columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 14 ∧ (columnSum g K) 4 = 7 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 4 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 16 ∧ (columnSum g K) 4 = 8 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0))) ∨
         ((columnSum g K) 3 = 9 ∧ carry (columnSum g K) 4 = 1 ∧
          ((columnSum f M 4 = 18 ∧ (columnSum g K) 4 = 8 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 14 ∧ (columnSum g K) 4 = 6 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 4 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 16 ∧ (columnSum g K) 4 = 7 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1))))) ∨
       (columnSum f M 1 = 16 ∧ columnSum f M 4 = 9 ∧ (columnSum g K) 1 = 8 ∧ (columnSum g K) 2 = 2 ∧ (columnSum g K) 3 = 4 ∧
        carry (columnSum g K) 3 = 0 ∧ carry (columnSum g K) 4 = 0 ∧
        backCarry (columnSum g K) K 2 = 0 ∧ backCarry (columnSum g K) K 4 = 1 ∧
        (((columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
         ((columnSum g K) 4 = 14 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 1)))) := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨hF0,hF2,hF3,hFamily⟩ := hWord
  have hTail : columnSum f M 4 = 18 ∨ columnSum f M 4 = 14 ∨
      columnSum f M 4 = 9 ∨ columnSum f M 4 = 16 :=
    hFamily.elim (fun h => h.2) (fun h => Or.inr (Or.inr (Or.inl h.2)))
  have hfA : Admissible M (columnSum f M) :=
    NormalizationBridge.canonical_admissible (orbit n t) f M hf
  have hM8 := f_width_eight (columnSum f M) M hfA hM hF0 hF2 hF3 hTail
  have hFNext : Canonical (orbit n ((t - 1) + 1)) f M := by
    rw [f_clock t ht]
    exact hf
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) g f K M hg hFNext
  have hgA : Admissible K (columnSum g K) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) g K hg
  have hZeroM : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 5) hM
  have hOneM : 1 < M := Nat.lt_of_lt_of_le (by decide : 1 < 5) hM
  have hTwoM : 2 < M := Nat.lt_of_lt_of_le (by decide : 2 < 5) hM
  have hThreeM : 3 < M := Nat.lt_of_lt_of_le (by decide : 3 < 5) hM
  have hFourM : 4 < M := Nat.lt_of_lt_of_le (by decide : 4 < 5) hM
  have hOut0 := (hMap 0 hZeroM).trans hF0
  have hZero := f_twelve_nongrowing (columnSum g K) K hgA hOut0
  have hKM : K = M := by
    simpa only [nextWidth,hZero,if_pos] using hWidth
  have hK8 : 8 ≤ K := hKM.symm ▸ hM8
  have hK5 : 5 ≤ K := Nat.le_trans (by decide : 5 ≤ 8) hK8
  have hOut2 := (hMap 2 hTwoM).trans hF2
  have hOut3 := (hMap 3 hThreeM).trans hF3
  have hOutFamily :
      ((nextColumns (columnSum g K) K 1 = 7 ∧
        (nextColumns (columnSum g K) K 4 = 18 ∨
         nextColumns (columnSum g K) K 4 = 14 ∨
         nextColumns (columnSum g K) K 4 = 9 ∨
         nextColumns (columnSum g K) K 4 = 16)) ∨
       (nextColumns (columnSum g K) K 1 = 16 ∧
        nextColumns (columnSum g K) K 4 = 9)) := by
    rw [hMap 1 hOneM,hMap 4 hFourM]
    exact hFamily
  have hPorts := f_prefix_ports (columnSum g K) K hgA hK5 hZero
    hOut0 hOut2 hOut3 hOutFamily
  rw [hMap 1 hOneM,hMap 4 hFourM] at hPorts
  exact ⟨hK8,hZero,hKM,hMap,hPorts⟩

end P196.Direct196Nongrowth.FPrefixForcedNongrowing
