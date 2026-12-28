import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Necessary SAME canonical parents of G=[6,8,2,4,9].
The saved eleven-row projection is provenance only. No inverse, rank,
enumeration, model or occurrence assertion is imported or executed.
The supplied h/g witnesses and age-one boundary are retained.
One nongrowing case and ten growing cases are kept, with the final
reflected bit free in every growing case.
-/
namespace P196.Direct196Nongrowth.GSixEightTwoFourNineParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem fringe_fourth_low_zero (x c b : Nat)
    (hb : b≤1) (hc : c=x/10) (_hr : 0=(x+b)/10)
    (he : 9+10*c=2*x+b) :
    x=4 ∧ c=0 ∧ b=1 := by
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

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem previous_width_lower (q : Nat → Nat) (W V r : Nat)
    (hV : r + 1 ≤ V) (hw : nextWidth q W = V) : r ≤ W := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem scalar_bit_cases (b : Nat) (hb : b ≤ 1) :
    b = 0 ∨ b = 1 := by
  omega

private theorem g_short_width (K : Nat) (hK : 5 ≤ K) (hNot : ¬ 10 ≤ K) :
    K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 := by
  omega

private theorem g_width_ten (q : Nat → Nat) (K : Nat)
    (hq : Admissible K q) (hK : 5 ≤ K)
    (h0 : q 0 = 6) (h1 : q 1 = 8) (h2 : q 2 = 2)
    (h3 : q 3 = 4) (h4 : q 4 = 9) : 10 ≤ K := by
  by_cases hTen : 10 ≤ K
  · exact hTen
  · rcases g_short_width K hK hTen with rfl | rfl | rfl | rfl | rfl
    · have hs := hq.2.2.2.1 0 (by decide : 0 < 5)
      change q 0 = q 4 at hs
      rw [h0,h4] at hs
      exact False.elim ((by decide : ¬ (6 : Nat) = 9) hs)
    · have hs := hq.2.2.2.1 1 (by decide : 1 < 6)
      change q 1 = q 4 at hs
      rw [h1,h4] at hs
      exact False.elim ((by decide : ¬ (8 : Nat) = 9) hs)
    · have hs := hq.2.2.2.1 2 (by decide : 2 < 7)
      change q 2 = q 4 at hs
      rw [h2,h4] at hs
      exact False.elim ((by decide : ¬ (2 : Nat) = 9) hs)
    · have hs := hq.2.2.2.1 3 (by decide : 3 < 8)
      change q 3 = q 4 at hs
      rw [h3,h4] at hs
      exact False.elim ((by decide : ¬ (4 : Nat) = 9) hs)
    · have he := hq.2.2.2.2 4 (by decide : 4 < 9) (by decide : 4 = 9-1-4)
      rw [h4] at he
      exact False.elim ((by decide : ¬ (9 : Nat) % 2 = 0) he)

private theorem ng_even_column (y x c b : Nat)
    (hEven : y % 2 = 0) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : y + 10*c = 2*x + b) :
    x = y/2 ∧ c = 0 ∧ b = 0 := by
  rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem growing_six_outer (x c b : Nat)
    (hcBit : c ≤ 1) (hb : b ≤ 1)
    (hr : 1 = (x+b)/10) (he : 6+10*c=x+1) :
    x=15 ∧ c=1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;> omega

private theorem eight_after_fifteen (x c b z : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+1)/10) (hr : b=(x+z)/10)
    (he : 8+10*(c+1)=x+15+1+b) :
    (x=2 ∧ c=0 ∧ b=0) ∨ (x=11 ∧ c=1 ∧ b=1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem two_after_eight (x c b z p : Nat)
    (hx : x ≤ 18) (hcBit : c ≤ 1) (hp : p ≤ 1)
    (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+p)/10) (hr : b=(x+z)/10)
    (he : 2+10*(c+p)=x+(2+9*p)+p+b) :
    (x=0 ∧ c=0 ∧ b=0) ∨
      (p=1 ∧ x=9 ∧ c=1 ∧ b=1 ∧ z=1) := by
  rcases scalar_bit_cases p hp with rfl | rfl <;>
    rcases scalar_bit_cases c hcBit with rfl | rfl <;>
      rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem four_after_zero (x c b z : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=x/10) (hr : b=(x+z)/10)
    (he : 4+10*c=x+b) :
    (x=4 ∧ c=0 ∧ b=0) ∨ (x=13 ∧ c=1 ∧ b=1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega

private theorem four_after_nine (x c z : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+1)/10) (hr : 1=(x+z)/10)
    (he : 4+10*(c+1)=x+9+1+1) : x=13 ∧ c=1 := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;> omega

private theorem nine_after_four_or_thirteen (x c b z p : Nat)
    (_hx : x ≤ 18) (hcBit : c ≤ 1) (_hp : p ≤ 1)
    (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c=(x+p)/10) (hr : b=(x+z)/10)
    (he : 9+10*(c+p)=x+(4+9*p)+p+b) :
    (x=5 ∧ c=0 ∧ b=0) ∨ (x=14 ∧ c=1 ∧ b=1) := by
  rcases scalar_bit_cases c hcBit with rfl | rfl <;>
    rcases scalar_bit_cases b hb with rfl | rfl <;> omega


private theorem nongrowing_g_prefix_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hZero : carry q N=0)
    (h0 : nextColumns q N 0=6) (h1 : nextColumns q N 1=8)
    (h2 : nextColumns q N 2=2) (h3 : nextColumns q N 3=4)
    (h4 : nextColumns q N 4=9) :
    q 0=3 ∧ q 1=4 ∧ q 2=1 ∧ q 3=2 ∧ q 4=4 ∧
      carry q 1=0 ∧ carry q 2=0 ∧ carry q 3=0 ∧ carry q 4=0 ∧ carry q 5=0 ∧
      backCarry q N 1=0 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 ∧
      backCarry q N 4=0 ∧ backCarry q N 5=1 := by
  obtain ⟨hOne,hTwo,hThree,hFour⟩ := f_rooms N hN
  have hLowZero : carry q 0=0 := rfl
  have hBackZero : backCarry q N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  obtain ⟨hCOne,hBZero⟩ := fringe_carry_equations q N 0 hq hq.1
  simp only [hLowZero,Nat.add_zero] at hCOne
  simp only [hBackZero] at hBZero
  have he0 := fringe_nongrowing_equation q N 0 hq hq.1 hZero
  simp only [h0,hLowZero,hBackZero,Nat.add_zero] at he0
  obtain ⟨hQZero,hLowOne,hBackOne⟩ :=
    ng_even_column 6 (q 0) (carry q 1) (backCarry q N 1)
      (by decide) (backCarry_bounded q N 1 hq.2.2.1) hCOne hBZero he0
  change q 0=3 at hQZero
  obtain ⟨hCTwo,hBOne⟩ := fringe_carry_equations q N 1 hq hOne
  simp only [hLowOne,Nat.add_zero] at hCTwo
  simp only [hBackOne] at hBOne
  have he1 := fringe_nongrowing_equation q N 1 hq hOne hZero
  simp only [h1,hLowOne,hBackOne,Nat.add_zero] at he1
  obtain ⟨hQOne,hLowTwo,hBackTwo⟩ :=
    ng_even_column 8 (q 1) (carry q 2) (backCarry q N 2)
      (by decide) (backCarry_bounded q N 2 hq.2.2.1) hCTwo hBOne he1
  change q 1=4 at hQOne
  obtain ⟨hCThree,hBTwo⟩ := fringe_carry_equations q N 2 hq hTwo
  simp only [hLowTwo,Nat.add_zero] at hCThree
  simp only [hBackTwo] at hBTwo
  have he2 := fringe_nongrowing_equation q N 2 hq hTwo hZero
  simp only [h2,hLowTwo,hBackTwo,Nat.add_zero] at he2
  obtain ⟨hQTwo,hLowThree,hBackThree⟩ :=
    ng_even_column 2 (q 2) (carry q 3) (backCarry q N 3)
      (by decide) (backCarry_bounded q N 3 hq.2.2.1) hCThree hBTwo he2
  change q 2=1 at hQTwo
  obtain ⟨hCFour,hBThree⟩ := fringe_carry_equations q N 3 hq hThree
  simp only [hLowThree,Nat.add_zero] at hCFour
  simp only [hBackThree] at hBThree
  have he3 := fringe_nongrowing_equation q N 3 hq hThree hZero
  simp only [h3,hLowThree,hBackThree,Nat.add_zero] at he3
  obtain ⟨hQThree,hLowFour,hBackFour⟩ :=
    ng_even_column 4 (q 3) (carry q 4) (backCarry q N 4)
      (by decide) (backCarry_bounded q N 4 hq.2.2.1) hCFour hBThree he3
  change q 3=2 at hQThree
  obtain ⟨hCFive,hBFour⟩ := fringe_carry_equations q N 4 hq hFour
  simp only [hLowFour,Nat.add_zero] at hCFive
  simp only [hBackFour] at hBFour
  have he4 := fringe_nongrowing_equation q N 4 hq hFour hZero
  simp only [h4,hLowFour,hBackFour,Nat.add_zero] at he4
  obtain ⟨hQFour,hLowFive,hBackFive⟩ :=
    fringe_fourth_low_zero (q 4) (carry q 5) (backCarry q N 5)
      (backCarry_bounded q N 5 hq.2.2.1) hCFive hBFour he4
  exact ⟨hQZero,hQOne,hQTwo,hQThree,hQFour,
    hLowOne,hLowTwo,hLowThree,hLowFour,hLowFive,
    hBackOne,hBackTwo,hBackThree,hBackFour,hBackFive⟩


private theorem growing_g_prefix_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N=1)
    (h0 : nextColumns q N 0=6) (h1 : nextColumns q N 1=8)
    (h2 : nextColumns q N 2=2) (h3 : nextColumns q N 3=4)
    (h4 : nextColumns q N 4=9) :
    q 0=15 ∧ carry q 1=1 ∧ ((q 1=2 ∧ carry q 2=0 ∧ backCarry q N 1=0 ∧
        q 2=0 ∧ carry q 3=0 ∧ backCarry q N 2=0 ∧ ((q 3=4 ∧ carry q 4=0 ∧ backCarry q N 3=0) ∨
       (q 3=13 ∧ carry q 4=1 ∧ backCarry q N 3=1))) ∨
      (q 1=11 ∧ carry q 2=1 ∧ backCarry q N 1=1 ∧
        q 2=0 ∧ carry q 3=0 ∧ backCarry q N 2=0 ∧ ((q 3=4 ∧ carry q 4=0 ∧ backCarry q N 3=0) ∨
       (q 3=13 ∧ carry q 4=1 ∧ backCarry q N 3=1))) ∨
      (q 1=11 ∧ carry q 2=1 ∧ backCarry q N 1=1 ∧
        q 2=9 ∧ carry q 3=1 ∧ backCarry q N 2=1 ∧
        q 3=13 ∧ carry q 4=1 ∧ backCarry q N 3=1)) ∧ ((q 4=5 ∧ carry q 5=0 ∧ backCarry q N 4=0) ∨
       (q 4=14 ∧ carry q 5=1 ∧ backCarry q N 4=1)) := by
  obtain ⟨hOne,hTwo,hThree,hFour⟩ := f_rooms N hN
  have hBackZero : backCarry q N 0=1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hBZeroRec := (fringe_carry_equations q N 0 hq hq.1).2
  rw [hBackZero] at hBZeroRec
  have he0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at he0
  obtain ⟨hQZero,hLowOne⟩ := growing_six_outer
    (q 0) (carry q 1) (backCarry q N 1)
    (carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt hOne))
    (backCarry_bounded q N 1 hq.2.2.1) hBZeroRec he0
  have hLowTwoBit := carry_bounded q N hq.2.2.1 2 (Nat.le_of_lt hTwo)
  have hLowThreeBit := carry_bounded q N hq.2.2.1 3 (Nat.le_of_lt hThree)
  have hLowFourBit := carry_bounded q N hq.2.2.1 4 (Nat.le_of_lt hFour)
  have hLowFiveBit := carry_bounded q N hq.2.2.1 5 hN
  have hBackOneBit := backCarry_bounded q N 1 hq.2.2.1
  have hBackTwoBit := backCarry_bounded q N 2 hq.2.2.1
  have hBackThreeBit := backCarry_bounded q N 3 hq.2.2.1
  have hBackFourBit := backCarry_bounded q N 4 hq.2.2.1
  have hBackFiveBit := backCarry_bounded q N 5 hq.2.2.1
  obtain ⟨hCTwoRec,hBOneRec⟩ := fringe_carry_equations q N 1 hq hOne
  rw [hLowOne] at hCTwoRec
  have he1 := growing_balance q N 1 hq (by decide) hOne hGrow
  change nextColumns q N 1+10*(carry q 2+backCarry q N 0)=
    q 1+q 0+carry q 1+backCarry q N 1 at he1
  rw [h1,hQZero,hLowOne,hBackZero] at he1
  have hPhaseOne := eight_after_fifteen (q 1) (carry q 2)
    (backCarry q N 1) (backCarry q N 2)
    (hq.2.2.1 1 hOne) hLowTwoBit hBackOneBit hBackTwoBit hCTwoRec hBOneRec he1
  have hPreviousOne : q 1=2+9*carry q 2 := by
    rcases hPhaseOne with ⟨hx,hc,_hb⟩ | ⟨hx,hc,_hb⟩
    · simpa only [hc] using hx
    · simpa only [hc] using hx
  have hBackOneEq : backCarry q N 1=carry q 2 := by
    rcases hPhaseOne with ⟨_hx,hc,hb⟩ | ⟨_hx,hc,hb⟩
    · exact hb.trans hc.symm
    · exact hb.trans hc.symm
  obtain ⟨hCThreeRec,hBTwoRec⟩ := fringe_carry_equations q N 2 hq hTwo
  have he2 := growing_balance q N 2 hq (by decide) hTwo hGrow
  change nextColumns q N 2+10*(carry q 3+backCarry q N 1)=
    q 2+q 1+carry q 2+backCarry q N 2 at he2
  rw [h2,hPreviousOne,hBackOneEq] at he2
  have hPhaseTwo := two_after_eight (q 2) (carry q 3)
    (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (hq.2.2.1 2 hTwo) hLowThreeBit hLowTwoBit hBackTwoBit hBackThreeBit
    hCThreeRec hBTwoRec he2
  obtain ⟨hCFourRec,hBThreeRec⟩ := fringe_carry_equations q N 3 hq hThree
  have he3 := growing_balance q N 3 hq (by decide) hThree hGrow
  change nextColumns q N 3+10*(carry q 4+backCarry q N 2)=
    q 3+q 2+carry q 3+backCarry q N 3 at he3
  have hMiddle : ((q 1=2 ∧ carry q 2=0 ∧ backCarry q N 1=0 ∧
        q 2=0 ∧ carry q 3=0 ∧ backCarry q N 2=0 ∧ ((q 3=4 ∧ carry q 4=0 ∧ backCarry q N 3=0) ∨
       (q 3=13 ∧ carry q 4=1 ∧ backCarry q N 3=1))) ∨
      (q 1=11 ∧ carry q 2=1 ∧ backCarry q N 1=1 ∧
        q 2=0 ∧ carry q 3=0 ∧ backCarry q N 2=0 ∧ ((q 3=4 ∧ carry q 4=0 ∧ backCarry q N 3=0) ∨
       (q 3=13 ∧ carry q 4=1 ∧ backCarry q N 3=1))) ∨
      (q 1=11 ∧ carry q 2=1 ∧ backCarry q N 1=1 ∧
        q 2=9 ∧ carry q 3=1 ∧ backCarry q N 2=1 ∧
        q 3=13 ∧ carry q 4=1 ∧ backCarry q N 3=1)) ∧ ((q 3=4 ∧ carry q 4=0 ∧ backCarry q N 3=0) ∨
       (q 3=13 ∧ carry q 4=1 ∧ backCarry q N 3=1)) := by
    rcases hPhaseTwo with ⟨hQTwo,hLowThree,hBackTwo⟩ |
      ⟨hLowTwo,hQTwo,hLowThree,hBackTwo,hBackThree⟩
    · rw [h3,hQTwo,hLowThree,hBackTwo] at he3
      have hFourth := four_after_zero (q 3) (carry q 4)
        (backCarry q N 3) (backCarry q N 4)
        (hq.2.2.1 3 hThree) hLowFourBit hBackThreeBit hBackFourBit
        (by simpa only [hLowThree,Nat.add_zero] using hCFourRec)
        hBThreeRec (by simpa only [Nat.add_zero] using he3)
      refine ⟨?_,hFourth⟩
      rcases hPhaseOne with ⟨hQOne,hLowTwo,hBackOne⟩ |
        ⟨hQOne,hLowTwo,hBackOne⟩
      · exact Or.inl ⟨hQOne,hLowTwo,hBackOne,hQTwo,hLowThree,hBackTwo,hFourth⟩
      · exact Or.inr (Or.inl ⟨hQOne,hLowTwo,hBackOne,hQTwo,hLowThree,hBackTwo,hFourth⟩)
    · rw [h3,hQTwo,hLowThree,hBackTwo,hBackThree] at he3
      obtain ⟨hQThree,hLowFour⟩ := four_after_nine (q 3) (carry q 4)
        (backCarry q N 4) (hq.2.2.1 3 hThree) hLowFourBit hBackFourBit
        (by simpa only [hLowThree] using hCFourRec)
        (by simpa only [hBackThree] using hBThreeRec) he3
      have hQOne : q 1=11 := by simpa only [hLowTwo] using hPreviousOne
      have hBackOne : backCarry q N 1=1 := hBackOneEq.trans hLowTwo
      exact ⟨Or.inr (Or.inr ⟨hQOne,hLowTwo,hBackOne,hQTwo,hLowThree,hBackTwo,
        hQThree,hLowFour,hBackThree⟩),Or.inr ⟨hQThree,hLowFour,hBackThree⟩⟩
  have hPreviousThree : q 3=4+9*carry q 4 := by
    rcases hMiddle.2 with ⟨hx,hc,_hb⟩ | ⟨hx,hc,_hb⟩
    · simpa only [hc] using hx
    · simpa only [hc] using hx
  have hBackThreeEq : backCarry q N 3=carry q 4 := by
    rcases hMiddle.2 with ⟨_hx,hc,hb⟩ | ⟨_hx,hc,hb⟩
    · exact hb.trans hc.symm
    · exact hb.trans hc.symm
  obtain ⟨hCFiveRec,hBFourRec⟩ := fringe_carry_equations q N 4 hq hFour
  have he4 := growing_balance q N 4 hq (by decide) hFour hGrow
  change nextColumns q N 4+10*(carry q 5+backCarry q N 3)=
    q 4+q 3+carry q 4+backCarry q N 4 at he4
  rw [h4,hPreviousThree,hBackThreeEq] at he4
  have hFifth := nine_after_four_or_thirteen (q 4) (carry q 5)
    (backCarry q N 4) (backCarry q N 5) (carry q 4)
    (hq.2.2.1 4 hFour) hLowFiveBit hLowFourBit hBackFourBit hBackFiveBit
    hCFiveRec hBFourRec he4
  exact ⟨hQZero,hLowOne,hMiddle.1,hFifth⟩

theorem g_six_eight_two_four_nine_parents
    (n t : Nat) (hn : 0<n) (ht : 1≤t)
    (h g : Nat→Nat) (J K : Nat)
    (hh : Canonical (orbit n (t-1)) h J)
    (hg : Canonical (orbit n t) g K) (hK : 5≤K)
    (hWord : columnSum g K 0=6 ∧ columnSum g K 1=8 ∧
      columnSum g K 2=2 ∧ columnSum g K 3=4 ∧ columnSum g K 4=9) :
    10≤K ∧ 9≤J ∧ nextWidth (columnSum h J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum h J) J i=columnSum g K i) ∧
      backCarry (columnSum h J) J 5≤1 ∧
      ((carry (columnSum h J) J=0 ∧ J=K ∧ (columnSum h J) 0=3 ∧ (columnSum h J) 1=4 ∧ (columnSum h J) 2=1 ∧ (columnSum h J) 3=2 ∧ (columnSum h J) 4=4 ∧
      carry (columnSum h J) 1=0 ∧ carry (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ carry (columnSum h J) 4=0 ∧ carry (columnSum h J) 5=0 ∧
      backCarry (columnSum h J) J 1=0 ∧ backCarry (columnSum h J) J 2=0 ∧ backCarry (columnSum h J) J 3=0 ∧
      backCarry (columnSum h J) J 4=0 ∧ backCarry (columnSum h J) J 5=1) ∨
       (carry (columnSum h J) J=1 ∧ K=J+1 ∧ (columnSum h J) 0=15 ∧ carry (columnSum h J) 1=1 ∧ (((columnSum h J) 1=2 ∧ carry (columnSum h J) 2=0 ∧ backCarry (columnSum h J) J 1=0 ∧
        (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ backCarry (columnSum h J) J 2=0 ∧ (((columnSum h J) 3=4 ∧ carry (columnSum h J) 4=0 ∧ backCarry (columnSum h J) J 3=0) ∨
       ((columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1))) ∨
      ((columnSum h J) 1=11 ∧ carry (columnSum h J) 2=1 ∧ backCarry (columnSum h J) J 1=1 ∧
        (columnSum h J) 2=0 ∧ carry (columnSum h J) 3=0 ∧ backCarry (columnSum h J) J 2=0 ∧ (((columnSum h J) 3=4 ∧ carry (columnSum h J) 4=0 ∧ backCarry (columnSum h J) J 3=0) ∨
       ((columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1))) ∨
      ((columnSum h J) 1=11 ∧ carry (columnSum h J) 2=1 ∧ backCarry (columnSum h J) J 1=1 ∧
        (columnSum h J) 2=9 ∧ carry (columnSum h J) 3=1 ∧ backCarry (columnSum h J) J 2=1 ∧
        (columnSum h J) 3=13 ∧ carry (columnSum h J) 4=1 ∧ backCarry (columnSum h J) J 3=1)) ∧ (((columnSum h J) 4=5 ∧ carry (columnSum h J) 5=0 ∧ backCarry (columnSum h J) J 4=0) ∨
       ((columnSum h J) 4=14 ∧ carry (columnSum h J) 5=1 ∧ backCarry (columnSum h J) J 4=1)))) := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨hGZero,hGOne,hGTwo,hGThree,hGFour⟩ := hWord
  have hgA : Admissible K (columnSum g K) :=
    NormalizationBridge.canonical_admissible (orbit n t) g K hg
  have hKTen := g_width_ten (columnSum g K) K hgA hK
    hGZero hGOne hGTwo hGThree hGFour
  have hgNext : Canonical (orbit n ((t-1)+1)) g K := by
    rw [f_clock t ht]
    exact hg
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t-1) h g J K hh hgNext
  have hJNine : 9≤J :=
    previous_width_lower (columnSum h J) J K 9 hKTen hWidth
  have hJFive : 5≤J := Nat.le_trans (by decide : 5≤9) hJNine
  have hhA : Admissible J (columnSum h J) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) h J hh
  have hOutZero := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0<5) hK)).trans hGZero
  have hOutOne := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1<5) hK)).trans hGOne
  have hOutTwo := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2<5) hK)).trans hGTwo
  have hOutThree := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3<5) hK)).trans hGThree
  have hOutFour := (hMap 4 (Nat.lt_of_lt_of_le (by decide : 4<5) hK)).trans hGFour
  refine ⟨hKTen,hJNine,hWidth,hMap,backCarry_bounded (columnSum h J) J 5 hhA.2.2.1,?_⟩
  by_cases hZero : carry (columnSum h J) J=0
  · have hSame : J=K := by
      simpa only [nextWidth,hZero,if_pos] using hWidth
    have hPorts := nongrowing_g_prefix_ports (columnSum h J) J hhA hJFive
      hZero hOutZero hOutOne hOutTwo hOutThree hOutFour
    exact Or.inl ⟨hZero,hSame,hPorts⟩
  · have hGrow : carry (columnSum h J) J=1 :=
      bit_one (carry (columnSum h J) J)
        (carry_bounded (columnSum h J) J hhA.2.2.1 J (Nat.le_refl J)) hZero
    have hNext : K=J+1 := hWidth.symm.trans (by
      simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false])
    have hPorts := growing_g_prefix_ports (columnSum h J) J hhA hJFive
      hGrow hOutZero hOutOne hOutTwo hOutThree hOutFour
    exact Or.inr ⟨hGrow,hNext,hPorts⟩

#print axioms g_six_eight_two_four_nine_parents
end P196.Direct196Nongrowth.GSixEightTwoFourNineParents
