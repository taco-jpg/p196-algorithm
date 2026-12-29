import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Six-column SAME-row necessary condition. All later columns remain arbitrary.
Verification and failed attempts are recorded separately in this checkpoint. -/
namespace P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents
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

private theorem fringe_nongrowing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) (hNG : carry q N = 0) :
    nextColumns q N i + 10 * (carry q (i + 1) + backCarry q N i) =
      2 * q i + carry q i + backCarry q N (i + 1) := by
  have hIndex : N - 1 - i = N - (i + 1) := by omega
  simpa only [backCarry, hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hNG


private theorem growing_nine_zero_contradiction (x y c d b : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_head : 9+10*c=x+1) (_back : 1=(x+b)/10)
    (_low : d=(y+c)/10) (_second : 10*(d+1)=y+x+c+b) : False := by omega

theorem nine_zero_output_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 2 ≤ N)
    (h0 : nextColumns q N 0=9) (h1 : nextColumns q N 1=0) :
    carry q N=0 := by
  have hTerminal := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
  by_cases hZero : carry q N=0
  · exact hZero
  · have hGrow : carry q N=1 := by omega
    have hHead := next_column_overflow_outer q N hq.1 hGrow
    rw [h0] at hHead
    have hBack0 : backCarry q N 0=1 := by
      simpa only [backCarry,Nat.sub_zero] using hGrow
    have hBack := (fringe_carry_equations q N 0 hq (by omega)).2
    rw [hBack0] at hBack
    have hLow := (fringe_carry_equations q N 1 hq (by omega)).1
    have hEq := next_column_overflow_interior q N 1 (by decide) (by omega)
      hq.2.2.2.1 hGrow
    have hIndex : N-1+1=N := by omega
    have hSecond : 10*(carry q 2+1)=q 1+q 0+carry q 1+backCarry q N 1 := by
      simpa only [h1,Nat.zero_add,Nat.sub_self,hIndex,hGrow,backCarry] using hEq
    exact False.elim (growing_nine_zero_contradiction (q 0) (q 1)
      (carry q 1) (carry q 2) (backCarry q N 1)
      (hq.2.2.1 0 (by omega))
      (carry_bounded q N hq.2.2.1 (N-1) (Nat.sub_le N 1))
      hHead hBack hLow hSecond)

private theorem scalar_nine_00 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=x/10) (_hr : 0=(x+b)/10)
    (_he : 9+10*a=2*x+b) : x=4 ∧ a=0 ∧ b=1 := by omega

private theorem scalar_zero_01 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=x/10) (_hr : 1=(x+b)/10)
    (_he : 10*(a+1)=2*x+b) : x=10 ∧ a=1 ∧ b=0 := by omega

private theorem scalar_nine_10 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=(x+1)/10) (_hr : 0=(x+b)/10)
    (_he : 9+10*a=2*x+1+b) : (x=4 ∧ a=0 ∧ b=0) ∨ (x=9 ∧ a=1 ∧ b=0) := by omega

private theorem scalar_ten_00 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=x/10) (_hr : 0=(x+b)/10)
    (_he : 10+10*a=2*x+b) : x=5 ∧ a=0 ∧ b=0 := by omega

private theorem scalar_ten_10 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=(x+1)/10) (_hr : 0=(x+b)/10)
    (_he : 10+10*a=2*x+1+b) : x=4 ∧ a=0 ∧ b=1 := by omega

private theorem scalar_four_00 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=x/10) (_hr : 0=(x+b)/10)
    (_he : 4+10*a=2*x+b) : x=2 ∧ a=0 ∧ b=0 := by omega

private theorem scalar_four_01 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=x/10) (_hr : 1=(x+b)/10)
    (_he : 4+10*(a+1)=2*x+b) : x=12 ∧ a=1 ∧ b=0 := by omega

private theorem scalar_zero_00 (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=x/10) (_hr : 0=(x+b)/10)
    (_he : 10*a=2*x+b) : x=0 ∧ a=0 ∧ b=0 := by omega

private theorem scalar_zero_10_impossible (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a=(x+1)/10) (_hr : 0=(x+b)/10)
    (_he : 10*a=2*x+1+b) : False := by omega

theorem nine_zero_nine_ten_four_zero_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 6 ≤ N)
    (hWord : nextColumns q N 0=9 ∧ nextColumns q N 1=0 ∧
      nextColumns q N 2=9 ∧ nextColumns q N 3=10 ∧
      nextColumns q N 4=4 ∧ nextColumns q N 5=0) :
    carry q N=0 ∧
      q 0=4 ∧ q 1=10 ∧ q 2=4 ∧ q 3=5 ∧ q 4=2 ∧ q 5=0 ∧
      carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      carry q 4=0 ∧ carry q 5=0 ∧ carry q 6=0 ∧
      backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 ∧
      backCarry q N 4=0 ∧ backCarry q N 5=0 ∧ backCarry q N 6=0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hWord
  have hNG := nine_zero_output_nongrowing q N hq (by omega) h0 h1
  have hIndex (i : Nat) (hi : i<6) : i<N := Nat.lt_of_lt_of_le hi hN
  have hBit (i : Nat) : backCarry q N i ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-i) (Nat.sub_le N i)
  have hLow0 : carry q 0=0 := rfl
  have hBack0 : backCarry q N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hNG
  obtain ⟨hL0,hB0⟩ := fringe_carry_equations q N 0 hq (hIndex 0 (by decide))
  have hE0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hNG
  obtain ⟨hL1,hB1⟩ := fringe_carry_equations q N 1 hq (hIndex 1 (by decide))
  have hE1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hNG
  obtain ⟨hL2,hB2⟩ := fringe_carry_equations q N 2 hq (hIndex 2 (by decide))
  have hE2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hNG
  obtain ⟨hL3,hB3⟩ := fringe_carry_equations q N 3 hq (hIndex 3 (by decide))
  have hE3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hNG
  obtain ⟨hL4,hB4⟩ := fringe_carry_equations q N 4 hq (hIndex 4 (by decide))
  have hE4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hNG
  obtain ⟨hL5,hB5⟩ := fringe_carry_equations q N 5 hq (hIndex 5 (by decide))
  have hE5 := fringe_nongrowing_equation q N 5 hq (hIndex 5 (by decide)) hNG
  obtain ⟨hQ0,hLow1,hBack1⟩ := scalar_nine_00
    (q 0) (carry q 1) (backCarry q N 1) (hBit 1)
    (by simpa only [hLow0,Nat.add_zero] using hL0)
    (by simpa only [hBack0] using hB0)
    (by simpa only [h0,hLow0,hBack0,Nat.add_zero,Nat.zero_add] using hE0)
  obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_zero_01
    (q 1) (carry q 2) (backCarry q N 2) (hBit 2)
    (by simpa only [hLow1,Nat.add_zero] using hL1)
    (by simpa only [hBack1] using hB1)
    (by simpa only [h1,hLow1,hBack1,Nat.add_zero,Nat.zero_add] using hE1)
  have hSplit := scalar_nine_10 (q 2) (carry q 3) (backCarry q N 3) (hBit 3)
    (by simpa only [hLow2] using hL2)
    (by simpa only [hBack2] using hB2)
    (by simpa only [h2,hLow2,hBack2,Nat.add_zero] using hE2)
  rcases hSplit with ⟨hQ2,hLow3,hBack3⟩ | ⟨_hQ2,hLow3,hBack3⟩
  ·
    obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_ten_00
      (q 3) (carry q 4) (backCarry q N 4) (hBit 4)
      (by simpa only [hLow3,Nat.add_zero] using hL3)
      (by simpa only [hBack3] using hB3)
      (by simpa only [h3,hLow3,hBack3,Nat.add_zero,Nat.zero_add] using hE3)
    obtain ⟨hQ4,hLow5,hBack5⟩ := scalar_four_00
      (q 4) (carry q 5) (backCarry q N 5) (hBit 5)
      (by simpa only [hLow4,Nat.add_zero] using hL4)
      (by simpa only [hBack4] using hB4)
      (by simpa only [h4,hLow4,hBack4,Nat.add_zero,Nat.zero_add] using hE4)
    obtain ⟨hQ5,hLow6,hBack6⟩ := scalar_zero_00
      (q 5) (carry q 6) (backCarry q N 6) (hBit 6)
      (by simpa only [hLow5,Nat.add_zero] using hL5)
      (by simpa only [hBack5] using hB5)
      (by simpa only [h5,hLow5,hBack5,Nat.add_zero,Nat.zero_add] using hE5)
    exact ⟨hNG,hQ0,hQ1,hQ2,hQ3,hQ4,hQ5,hLow1,hLow2,hLow3,hLow4,hLow5,hLow6,
      hBack1,hBack2,hBack3,hBack4,hBack5,hBack6⟩
  ·
    obtain ⟨_hQ3,hLow4,hBack4⟩ := scalar_ten_10
      (q 3) (carry q 4) (backCarry q N 4) (hBit 4)
      (by simpa only [hLow3,Nat.add_zero] using hL3)
      (by simpa only [hBack3] using hB3)
      (by simpa only [h3,hLow3,hBack3,Nat.add_zero,Nat.zero_add] using hE3)
    obtain ⟨_hQ4,hLow5,hBack5⟩ := scalar_four_01
      (q 4) (carry q 5) (backCarry q N 5) (hBit 5)
      (by simpa only [hLow4,Nat.add_zero] using hL4)
      (by simpa only [hBack4] using hB4)
      (by simpa only [h4,hLow4,hBack4,Nat.add_zero,Nat.zero_add] using hE4)
    exact False.elim (scalar_zero_10_impossible (q 5) (carry q 6)
      (backCarry q N 6) (hBit 6)
      (by simpa only [hLow5] using hL5)
      (by simpa only [hBack5] using hB5)
      (by simpa only [h5,hLow5,hBack5,Nat.add_zero,Nat.zero_add] using hE5))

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

private theorem six_prefix_min_width (q : Nat → Nat) (R : Nat)
    (hq : Admissible R q) (hR : 6 ≤ R)
    (hWord : q 0=9 ∧ q 1=0 ∧ q 2=9 ∧ q 3=10 ∧ q 4=4 ∧ q 5=0) : 11 ≤ R := by
  obtain ⟨h0,_h1,h2,h3,h4,h5⟩ := hWord
  by_contra hBad
  have hCases : R=6 ∨ R=7 ∨ R=8 ∨ R=9 ∨ R=10 := by omega
  rcases hCases with h6 | h7 | h8 | h9 | h10
  · have hs := hq.2.2.2.1 0 (by omega)
    have hi : R-1-0=5 := by omega
    rw [hi] at hs
    omega
  · have hs := hq.2.2.2.1 2 (by omega)
    have hi : R-1-2=4 := by omega
    rw [hi] at hs
    omega
  · have hs := hq.2.2.2.1 2 (by omega)
    have hi : R-1-2=5 := by omega
    rw [hi] at hs
    omega
  · have hs := hq.2.2.2.1 3 (by omega)
    have hi : R-1-3=5 := by omega
    rw [hi] at hs
    omega
  · have hs := hq.2.2.2.1 4 (by omega)
    have hi : R-1-4=5 := by omega
    rw [hi] at hs
    omega

theorem canonical_nine_zero_nine_ten_four_zero_parents
    (n t : Nat) (hn : 0<n) (ht : 1≤t)
    (s r : Nat → Nat) (S R : Nat)
    (hs : Canonical (orbit n (t-1)) s S)
    (hr : Canonical (orbit n t) r R) (hR : 6≤R)
    (hWord : columnSum r R 0=9 ∧ columnSum r R 1=0 ∧
      columnSum r R 2=9 ∧ columnSum r R 3=10 ∧
      columnSum r R 4=4 ∧ columnSum r R 5=0) :
    11≤R ∧ 11≤S ∧ carry (columnSum s S) S=0 ∧ S=R ∧
      nextWidth (columnSum s S) S=R ∧
      (∀ i, i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
      columnSum s S 0=4 ∧ columnSum s S 1=10 ∧ columnSum s S 2=4 ∧
      columnSum s S 3=5 ∧ columnSum s S 4=2 ∧ columnSum s S 5=0 ∧
      carry (columnSum s S) 1=0 ∧ carry (columnSum s S) 2=1 ∧
      carry (columnSum s S) 3=0 ∧ carry (columnSum s S) 4=0 ∧
      carry (columnSum s S) 5=0 ∧ carry (columnSum s S) 6=0 ∧
      backCarry (columnSum s S) S 1=1 ∧ backCarry (columnSum s S) S 2=0 ∧
      backCarry (columnSum s S) S 3=0 ∧ backCarry (columnSum s S) S 4=0 ∧
      backCarry (columnSum s S) S 5=0 ∧ backCarry (columnSum s S) S 6=0 := by
  have _positiveSeed : 0<n := hn
  have hrA := NormalizationBridge.canonical_admissible (orbit n t) r R hr
  have hR11 := six_prefix_min_width (columnSum r R) R hrA hR hWord
  have hClock : (t-1)+1=t := by omega
  have hrNext : Canonical (orbit n ((t-1)+1)) r R := by rw [hClock]; exact hr
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t-1) s r S R hs hrNext
  have hsA := NormalizationBridge.canonical_admissible (orbit n (t-1)) s S hs
  have hS2 : 2≤S := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hWord
  have hNG := nine_zero_output_nongrowing (columnSum s S) S hsA hS2
    ((hMap 0 (by omega)).trans h0) ((hMap 1 (by omega)).trans h1)
  have hSR : S=R := by simpa only [nextWidth,hNG,if_pos] using hWidth
  have hS11 : 11≤S := by omega
  have hOut : nextColumns (columnSum s S) S 0=9 ∧
      nextColumns (columnSum s S) S 1=0 ∧ nextColumns (columnSum s S) S 2=9 ∧
      nextColumns (columnSum s S) S 3=10 ∧ nextColumns (columnSum s S) S 4=4 ∧
      nextColumns (columnSum s S) S 5=0 :=
    ⟨(hMap 0 (by omega)).trans h0,(hMap 1 (by omega)).trans h1,
      (hMap 2 (by omega)).trans h2,(hMap 3 (by omega)).trans h3,
      (hMap 4 (by omega)).trans h4,(hMap 5 (by omega)).trans h5⟩
  have hProfile := nine_zero_nine_ten_four_zero_profile (columnSum s S) S hsA (by omega) hOut
  exact ⟨hR11,hS11,hNG,hSR,hWidth,hMap,hProfile.2⟩

#print axioms nine_zero_output_nongrowing
#print axioms nine_zero_nine_ten_four_zero_profile
#print axioms canonical_nine_zero_nine_ten_four_zero_parents
end P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents
