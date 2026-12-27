import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. The SAME adjacent columns join the older M=6/15 phase with current F=0 and following F=9or18. The result forces following F=9 and two exact correlated branches; all original maps, widths, carries and both older phases are explicit. Local data only guided the statement; the Lean proof uses symbolic carry equations and omega.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

theorem high_seventeen_double_zero_matched_two_column
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b) (hi : 0<i) (hRoom : i+1<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : ∀ r, r<N+1 → nextColumns j (N+1) r=c r)
    (hCB : ∀ r, r<N+1 → nextColumns c (N+1) r=b r)
    (hBF : ∀ r, r<N+1 → nextColumns b (N+1) r=f r)
    (hMPrev : m (i-1)=6 ∨ m (i-1)=15)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hF : f i=0) (hNext : f (i+1)=9 ∨ f (i+1)=18) :
    f (i+1)=9 ∧ b i=9 ∧ b (i+1)=14 ∧ backCarry b (N+1) (i+2)=0 ∧
    ((k i=13 ∧ j i=6 ∧ c i=14 ∧ (m i=7 ∨ m i=16) ∧
      k (i+1)=8 ∧ j (i+1)=18 ∧ c (i+1)=16 ∧
      (m (i+1)=1 ∨ m (i+1)=10) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=1 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=1 ∧
      backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1 ∧
      backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧
      backCarry c (N+1) (i+2)=1) ∨
     (k i=14 ∧ j i=9 ∧ c i=9 ∧ (m i=8 ∨ m i=17) ∧
      k (i+1)=13 ∧ j (i+1)=8 ∧ c (i+1)=17 ∧
      (m (i+1)=5 ∨ m (i+1)=14) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧
      backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1 ∧
      backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧
      backCarry c (N+1) (i+2)=0)) := by
  have hPred : i-1+1=i := by omega
  have hSuccPred : (i+1)-1=i := by omega
  have hMPrevBounds := column_constraints m N (i-1) hm (by omega)
  rw [hPred] at hMPrevBounds
  have hMI := column_constraints m N i hm (by omega)
  have hMNext := column_constraints m N (i+1) hm (by omega)
  change m (i+1)≤18 ∧ carry m (i+1)≤1 ∧ carry m (i+2)≤1 ∧
    backCarry m N (i+1)≤1 ∧ backCarry m N (i+2)≤1 ∧
    10*carry m (i+2)≤m (i+1)+carry m (i+1) ∧
    m (i+1)+carry m (i+1)≤10*carry m (i+2)+9 ∧
    10*backCarry m N (i+1)≤m (i+1)+backCarry m N (i+2) ∧
    m (i+1)+backCarry m N (i+2)≤10*backCarry m N (i+1)+9 at hMNext
  have hKI := column_constraints k (N+1) i hk (by omega)
  have hKNext := column_constraints k (N+1) (i+1) hk (by omega)
  change k (i+1)≤18 ∧ carry k (i+1)≤1 ∧ carry k (i+2)≤1 ∧
    backCarry k (N+1) (i+1)≤1 ∧ backCarry k (N+1) (i+2)≤1 ∧
    10*carry k (i+2)≤k (i+1)+carry k (i+1) ∧
    k (i+1)+carry k (i+1)≤10*carry k (i+2)+9 ∧
    10*backCarry k (N+1) (i+1)≤k (i+1)+backCarry k (N+1) (i+2) ∧
    k (i+1)+backCarry k (N+1) (i+2)≤10*backCarry k (N+1) (i+1)+9 at hKNext
  have hJI := column_constraints j (N+1) i hj (by omega)
  have hJNext := column_constraints j (N+1) (i+1) hj (by omega)
  change j (i+1)≤18 ∧ carry j (i+1)≤1 ∧ carry j (i+2)≤1 ∧
    backCarry j (N+1) (i+1)≤1 ∧ backCarry j (N+1) (i+2)≤1 ∧
    10*carry j (i+2)≤j (i+1)+carry j (i+1) ∧
    j (i+1)+carry j (i+1)≤10*carry j (i+2)+9 ∧
    10*backCarry j (N+1) (i+1)≤j (i+1)+backCarry j (N+1) (i+2) ∧
    j (i+1)+backCarry j (N+1) (i+2)≤10*backCarry j (N+1) (i+1)+9 at hJNext
  have hCI := column_constraints c (N+1) i hc (by omega)
  have hCNext := column_constraints c (N+1) (i+1) hc (by omega)
  change c (i+1)≤18 ∧ carry c (i+1)≤1 ∧ carry c (i+2)≤1 ∧
    backCarry c (N+1) (i+1)≤1 ∧ backCarry c (N+1) (i+2)≤1 ∧
    10*carry c (i+2)≤c (i+1)+carry c (i+1) ∧
    c (i+1)+carry c (i+1)≤10*carry c (i+2)+9 ∧
    10*backCarry c (N+1) (i+1)≤c (i+1)+backCarry c (N+1) (i+2) ∧
    c (i+1)+backCarry c (N+1) (i+2)≤10*backCarry c (N+1) (i+1)+9 at hCNext
  have hBI := column_constraints b (N+1) i hb (by omega)
  have hBNext := column_constraints b (N+1) (i+1) hb (by omega)
  change b (i+1)≤18 ∧ carry b (i+1)≤1 ∧ carry b (i+2)≤1 ∧
    backCarry b (N+1) (i+1)≤1 ∧ backCarry b (N+1) (i+2)≤1 ∧
    10*carry b (i+2)≤b (i+1)+carry b (i+1) ∧
    b (i+1)+carry b (i+1)≤10*carry b (i+2)+9 ∧
    10*backCarry b (N+1) (i+1)≤b (i+1)+backCarry b (N+1) (i+2) ∧
    b (i+1)+backCarry b (N+1) (i+2)≤10*backCarry b (N+1) (i+1)+9 at hBNext
  have hMGrowI := growing_balance m N i hm hi (by omega) hMG
  rw [hMK i (by omega)] at hMGrowI
  have hMGrowNext := growing_balance m N (i+1) hm (by omega) hRoom hMG
  rw [hMK (i+1) hRoom,hSuccPred] at hMGrowNext
  change k (i+1)+10*(carry m (i+2)+backCarry m N i)=
    m (i+1)+m i+carry m (i+1)+backCarry m N (i+1) at hMGrowNext
  have hKMapI := nongrowing_balance k (N+1) i hk (by omega) hKNG
  rw [hKJ i (by omega)] at hKMapI
  have hKMapNext := nongrowing_balance k (N+1) (i+1) hk (by omega) hKNG
  rw [hKJ (i+1) (by omega)] at hKMapNext
  change j (i+1)+10*(carry k (i+2)+backCarry k (N+1) (i+1))=
    2*k (i+1)+carry k (i+1)+backCarry k (N+1) (i+2) at hKMapNext
  have hJMapI := nongrowing_balance j (N+1) i hj (by omega) hJNG
  rw [hJC i (by omega)] at hJMapI
  have hJMapNext := nongrowing_balance j (N+1) (i+1) hj (by omega) hJNG
  rw [hJC (i+1) (by omega)] at hJMapNext
  change c (i+1)+10*(carry j (i+2)+backCarry j (N+1) (i+1))=
    2*j (i+1)+carry j (i+1)+backCarry j (N+1) (i+2) at hJMapNext
  have hCMapI := nongrowing_balance c (N+1) i hc (by omega) hCNG
  rw [hCB i (by omega)] at hCMapI
  have hCMapNext := nongrowing_balance c (N+1) (i+1) hc (by omega) hCNG
  rw [hCB (i+1) (by omega)] at hCMapNext
  change b (i+1)+10*(carry c (i+2)+backCarry c (N+1) (i+1))=
    2*c (i+1)+carry c (i+1)+backCarry c (N+1) (i+2) at hCMapNext
  have hBMapI := nongrowing_balance b (N+1) i hb (by omega) hBNG
  rw [hBF i (by omega)] at hBMapI
  have hBMapNext := nongrowing_balance b (N+1) (i+1) hb (by omega) hBNG
  rw [hBF (i+1) (by omega)] at hBMapNext
  change f (i+1)+10*(carry b (i+2)+backCarry b (N+1) (i+1))=
    2*b (i+1)+carry b (i+1)+backCarry b (N+1) (i+2) at hBMapNext
  have hMPrevPorts :
      (m (i-1)=6 ∧ carry m i=0 ∧ backCarry m N (i-1)=0) ∨
      (m (i-1)=15 ∧ carry m i=1 ∧ backCarry m N (i-1)=1) := by omega
  have hBI : b i=9 := by omega
  have hBLowNext : carry b (i+1)=1 := by omega
  have hBBackNext : backCarry b (N+1) (i+1)=1 := by omega
  have hCCases : c i=9 ∨ c i=14 := by omega
  have hCBackNext : backCarry c (N+1) (i+1)=1 := by omega
  have hJCases : j i=4 ∨ j i=6 ∨ j i=9 := by omega
  have hKCases : k i=9 ∨ k i=12 ∨ k i=13 ∨ k i=14 := by omega
  have hMCases :
      (k i=9 → m i=3 ∨ m i=12) ∧
      (k i=12 → m i=6 ∨ m i=15) ∧
      (k i=13 → m i=7 ∨ m i=16) ∧
      (k i=14 → m i=8 ∨ m i=17) := by omega
  have hFNextNine : f (i+1)=9 := by
    rcases hNext with hNine | hEighteen
    · exact hNine
    · rcases hKCases with hNine | hTwelve | hThirteen | hFourteen <;> omega
  have hBNextFourteen : b (i+1)=14 := by omega
  have hBBackSecond : backCarry b (N+1) (i+2)=0 := by omega
  have hKeep : k i=13 ∨ k i=14 := by
    rcases hKCases with hNine | hTwelve | hThirteen | hFourteen
    · omega
    · omega
    · exact Or.inl hThirteen
    · exact Or.inr hFourteen
  refine ⟨hFNextNine,hBI,hBNextFourteen,hBBackSecond,?_⟩
  rcases hKeep with hThirteen | hFourteen
  · left
    omega
  · right
    omega


#print axioms high_seventeen_double_zero_matched_two_column
theorem high_seventeen_double_zero_matched_third_column
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b) (hi : 0<i) (hRoom : i+2<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : ∀ r, r<N+1 → nextColumns j (N+1) r=c r)
    (hCB : ∀ r, r<N+1 → nextColumns c (N+1) r=b r)
    (hBF : ∀ r, r<N+1 → nextColumns b (N+1) r=f r)
    (hMPrev : m (i-1)=6 ∨ m (i-1)=15)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hF : f i=0) (hNext : f (i+1)=9 ∨ f (i+1)=18) 
    (hThird : f (i+2)=0 ∨ f (i+2)=1 ∨ f (i+2)=9) :
    f (i+1)=9 ∧ (f (i+2)=1 ∨ f (i+2)=9) ∧
    ((k i=13 ∧ f (i+2)=1 ∧
      k (i+2)=9 ∧ j (i+2)=9 ∧ c (i+2)=9 ∧ b (i+2)=0 ∧
      (m (i+2)=8 ∨ m (i+2)=17) ∧
      carry k (i+2)=0 ∧ carry j (i+2)=1 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧
      backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=0 ∧
      backCarry c (N+1) (i+3)=1 ∧ backCarry b (N+1) (i+3)=0) ∨
     (k i=14 ∧ f (i+2)=9 ∧
      carry k (i+2)=1 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧
      ((k (i+2)=9 ∧ j (i+2)=0 ∧ c (i+2)=1 ∧ b (i+2)=4 ∧
        (m (i+2)=4 ∨ m (i+2)=13) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=1 ∧
        backCarry c (N+1) (i+3)=1 ∧ backCarry b (N+1) (i+3)=0) ∨
       (k (i+2)=10 ∧ j (i+2)=2 ∧ c (i+2)=4 ∧ b (i+2)=9 ∧
        (m (i+2)=5 ∨ m (i+2)=14) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=0 ∧
        backCarry c (N+1) (i+3)=0 ∧ backCarry b (N+1) (i+3)=0) ∨
       (k (i+2)=11 ∧ j (i+2)=4 ∧ c (i+2)=9 ∧ b (i+2)=9 ∧
        (m (i+2)=6 ∨ m (i+2)=15) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=1 ∧
        backCarry c (N+1) (i+3)=0 ∧ backCarry b (N+1) (i+3)=0)))) := by
  have hPrior := high_seventeen_double_zero_matched_two_column
    m k j c b f N i hm hk hj hc hb hi (by omega) hMG hKNG hJNG hCNG hBNG
    hMK hKJ hJC hCB hBF hMPrev hLow hBack hF hNext
  rcases hPrior with ⟨hFNine,hBI,hBNextFourteen,hBBack,hBranches⟩
  have hMNext := column_constraints m N (i+1) hm (by omega)
  change m (i+1)≤18 ∧ carry m (i+1)≤1 ∧ carry m (i+2)≤1 ∧
    backCarry m N (i+1)≤1 ∧ backCarry m N (i+2)≤1 ∧
    10*carry m (i+2)≤m (i+1)+carry m (i+1) ∧
    m (i+1)+carry m (i+1)≤10*carry m (i+2)+9 ∧
    10*backCarry m N (i+1)≤m (i+1)+backCarry m N (i+2) ∧
    m (i+1)+backCarry m N (i+2)≤10*backCarry m N (i+1)+9 at hMNext
  have hMThird := column_constraints m N (i+2) hm (by omega)
  change m (i+2)≤18 ∧ carry m (i+2)≤1 ∧ carry m (i+3)≤1 ∧
    backCarry m N (i+2)≤1 ∧ backCarry m N (i+3)≤1 ∧
    10*carry m (i+3)≤m (i+2)+carry m (i+2) ∧
    m (i+2)+carry m (i+2)≤10*carry m (i+3)+9 ∧
    10*backCarry m N (i+2)≤m (i+2)+backCarry m N (i+3) ∧
    m (i+2)+backCarry m N (i+3)≤10*backCarry m N (i+2)+9 at hMThird
  have hKNext := column_constraints k (N+1) (i+1) hk (by omega)
  change k (i+1)≤18 ∧ carry k (i+1)≤1 ∧ carry k (i+2)≤1 ∧
    backCarry k (N+1) (i+1)≤1 ∧ backCarry k (N+1) (i+2)≤1 ∧
    10*carry k (i+2)≤k (i+1)+carry k (i+1) ∧
    k (i+1)+carry k (i+1)≤10*carry k (i+2)+9 ∧
    10*backCarry k (N+1) (i+1)≤k (i+1)+backCarry k (N+1) (i+2) ∧
    k (i+1)+backCarry k (N+1) (i+2)≤10*backCarry k (N+1) (i+1)+9 at hKNext
  have hKThird := column_constraints k (N+1) (i+2) hk (by omega)
  change k (i+2)≤18 ∧ carry k (i+2)≤1 ∧ carry k (i+3)≤1 ∧
    backCarry k (N+1) (i+2)≤1 ∧ backCarry k (N+1) (i+3)≤1 ∧
    10*carry k (i+3)≤k (i+2)+carry k (i+2) ∧
    k (i+2)+carry k (i+2)≤10*carry k (i+3)+9 ∧
    10*backCarry k (N+1) (i+2)≤k (i+2)+backCarry k (N+1) (i+3) ∧
    k (i+2)+backCarry k (N+1) (i+3)≤10*backCarry k (N+1) (i+2)+9 at hKThird
  have hJNext := column_constraints j (N+1) (i+1) hj (by omega)
  change j (i+1)≤18 ∧ carry j (i+1)≤1 ∧ carry j (i+2)≤1 ∧
    backCarry j (N+1) (i+1)≤1 ∧ backCarry j (N+1) (i+2)≤1 ∧
    10*carry j (i+2)≤j (i+1)+carry j (i+1) ∧
    j (i+1)+carry j (i+1)≤10*carry j (i+2)+9 ∧
    10*backCarry j (N+1) (i+1)≤j (i+1)+backCarry j (N+1) (i+2) ∧
    j (i+1)+backCarry j (N+1) (i+2)≤10*backCarry j (N+1) (i+1)+9 at hJNext
  have hJThird := column_constraints j (N+1) (i+2) hj (by omega)
  change j (i+2)≤18 ∧ carry j (i+2)≤1 ∧ carry j (i+3)≤1 ∧
    backCarry j (N+1) (i+2)≤1 ∧ backCarry j (N+1) (i+3)≤1 ∧
    10*carry j (i+3)≤j (i+2)+carry j (i+2) ∧
    j (i+2)+carry j (i+2)≤10*carry j (i+3)+9 ∧
    10*backCarry j (N+1) (i+2)≤j (i+2)+backCarry j (N+1) (i+3) ∧
    j (i+2)+backCarry j (N+1) (i+3)≤10*backCarry j (N+1) (i+2)+9 at hJThird
  have hCNext := column_constraints c (N+1) (i+1) hc (by omega)
  change c (i+1)≤18 ∧ carry c (i+1)≤1 ∧ carry c (i+2)≤1 ∧
    backCarry c (N+1) (i+1)≤1 ∧ backCarry c (N+1) (i+2)≤1 ∧
    10*carry c (i+2)≤c (i+1)+carry c (i+1) ∧
    c (i+1)+carry c (i+1)≤10*carry c (i+2)+9 ∧
    10*backCarry c (N+1) (i+1)≤c (i+1)+backCarry c (N+1) (i+2) ∧
    c (i+1)+backCarry c (N+1) (i+2)≤10*backCarry c (N+1) (i+1)+9 at hCNext
  have hCThird := column_constraints c (N+1) (i+2) hc (by omega)
  change c (i+2)≤18 ∧ carry c (i+2)≤1 ∧ carry c (i+3)≤1 ∧
    backCarry c (N+1) (i+2)≤1 ∧ backCarry c (N+1) (i+3)≤1 ∧
    10*carry c (i+3)≤c (i+2)+carry c (i+2) ∧
    c (i+2)+carry c (i+2)≤10*carry c (i+3)+9 ∧
    10*backCarry c (N+1) (i+2)≤c (i+2)+backCarry c (N+1) (i+3) ∧
    c (i+2)+backCarry c (N+1) (i+3)≤10*backCarry c (N+1) (i+2)+9 at hCThird
  have hBNext := column_constraints b (N+1) (i+1) hb (by omega)
  change b (i+1)≤18 ∧ carry b (i+1)≤1 ∧ carry b (i+2)≤1 ∧
    backCarry b (N+1) (i+1)≤1 ∧ backCarry b (N+1) (i+2)≤1 ∧
    10*carry b (i+2)≤b (i+1)+carry b (i+1) ∧
    b (i+1)+carry b (i+1)≤10*carry b (i+2)+9 ∧
    10*backCarry b (N+1) (i+1)≤b (i+1)+backCarry b (N+1) (i+2) ∧
    b (i+1)+backCarry b (N+1) (i+2)≤10*backCarry b (N+1) (i+1)+9 at hBNext
  have hBThird := column_constraints b (N+1) (i+2) hb (by omega)
  change b (i+2)≤18 ∧ carry b (i+2)≤1 ∧ carry b (i+3)≤1 ∧
    backCarry b (N+1) (i+2)≤1 ∧ backCarry b (N+1) (i+3)≤1 ∧
    10*carry b (i+3)≤b (i+2)+carry b (i+2) ∧
    b (i+2)+carry b (i+2)≤10*carry b (i+3)+9 ∧
    10*backCarry b (N+1) (i+2)≤b (i+2)+backCarry b (N+1) (i+3) ∧
    b (i+2)+backCarry b (N+1) (i+3)≤10*backCarry b (N+1) (i+2)+9 at hBThird
  have hPred : (i+2)-1=i+1 := by omega
  have hMGrowThird := growing_balance m N (i+2) hm (by omega) hRoom hMG
  rw [hMK (i+2) hRoom,hPred] at hMGrowThird
  change k (i+2)+10*(carry m (i+3)+backCarry m N (i+1))=
    m (i+2)+m (i+1)+carry m (i+2)+backCarry m N (i+2) at hMGrowThird
  have hKMapThird := nongrowing_balance k (N+1) (i+2) hk (by omega) hKNG
  rw [hKJ (i+2) (by omega)] at hKMapThird
  change j (i+2)+10*(carry k (i+3)+backCarry k (N+1) (i+2))=
    2*k (i+2)+carry k (i+2)+backCarry k (N+1) (i+3) at hKMapThird
  have hJMapThird := nongrowing_balance j (N+1) (i+2) hj (by omega) hJNG
  rw [hJC (i+2) (by omega)] at hJMapThird
  change c (i+2)+10*(carry j (i+3)+backCarry j (N+1) (i+2))=
    2*j (i+2)+carry j (i+2)+backCarry j (N+1) (i+3) at hJMapThird
  have hCMapThird := nongrowing_balance c (N+1) (i+2) hc (by omega) hCNG
  rw [hCB (i+2) (by omega)] at hCMapThird
  change b (i+2)+10*(carry c (i+3)+backCarry c (N+1) (i+2))=
    2*c (i+2)+carry c (i+2)+backCarry c (N+1) (i+3) at hCMapThird
  have hBMapThird := nongrowing_balance b (N+1) (i+2) hb (by omega) hBNG
  rw [hBF (i+2) (by omega)] at hBMapThird
  change f (i+2)+10*(carry b (i+3)+backCarry b (N+1) (i+2))=
    2*b (i+2)+carry b (i+2)+backCarry b (N+1) (i+3) at hBMapThird
  have hBThirdLow : carry b (i+2)=1 := by omega
  have hFThirdNonzero : f (i+2)=1 ∨ f (i+2)=9 := by omega
  refine ⟨hFNine,hFThirdNonzero,?_⟩
  rcases hBranches with hThirteen | hFourteen
  · have hLowThird :
        carry k (i+2)=0 ∧ carry j (i+2)=1 ∧ carry c (i+2)=1 := by omega
    have hFThirdOne : f (i+2)=1 := by omega
    have hKThirdNine : k (i+2)=9 := by omega
    left
    omega
  · have hLowThird :
        carry k (i+2)=1 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 := by omega
    have hFThirdNine : f (i+2)=9 := by omega
    have hKThirdCases : k (i+2)=9 ∨ k (i+2)=10 ∨ k (i+2)=11 := by omega
    right
    rcases hKThirdCases with hNine | hTen | hEleven <;> omega

#print axioms high_seventeen_double_zero_matched_third_column

end P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing
