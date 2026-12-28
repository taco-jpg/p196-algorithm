import P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows

/-!
SOURCE_ONLY_UNCOMPILED.
Literal full33 SAME history, with explicit second-column room and lower bound.
The four correlated continuations keep the C boundary value14.
Only the current guard is returned; no following guard or later residue is assumed.
All new arithmetic is isolated in opaque scalar lemmas with at most five Nat values.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroNextNineContinuation

private def ScalarColumn (x l u r s : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧
  10 * u ≤ x + l ∧ x + l ≤ 10 * u + 9 ∧
  10 * r ≤ x + s ∧ x + s ≤ 10 * r + 9

private theorem scalar_column_of_equations (x l u r s o p : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hu : u ≤ 1)
    (hr : r ≤ 1) (hs : s ≤ 1) (ho : o ≤ 9) (hp : p ≤ 9)
    (hLow : o + 10 * u = x + l) (hBack : p + 10 * r = x + s) :
    ScalarColumn x l u r s := by
  refine ⟨hx, hl, hu, hr, hs, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem scalar_nongrowing_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind := scalar_nongrowing_index L i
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

  exact scalar_column_of_equations
    (q i) (carry q i) (carry q (i+1))
    (backCarry q L i) (backCarry q L (i+1))
    (output q i) (backOutput q L i)
    (ha.2.2.1 i hi)
    (carry_bounded q L ha.2.2.1 i (Nat.le_of_lt hi))
    (carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi))
    (back_bit q L i ha) (back_bit q L (i+1) ha)
    (output_bounded q i) (output_bounded q (L-1-i))
    (column_equation q i) (back_column_equation q L i ha.2.2.2.1 hi)

private theorem scalar_continuation_indices (N i : Nat)
    (hSecondRoom : i+2<N) : i<N ∧ i+1<N := by
  omega

private theorem small_u_current_formula (r b : Nat)
    (hMap : r+10*(0+0)=2*2+0+b) : r=4+b := by
  omega

private theorem small_r_current_low (r b c : Nat)
    (hR : r=4+b) (hBit : b≤1) (hLow : 10*c≤r+1) : c=0 := by
  omega

private theorem small_r_current_formula (q r b : Nat)
    (hMap : q+10*(0+0)=2*r+1+b) : q=2*r+1+b := by
  omega

private theorem small_nine_back_same (b c : Nat)
    (_hB : b≤1) (hC : c≤1)
    (hLower : 10*b≤9+c) (hUpper : 9+c≤10*b+9) : c=b := by
  omega

private theorem small_current_A_bits (b c : Nat)
    (hR : 4=4+b) (hQ : 10=2*4+1+c) : b=0 ∧ c=1 := by
  omega

private theorem small_current_B_bits (b c : Nat)
    (hR : 5=4+b) (hQ : 11=2*5+1+c) : b=1 ∧ c=0 := by
  omega

private theorem small_current_C_bits (b c : Nat)
    (hR : 5=4+b) (hQ : 12=2*5+1+c) : b=1 ∧ c=1 := by
  omega

private theorem small_eighteen_next_low (c : Nat)
    (hBit : c≤1) (hUpper : 18+0≤10*c+9) : c=1 := by
  omega

private theorem small_A8_r_second (q b : Nat)
    (hQ : q=16) (hMap : q+10*(1+1)=2*18+0+b) : b=0 := by
  omega

private theorem small_A9_r_second (q b : Nat)
    (hQ : q=17) (hMap : q+10*(1+1)=2*18+0+b) : b=1 := by
  omega

private theorem small_nine_back_zero (b : Nat)
    (hUpper : 9+b≤10*0+9) : b=0 := by
  omega

private theorem small_nine_back_one (b : Nat)
    (hBit : b≤1) (hLower : 10*1≤9+b) : b=1 := by
  omega

private theorem small_u00_window (y z p a e : Nat)
    (hYBack : y+a≤10*0+9)
    (hYLow : 10*p≤y+0)
    (hMap : z+10*(p+0)=2*y+0+a)
    (hZBack : z+e≤10*0+9) : y≤4 := by
  have hP : p=0 := by omega
  omega

private theorem small_u01_window (y z p a e : Nat)
    (hA : a≤1) (hE : e≤1)
    (hYBack : y+a≤10*0+9)
    (_hYLow : 10*p≤y+0)
    (hMap : z+10*(p+0)=2*y+0+a)
    (hZBack : 10*1≤z+e) : 4≤y ∧ y≤9 := by
  have hP : p=0 := by omega
  omega

private theorem small_u10_window (y z p a e : Nat)
    (hA : a≤1) (hP : p≤1)
    (hYBack : 10*1≤y+a)
    (hMap : z+10*(p+1)=2*y+0+a)
    (hZBack : z+e≤10*0+9) : 9≤y ∧ y≤14 := by
  omega

private theorem small_u11_window (y z p a e : Nat)
    (hA : a≤1) (hE : e≤1)
    (_hYBack : 10*1≤y+a)
    (hYLow : 10*p≤y+0) (hYUpper : y+0≤10*p+9)
    (hMap : z+10*(p+1)=2*y+0+a)
    (hZBack : 10*1≤z+e) : y=9 ∨ 14≤y := by
  by_cases hNine : y=9
  · exact Or.inl hNine
  · have hY : 10≤y := by omega
    have hP : 1≤p := by omega
    exact Or.inr (by omega)

private theorem small_d_A8_range (x y c b : Nat)
    (hX : 9≤x) (hXUpper : x≤18) (hB : b≤1)
    (hLow : 10*c≤x+0) (hUpper : x+0≤10*c+9)
    (hMap : y+10*(c+1)=2*x+0+b) (hY : y≤4) :
    10≤x ∧ x≤12 := by
  by_cases hNine : x=9
  · have hC : c=0 := by omega
    omega
  · have hC : c=1 := by omega
    omega

private theorem small_d_A9_range (x y c b : Nat)
    (hX : 9≤x) (hXUpper : x≤18) (hB : b≤1)
    (hLow : 10*c≤x+0) (hUpper : x+0≤10*c+9)
    (hMap : y+10*(c+1)=2*x+0+b) (hY : 4≤y ∧ y≤9) :
    x=9 ∨ (12≤x ∧ x≤14) := by
  by_cases hNine : x=9
  · exact Or.inl hNine
  · have hC : c=1 := by omega
    exact Or.inr (by omega)

private theorem small_d_B_range (x y c b : Nat)
    (hX : 9≤x) (hXUpper : x≤18) (hB : b≤1)
    (hLow : 10*c≤x+0) (hUpper : x+0≤10*c+9)
    (hMap : y+10*(c+1)=2*x+0+b) (hY : 9≤y ∧ y≤14) :
    x=9 ∨ (14≤x ∧ x≤17) := by
  by_cases hNine : x=9
  · exact Or.inl hNine
  · have hC : c=1 := by omega
    exact Or.inr (by omega)

private theorem small_d_C_range (x y c b : Nat)
    (hX : 9≤x) (hXUpper : x≤18) (hB : b≤1)
    (hLow : 10*c≤x+0) (hUpper : x+0≤10*c+9)
    (hMap : y+10*(c+1)=2*x+0+b) (hY : y=9 ∨ 14≤y) :
    x=9 ∨ x=14 ∨ (17≤x ∧ x≤18) := by
  by_cases hNine : x=9
  · exact Or.inl hNine
  · have hC : c=1 := by omega
    rcases hY with hYNine | hYLarge
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

theorem high_seventeen_zero_next_nine_continuation_ranges
    (d u r q s v : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hq : Admissible N q) (hs : Admissible (N+1) s) (hv : Admissible (N+1) v)
    (hi : 0<i) (hRoom : i+1<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hQG : carry q N=1) (hSNG : carry s (N+1)=0)
    (hDU : ∀ j, j<N → nextColumns d N j=u j)
    (hUR : ∀ j, j<N → nextColumns u N j=r j)
    (hRQ : ∀ j, j<N → nextColumns r N j=q j)
    (hQS : ∀ j, j<N → nextColumns q N j=s j)
    (hSV : ∀ j, j<N+1 → nextColumns s (N+1) j=v j)
    (hPrev : q (i-1)=17 ∧ s (i-1)=16)
    (hDi : d i=0)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1 ∧
      carry s i=1 ∧ carry s (i-1)=1 ∧ carry v (i-1)=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hGuardPrev : 2*(carry s (i-1)+backCarry s (N+1) i)+
      (carry v (i-1)+backCarry v (N+1) i)≤5)
    (hResidue : s i%5≠2 ∧ s i%5≠3)
    (hNextNine : d (i+1)=9)
    (hSecondRoom : i+2<N) (hSecondLower : 9≤d (i+2)) :
    (2*(carry s i+backCarry s (N+1) (i+1))+
      (carry v i+backCarry v (N+1) (i+1))≤5) ∧
    ((r i=4 ∧ q i=10 ∧ s i=9 ∧ r (i+1)=18 ∧
      q (i+1)=16 ∧ s (i+1)=8 ∧
      backCarry u N (i+2)=0 ∧ backCarry r N (i+2)=0 ∧
      10≤d (i+2) ∧ d (i+2)≤12) ∨
     (r i=4 ∧ q i=10 ∧ s i=9 ∧ r (i+1)=18 ∧
      q (i+1)=17 ∧ s (i+1)=9 ∧
      backCarry u N (i+2)=0 ∧ backCarry r N (i+2)=1 ∧
      (d (i+2)=9 ∨ (12≤d (i+2) ∧ d (i+2)≤14))) ∨
     (r i=5 ∧ q i=11 ∧ s i=10 ∧ r (i+1)=9 ∧
      q (i+1)=18 ∧ s (i+1)=11 ∧
      backCarry u N (i+2)=1 ∧ backCarry r N (i+2)=0 ∧
      (d (i+2)=9 ∨ (14≤d (i+2) ∧ d (i+2)≤17))) ∨
     (r i=5 ∧ q i=12 ∧ s i=11 ∧ r (i+1)=9 ∧
      q (i+1)=9 ∧ (s (i+1)=2 ∨ s (i+1)=3) ∧
      backCarry u N (i+2)=1 ∧ backCarry r N (i+2)=1 ∧
      (d (i+2)=9 ∨ d (i+2)=14 ∨ (17≤d (i+2) ∧ d (i+2)≤18)))) := by
  rcases P196.Direct196Nongrowth.HighSeventeenZeroNextNinePorts.high_seventeen_zero_next_nine_ports
      d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG
      hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue hNextNine with
    ⟨hUTwo,hUNextNine,_hDB1,hDB2,_hDL1,hDL2,hUL1,hUL2⟩
  rcases P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows.high_seventeen_zero_next_nine_correlated_rows
      d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG
      hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue hNextNine with
    ⟨_hVLow,_hVCases,hCurrentGuard,hRows⟩
  rcases scalar_continuation_indices N i hSecondRoom with ⟨hIN,_hNextRoom⟩
  have hUNext := column_constraints u N (i+1) hu hRoom
  have hRI := column_constraints r N i hr hIN
  have hRNext := column_constraints r N (i+1) hr hRoom
  have hDSecond := column_constraints d N (i+2) hd hSecondRoom
  have hUSecond := column_constraints u N (i+2) hu hSecondRoom
  have hRSecond := column_constraints r N (i+2) hr hSecondRoom
  have hUMap := nongrowing_balance u N i hu hIN hUNG
  rw [hUR i hIN] at hUMap
  have hRMap := nongrowing_balance r N i hr hIN hRNG
  rw [hRQ i hIN] at hRMap
  have hRNextMap := nongrowing_balance r N (i+1) hr hRoom hRNG
  rw [hRQ (i+1) hRoom] at hRNextMap
  have hDSecondMap := nongrowing_balance d N (i+2) hd hSecondRoom hDNG
  rw [hDU (i+2) hSecondRoom] at hDSecondMap
  have hUSecondMap := nongrowing_balance u N (i+2) hu hSecondRoom hUNG
  rw [hUR (i+2) hSecondRoom] at hUSecondMap
  have hRFormula : r i=4+backCarry u N (i+1) :=
    small_u_current_formula (r i) (backCarry u N (i+1))
      (by simpa only [hUTwo,hLow.2.1,hUL1,hBack.1] using hUMap)
  have hRL1 : carry r (i+1)=0 :=
    small_r_current_low (r i) (backCarry u N (i+1)) (carry r (i+1))
      hRFormula hUNext.2.2.2.1
      (by simpa only [hLow.2.2.1] using hRI.2.2.2.2.2.1)
  have hQFormula : q i=2*r i+1+backCarry r N (i+1) :=
    small_r_current_formula (q i) (r i) (backCarry r N (i+1))
      (by simpa only [hLow.2.2.1,hRL1,hBack.2] using hRMap)
  have hUBSame : backCarry u N (i+2)=backCarry u N (i+1) :=
    small_nine_back_same (backCarry u N (i+1)) (backCarry u N (i+2))
      hUNext.2.2.2.1 hUNext.2.2.2.2.1
      (by simpa only [hUNextNine] using hUNext.2.2.2.2.2.2.2.1)
      (by simpa only [hUNextNine] using hUNext.2.2.2.2.2.2.2.2)
  have hDMapReduced :
      u (i+2)+10*(carry d (i+3)+1)=2*d (i+2)+0+backCarry d N (i+3) := by
    simpa only [hDL2,hDB2] using hDSecondMap
  have hDLow : 10*carry d (i+3)≤d (i+2)+0 := by
    simpa only [hDL2] using hDSecond.2.2.2.2.2.1
  have hDUpper : d (i+2)+0≤10*carry d (i+3)+9 := by
    simpa only [hDL2] using hDSecond.2.2.2.2.2.2.1
  have hULow : 10*carry u (i+3)≤u (i+2)+0 := by
    simpa only [hUL2] using hUSecond.2.2.2.2.2.1
  have hUUpper : u (i+2)+0≤10*carry u (i+3)+9 := by
    simpa only [hUL2] using hUSecond.2.2.2.2.2.2.1
  refine ⟨hCurrentGuard,?_⟩
  rcases hRows with hA | hB | hC
  · rcases hA with
      ⟨hRFour,hQTen,hSNine,hRNext18,_hQNextCases,hSNextCases,hQSNext,_hVProfile⟩
    rcases small_current_A_bits (backCarry u N (i+1)) (backCarry r N (i+1))
        (by simpa only [hRFour] using hRFormula)
        (by simpa only [hQTen,hRFour] using hQFormula) with
      ⟨hUBNext0,hRBNext1⟩
    have hUBSecond0 : backCarry u N (i+2)=0 := hUBSame.trans hUBNext0
    have hRL2 : carry r (i+2)=1 :=
      small_eighteen_next_low (carry r (i+2)) hRNext.2.2.1
        (by simpa only [hRNext18,hRL1] using hRNext.2.2.2.2.2.2.1)
    have hRNextReduced :
        q (i+1)+10*(1+1)=2*18+0+backCarry r N (i+2) := by
      simpa only [hRNext18,hRL1,hRL2,hRBNext1] using hRNextMap
    rcases hSNextCases with hSNext8 | hSNext9
    · have hQNext16 : q (i+1)=16 := by
        simpa only [hSNext8] using hQSNext
      have hRBSecond0 : backCarry r N (i+2)=0 :=
        small_A8_r_second (q (i+1)) (backCarry r N (i+2))
          hQNext16 hRNextReduced
      have hUWindow : u (i+2)≤4 :=
        small_u00_window (u (i+2)) (r (i+2)) (carry u (i+3))
          (backCarry u N (i+3)) (backCarry r N (i+3))
          (by simpa only [hUBSecond0] using hUSecond.2.2.2.2.2.2.2.2)
          hULow
          (by simpa only [hUL2,hUBSecond0] using hUSecondMap)
          (by simpa only [hRBSecond0] using hRSecond.2.2.2.2.2.2.2.2)
      have hRange : 10≤d (i+2) ∧ d (i+2)≤12 :=
        small_d_A8_range (d (i+2)) (u (i+2)) (carry d (i+3)) (backCarry d N (i+3))
          hSecondLower hDSecond.1 hDSecond.2.2.2.2.1 hDLow hDUpper hDMapReduced hUWindow
      exact Or.inl ⟨hRFour,hQTen,hSNine,hRNext18,hQNext16,hSNext8,
        hUBSecond0,hRBSecond0,hRange.1,hRange.2⟩
    · have hQNext17 : q (i+1)=17 := by
        simpa only [hSNext9] using hQSNext
      have hRBSecond1 : backCarry r N (i+2)=1 :=
        small_A9_r_second (q (i+1)) (backCarry r N (i+2))
          hQNext17 hRNextReduced
      have hUWindow : 4≤u (i+2) ∧ u (i+2)≤9 :=
        small_u01_window (u (i+2)) (r (i+2)) (carry u (i+3))
          (backCarry u N (i+3)) (backCarry r N (i+3))
          hUSecond.2.2.2.2.1 hRSecond.2.2.2.2.1
          (by simpa only [hUBSecond0] using hUSecond.2.2.2.2.2.2.2.2)
          hULow
          (by simpa only [hUL2,hUBSecond0] using hUSecondMap)
          (by simpa only [hRBSecond1] using hRSecond.2.2.2.2.2.2.2.1)
      have hRange : d (i+2)=9 ∨ (12≤d (i+2) ∧ d (i+2)≤14) :=
        small_d_A9_range (d (i+2)) (u (i+2)) (carry d (i+3)) (backCarry d N (i+3))
          hSecondLower hDSecond.1 hDSecond.2.2.2.2.1 hDLow hDUpper hDMapReduced hUWindow
      exact Or.inr (Or.inl ⟨hRFour,hQTen,hSNine,hRNext18,hQNext17,hSNext9,
        hUBSecond0,hRBSecond1,hRange⟩)
  · rcases hB with ⟨hRFive,hQEleven,hSTen,hRNext9,hQNext18,hSNext11,_hVTwo⟩
    rcases small_current_B_bits (backCarry u N (i+1)) (backCarry r N (i+1))
        (by simpa only [hRFive] using hRFormula)
        (by simpa only [hQEleven,hRFive] using hQFormula) with
      ⟨hUBNext1,hRBNext0⟩
    have hUBSecond1 : backCarry u N (i+2)=1 := hUBSame.trans hUBNext1
    have hRBSecond0 : backCarry r N (i+2)=0 :=
      small_nine_back_zero (backCarry r N (i+2))
        (by simpa only [hRNext9,hRBNext0] using hRNext.2.2.2.2.2.2.2.2)
    have hUWindow : 9≤u (i+2) ∧ u (i+2)≤14 :=
      small_u10_window (u (i+2)) (r (i+2)) (carry u (i+3))
        (backCarry u N (i+3)) (backCarry r N (i+3))
        hUSecond.2.2.2.2.1 hUSecond.2.2.1
        (by simpa only [hUBSecond1] using hUSecond.2.2.2.2.2.2.2.1)
        (by simpa only [hUL2,hUBSecond1] using hUSecondMap)
        (by simpa only [hRBSecond0] using hRSecond.2.2.2.2.2.2.2.2)
    have hRange : d (i+2)=9 ∨ (14≤d (i+2) ∧ d (i+2)≤17) :=
      small_d_B_range (d (i+2)) (u (i+2)) (carry d (i+3)) (backCarry d N (i+3))
        hSecondLower hDSecond.1 hDSecond.2.2.2.2.1 hDLow hDUpper hDMapReduced hUWindow
    exact Or.inr (Or.inr (Or.inl ⟨hRFive,hQEleven,hSTen,hRNext9,hQNext18,hSNext11,
      hUBSecond1,hRBSecond0,hRange⟩))
  · rcases hC with ⟨hRFive,hQTwelve,hSEleven,hRNext9,hQNext9,hSNextCases,_hVThree⟩
    rcases small_current_C_bits (backCarry u N (i+1)) (backCarry r N (i+1))
        (by simpa only [hRFive] using hRFormula)
        (by simpa only [hQTwelve,hRFive] using hQFormula) with
      ⟨hUBNext1,hRBNext1⟩
    have hUBSecond1 : backCarry u N (i+2)=1 := hUBSame.trans hUBNext1
    have hRBSecond1 : backCarry r N (i+2)=1 :=
      small_nine_back_one (backCarry r N (i+2)) hRNext.2.2.2.2.1
        (by simpa only [hRNext9,hRBNext1] using hRNext.2.2.2.2.2.2.2.1)
    have hUWindow : u (i+2)=9 ∨ 14≤u (i+2) :=
      small_u11_window (u (i+2)) (r (i+2)) (carry u (i+3))
        (backCarry u N (i+3)) (backCarry r N (i+3))
        hUSecond.2.2.2.2.1 hRSecond.2.2.2.2.1
        (by simpa only [hUBSecond1] using hUSecond.2.2.2.2.2.2.2.1)
        hULow hUUpper
        (by simpa only [hUL2,hUBSecond1] using hUSecondMap)
        (by simpa only [hRBSecond1] using hRSecond.2.2.2.2.2.2.2.1)
    have hRange : d (i+2)=9 ∨ d (i+2)=14 ∨ (17≤d (i+2) ∧ d (i+2)≤18) :=
      small_d_C_range (d (i+2)) (u (i+2)) (carry d (i+3)) (backCarry d N (i+3))
        hSecondLower hDSecond.1 hDSecond.2.2.2.2.1 hDLow hDUpper hDMapReduced hUWindow
    exact Or.inr (Or.inr (Or.inr ⟨hRFive,hQTwelve,hSEleven,hRNext9,hQNext9,hSNextCases,
      hUBSecond1,hRBSecond1,hRange⟩))

#print axioms high_seventeen_zero_next_nine_continuation_ranges

end P196.Direct196Nongrowth.HighSeventeenZeroNextNineContinuation
