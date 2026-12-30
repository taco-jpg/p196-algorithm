import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
A SAME-history zero-arm transition under the original full32 guards plus
d (i+1)=9. This file supplies transition ports only; it makes no original196,
physical realization or global P196 closure claim.
The public proof contains no arithmetic solver call. New arithmetic is isolated
in opaque scalar Nat lemmas, with no new later residue or guard premise.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroNextNinePorts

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

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
  omega

private theorem scalar_nongrowing_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind := scalar_growing_index L i hi0 hi
  rw [hind] at he
  exact he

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

private theorem scalar_future_indices (N i : Nat)
    (hi : 0 < i) (hRoom : i+1 < N) :
    i-1 < N ∧ i < N ∧ i < N+1 ∧ i-1 < N+1 ∧ i-1+1=i := by
  omega

private theorem small_current_zero_d (u dl db dn : Nat)
    (hLow : 10*dl≤0+1) (hNextBit : dn≤1)
    (hBack : 10*db≤0+dn)
    (hMap : u+10*(dl+db)=2*0+1+dn) :
    dl=0 ∧ db=0 ∧ u=1+dn := by
  have hDL : dl=0 := by omega
  have hDB : db=0 := by omega
  exact ⟨hDL,hDB,by omega⟩

private theorem small_first_u_low (u b c : Nat)
    (hU : u=1+b) (hBit : b≤1) (hLow : 10*c≤u+0) :
    c=0 := by
  omega

private theorem small_nine_low_zero (c : Nat)
    (hLow : 10*c≤9+0) : c=0 := by
  omega

private theorem small_zero_back_nine_step (u n : Nat)
    (hUpper : 9+n≤10*0+9)
    (hMap : u+10*(0+0)=2*9+0+n) :
    n=0 ∧ u=18 := by
  have hN : n=0 := by omega
  exact ⟨hN,by omega⟩

private theorem small_eighteen_back_one (b n : Nat)
    (hBit : b≤1) (hUpper : 18+n≤10*b+9) :
    b=1 := by
  omega

private theorem small_one_u_to_three (r : Nat)
    (hMap : r+10*(0+0)=2*1+0+1) : r=3 := by
  omega

private theorem small_three_r_to_q (q c b : Nat)
    (hBit : b≤1) (hLow : 10*c≤3+1)
    (hMap : q+10*(c+0)=2*3+1+b) :
    q=7 ∨ q=8 := by
  have hC : c=0 := by omega
  omega

private theorem small_seventeen_back_one (b n : Nat)
    (hBit : b≤1) (hUpper : 17+n≤10*b+9) :
    b=1 := by
  omega

private theorem small_q_growth_lower (q s c b : Nat)
    (hQ : q=7 ∨ q=8) (hLow : 10*c≤q+1)
    (hMap : s+10*(c+1)=q+17+1+b) :
    c=0 ∧ 15≤s := by
  have hC : c=0 := by omega
  exact ⟨hC,by omega⟩

private theorem small_high_s_back_one (s b n : Nat)
    (hS : 15≤s) (hBit : b≤1) (hUpper : s+n≤10*b+9) :
    b=1 := by
  omega

private theorem small_previous_guard (b : Nat)
    (hGuard : 2*(1+1)+(1+b)≤5) : b=0 := by
  omega

private theorem small_zero_back_v_upper (v n : Nat)
    (hUpper : v+n≤10*0+9) : v≤9 := by
  omega

private theorem small_high_s_low_one (s c : Nat)
    (hS : 15≤s) (hBit : c≤1) (hUpper : s+1≤10*c+9) :
    c=1 := by
  omega

private theorem small_s_v_gap (s v b : Nat)
    (hS : 15≤s) (hV : v≤9)
    (hMap : v+10*(1+1)=2*s+1+b) : False := by
  omega

private theorem small_nonzero_bit (b : Nat)
    (hBit : b≤1) (hNonzero : b≠0) : b=1 := by
  omega

private theorem small_one_back_nine_step (n : Nat)
    (hBit : n≤1) (hLower : 10*1≤9+n) : n=1 := by
  omega

private theorem small_one_d_next_map (u : Nat)
    (hMap : u+10*(0+1)=2*9+0+1) : u=9 := by
  omega

theorem high_seventeen_zero_next_nine_ports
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
    (hNextNine : d (i+1)=9) :
    u i=2 ∧ u (i+1)=9 ∧
    backCarry d N (i+1)=1 ∧ backCarry d N (i+2)=1 ∧
    carry d (i+1)=0 ∧ carry d (i+2)=0 ∧
    carry u (i+1)=0 ∧ carry u (i+2)=0 := by
  rcases scalar_future_indices N i hi hRoom with
    ⟨hPrevN,hIN,hIS,_hPrevS,hPred⟩
  rcases hLow with
    ⟨hDL0,hUL0,hRL0,hQL0,hSL0,hSPrevLow,hVPrevLow⟩
  rcases hBack with ⟨hUB0,hRB0⟩
  have _hRetainedResidue := hResidue
  have hDI := column_constraints d N i hd hIN
  have hDNext := column_constraints d N (i+1) hd hRoom
  have hUI := column_constraints u N i hu hIN
  have hUNext := column_constraints u N (i+1) hu hRoom
  have hRI := column_constraints r N i hr hIN
  have hQI := column_constraints q N i hq hIN
  have hSI := column_constraints s (N+1) i hs hIS
  have hVI := column_constraints v (N+1) i hv hIS
  have hQPrev := column_constraints q N (i-1) hq hPrevN
  rw [hPred] at hQPrev
  have hDMap := nongrowing_balance d N i hd hIN hDNG
  rw [hDU i hIN] at hDMap
  have hDNextMap := nongrowing_balance d N (i+1) hd hRoom hDNG
  rw [hDU (i+1) hRoom] at hDNextMap
  have hUMap := nongrowing_balance u N i hu hIN hUNG
  rw [hUR i hIN] at hUMap
  have hRMap := nongrowing_balance r N i hr hIN hRNG
  rw [hRQ i hIN] at hRMap
  have hQMap := growing_balance q N i hq hi hIN hQG
  rw [hQS i hIN] at hQMap
  have hSMap := nongrowing_balance s (N+1) i hs hIS hSNG
  rw [hSV i hIS] at hSMap

  rcases small_current_zero_d
      (u i) (carry d (i+1)) (backCarry d N i) (backCarry d N (i+1))
      (by simpa only [hDi,hDL0] using hDI.2.2.2.2.2.1)
      hDI.2.2.2.2.1
      (by simpa only [hDi] using hDI.2.2.2.2.2.2.2.1)
      (by simpa only [hDi,hDL0] using hDMap) with
    ⟨hDL1,_hDB0,hUFirst⟩
  have hUL1 : carry u (i+1)=0 :=
    small_first_u_low (u i) (backCarry d N (i+1)) (carry u (i+1))
      hUFirst hDI.2.2.2.2.1
      (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
  have hDL2 : carry d (i+2)=0 :=
    small_nine_low_zero (carry d (i+2))
      (by simpa only [hNextNine,hDL1] using hDNext.2.2.2.2.2.1)
  have hQBPrev : backCarry q N (i-1)=1 :=
    small_seventeen_back_one (backCarry q N (i-1)) (backCarry q N i)
      hQPrev.2.2.2.1
      (by simpa only [hPrev.1] using hQPrev.2.2.2.2.2.2.2.2)

  have hDB1Nonzero : backCarry d N (i+1)≠0 := by
    intro hDB1Zero
    have hUOne : u i=1 := by
      simpa only [hDB1Zero,Nat.add_zero] using hUFirst
    rcases small_zero_back_nine_step (u (i+1)) (backCarry d N (i+2))
        (by simpa only [hNextNine,hDB1Zero] using hDNext.2.2.2.2.2.2.2.2)
        (by simpa only [hNextNine,hDL1,hDL2,hDB1Zero] using hDNextMap) with
      ⟨_hDB2Zero,hUNext18⟩
    have hUB1 : backCarry u N (i+1)=1 :=
      small_eighteen_back_one (backCarry u N (i+1)) (backCarry u N (i+2))
        hUNext.2.2.2.1
        (by simpa only [hUNext18] using hUNext.2.2.2.2.2.2.2.2)
    have hRThree : r i=3 :=
      small_one_u_to_three (r i)
        (by simpa only [hUOne,hUL0,hUL1,hUB0,hUB1] using hUMap)
    have hQCases : q i=7 ∨ q i=8 :=
      small_three_r_to_q (q i) (carry r (i+1)) (backCarry r N (i+1))
        hRI.2.2.2.2.1
        (by simpa only [hRThree,hRL0] using hRI.2.2.2.2.2.1)
        (by simpa only [hRThree,hRL0,hRB0] using hRMap)
    rcases small_q_growth_lower (q i) (s i) (carry q (i+1)) (backCarry q N i)
        hQCases
        (by simpa only [hQL0] using hQI.2.2.2.2.2.1)
        (by simpa only [hPrev.1,hQL0,hQBPrev] using hQMap) with
      ⟨_hQL1Zero,hSAtLeast15⟩
    have hSB0 : backCarry s (N+1) i=1 :=
      small_high_s_back_one (s i) (backCarry s (N+1) i) (backCarry s (N+1) (i+1))
        hSAtLeast15 hSI.2.2.2.1 hSI.2.2.2.2.2.2.2.2
    have hVB0 : backCarry v (N+1) i=0 :=
      small_previous_guard (backCarry v (N+1) i)
        (by simpa only [hSPrevLow,hVPrevLow,hSB0] using hGuardPrev)
    have hVAtMost9 : v i≤9 :=
      small_zero_back_v_upper (v i) (backCarry v (N+1) (i+1))
        (by simpa only [hVB0] using hVI.2.2.2.2.2.2.2.2)
    have hSL1 : carry s (i+1)=1 :=
      small_high_s_low_one (s i) (carry s (i+1))
        hSAtLeast15 hSI.2.2.1
        (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
    exact small_s_v_gap (s i) (v i) (backCarry s (N+1) (i+1))
      hSAtLeast15 hVAtMost9
      (by simpa only [hSL0,hSL1,hSB0] using hSMap)

  have hDB1 : backCarry d N (i+1)=1 :=
    small_nonzero_bit (backCarry d N (i+1)) hDI.2.2.2.2.1 hDB1Nonzero
  have hUTwo : u i=2 := by
    simpa only [hDB1] using hUFirst
  have hDB2 : backCarry d N (i+2)=1 :=
    small_one_back_nine_step (backCarry d N (i+2)) hDNext.2.2.2.2.1
      (by simpa only [hNextNine,hDB1] using hDNext.2.2.2.2.2.2.2.1)
  have hUNextNine : u (i+1)=9 :=
    small_one_d_next_map (u (i+1))
      (by simpa only [hNextNine,hDL1,hDL2,hDB1,hDB2] using hDNextMap)
  have hUL2 : carry u (i+2)=0 :=
    small_nine_low_zero (carry u (i+2))
      (by simpa only [hUNextNine,hUL1] using hUNext.2.2.2.2.2.1)
  exact ⟨hUTwo,hUNextNine,hDB1,hDB2,hDL1,hDL2,hUL1,hUL2⟩

#print axioms high_seventeen_zero_next_nine_ports

end P196.Direct196Nongrowth.HighSeventeenZeroNextNinePorts
