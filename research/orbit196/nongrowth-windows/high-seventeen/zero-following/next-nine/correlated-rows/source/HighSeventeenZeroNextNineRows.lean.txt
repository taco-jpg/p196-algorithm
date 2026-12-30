import P196.Direct196Nongrowth.HighSeventeenZeroNextNinePorts

/-!
SOURCE_ONLY_UNCOMPILED.
Imported SAME-history refinement of the full33 zero-next9 transition ports.
The public binder list is literal, with no added later residue or guard.
Three correlated r/q/s rows, their current v values, and the guard at i are
derived. The guard at i+1 is deliberately not a conclusion of this theorem.
No original196 realization or global P196 closure claim is made.
Arithmetic is isolated in opaque scalar lemmas. The public proof and the
multi-value S/V assembly lemmas contain no arithmetic solver or unfold call.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows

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

private theorem scalar_corridor_indices (L i : Nat) (hRoom : i+1 < L) :
    i < L ∧ i+1 < L ∧ i < L+1 ∧ i+1 < L+1 ∧
    i < L+2 ∧ i+1 < L+2 ∧ 0 < i+1 ∧ (i+1)-1=i := by
  omega

private theorem small_bit_cases (b : Nat) (hBit : b≤1) : b=0 ∨ b=1 := by
  omega

private theorem small_u_two_r (r b : Nat)
    (hMap : r+10*(0+0)=2*2+0+b) : r=4+b := by
  omega

private theorem small_r_low_zero (r b c : Nat)
    (hR : r=4+b) (hBit : b≤1) (hLow : 10*c≤r+1) : c=0 := by
  omega

private theorem small_r_current_q (q r b : Nat)
    (hMap : q+10*(0+0)=2*r+1+b) : q=2*r+1+b := by
  omega

private theorem small_seventeen_previous_back (b n : Nat)
    (hBit : b≤1) (hUpper : 17+n≤10*b+9) : b=1 := by
  omega

private theorem small_current_q_ports (q s c b n : Nat)
    (hQ : q=10 ∨ q=11 ∨ q=12)
    (hLowBit : c≤1) (hLowUpper : q+1≤10*c+9)
    (hBackBit : b≤1) (hBackUpper : q+n≤10*b+9)
    (hMap : s+10*(c+1)=q+17+1+b) :
    c=1 ∧ b=1 ∧ s+1=q := by
  rcases hQ with hQ | hQ | hQ <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem small_predecessor_value (s q n : Nat)
    (hStep : s+1=q) (hQ : q=n+1) : s=n := by
  omega

private theorem small_nine_zero_next (r n : Nat)
    (hUpper : 9+n≤10*0+9)
    (hMap : r+10*(0+0)=2*9+0+n) :
    n=0 ∧ r=18 := by
  have hN : n=0 := by omega
  exact ⟨hN,by omega⟩

private theorem small_eighteen_back_one (b n : Nat)
    (hBit : b≤1) (hUpper : 18+n≤10*b+9) : b=1 := by
  omega

private theorem small_eighteen_low_one (c : Nat)
    (hBit : c≤1) (hUpper : 18+0≤10*c+9) : c=1 := by
  omega

private theorem small_eighteen_r_next_q (q n : Nat)
    (hBit : n≤1) (hMap : q+10*(1+1)=2*18+0+n) :
    q=16 ∨ q=17 := by
  omega

private theorem small_first_next_q_ports (q c b n : Nat)
    (hQ : q=16 ∨ q=17)
    (hLowBit : c≤1) (hLowUpper : q+1≤10*c+9)
    (hBackBit : b≤1) (hBackUpper : q+n≤10*b+9) :
    c=1 ∧ b=1 := by
  rcases hQ with hQ | hQ <;> constructor <;> omega

private theorem small_first_next_s (q s : Nat)
    (hQ : q=16 ∨ q=17)
    (hMap : s+10*(1+1)=q+10+1+1) :
    (s=8 ∨ s=9) ∧ q=s+8 := by
  rcases hQ with hQ | hQ <;> constructor <;> omega

private theorem small_nine_low_zero (c : Nat)
    (hLower : 10*c≤9+0) : c=0 := by
  omega

private theorem small_nine_one_next (r n : Nat)
    (hBit : n≤1) (hLower : 10*1≤9+n)
    (hMap : r+10*(0+1)=2*9+0+n) :
    n=1 ∧ r=9 := by
  have hN : n=1 := by omega
  exact ⟨hN,by omega⟩

private theorem small_nine_reflect_zero (n : Nat)
    (hUpper : 9+n≤10*0+9) : n=0 := by
  omega

private theorem small_nine_reflect_one (n : Nat)
    (hBit : n≤1) (hLower : 10*1≤9+n) : n=1 := by
  omega

private theorem small_nine_r_zero_next_q (q : Nat)
    (hMap : q+10*(0+0)=2*9+0+0) : q=18 := by
  omega

private theorem small_nine_r_one_next_q (q : Nat)
    (hMap : q+10*(0+1)=2*9+0+1) : q=9 := by
  omega

private theorem small_eighteen_q_ports (c b n : Nat)
    (hLowBit : c≤1) (hLowUpper : 18+1≤10*c+9)
    (hBackBit : b≤1) (hBackUpper : 18+n≤10*b+9) :
    c=1 ∧ b=1 := by
  constructor <;> omega

private theorem small_second_next_s (s : Nat)
    (hMap : s+10*(1+1)=18+11+1+1) : s=11 := by
  omega

private theorem small_ten_forces_one (c : Nat)
    (hBit : c≤1) (hUpper : 9+1≤10*c+9) : c=1 := by
  omega

private theorem small_third_next_s (s b : Nat)
    (hBit : b≤1) (hMap : s+10*(1+1)=9+12+1+b) :
    s=2 ∨ s=3 := by
  omega

private theorem small_sixteen_previous_map (v b t : Nat)
    (hBit : b≤1) (hUpper : 16+t≤10*b+9)
    (hMap : v+10*(1+b)=2*16+1+t) : v=13+t := by
  have hB : b=1 := by omega
  omega

private theorem small_previous_v_low (v t c : Nat)
    (hV : v=13+t) (hTBit : t≤1) (hBit : c≤1)
    (hUpper : v+1≤10*c+9) : c=1 := by
  omega

private theorem small_eight_back_zero (b n : Nat)
    (hBit : n≤1) (hLower : 10*b≤8+n) : b=0 := by
  omega

private theorem small_two_three_back_zero (s b n : Nat)
    (hS : s=2 ∨ s=3) (hBit : n≤1)
    (hLower : 10*b≤s+n) : b=0 := by
  rcases hS with hS | hS <;> omega

private theorem small_s_nine_back_zero (b : Nat)
    (hLower : 10*b≤9+0) : b=0 := by
  omega

private theorem small_s_nine_v_nine (v : Nat)
    (hMap : v+10*(1+0)=2*9+1+0) : v=9 := by
  omega

private theorem small_s_nine_v_zero (v : Nat)
    (hMap : v+10*(1+1)=2*9+1+1) : v=0 := by
  omega

private theorem small_zero_v_back_zero (b n : Nat)
    (hBit : n≤1) (hLower : 10*b≤0+n) : b=0 := by
  omega

private theorem small_current_guard_zero (b : Nat)
    (hBit : b≤1) : 2*(1+0)+(1+b)≤5 := by
  omega

private theorem small_current_guard_one_zero :
    2*(1+1)+(1+0)≤5 := by
  omega

private theorem small_s_ten_ports (c b n : Nat)
    (hLowBit : c≤1) (hLowUpper : 10+1≤10*c+9)
    (hBackBit : b≤1) (hBackUpper : 10+n≤10*b+9) :
    c=1 ∧ b=1 := by
  constructor <;> omega

private theorem small_s_eleven_ports (c b n : Nat)
    (hLowBit : c≤1) (hLowUpper : 11+1≤10*c+9)
    (hBackBit : b≤1) (hBackUpper : 11+n≤10*b+9) :
    c=1 ∧ b=1 := by
  constructor <;> omega

private theorem small_s_ten_v_two (v : Nat)
    (hMap : v+10*(1+1)=2*10+1+1) : v=2 := by
  omega

private theorem small_s_eleven_v_small (v n : Nat)
    (hBit : n≤1) (hMap : v+10*(1+1)=2*11+1+n) : v≤8 := by
  omega

private theorem small_small_v_back_zero (v b n : Nat)
    (hV : v≤8) (hBit : n≤1) (hLower : 10*b≤v+n) : b=0 := by
  omega

private theorem small_s_eleven_v_three (v : Nat)
    (hMap : v+10*(1+1)=2*11+1+0) : v=3 := by
  omega

private theorem scalar_s_nine_v_guard
    (sn v vn lc lcn b bn bnn w wn : Nat)
    (hS : ScalarColumn 9 1 lc b bn)
    (hSN : ScalarColumn sn lc lcn bn bnn)
    (hSn : sn=8 ∨ sn=9)
    (hW : w≤1) (hWN : wn≤1) (hVNLower : 10*w≤vn+wn)
    (hMap : v+10*(lc+b)=2*9+1+bn)
    (hNextMap : vn+10*(lcn+bn)=2*sn+lc+bnn) :
    ((sn=8 ∧ v=9) ∨ (sn=9 ∧ (v=0 ∨ v=9))) ∧
      2*(1+bn)+(1+w)≤5 := by
  have hLC : lc=1 :=
    small_ten_forces_one lc hS.2.2.1 hS.2.2.2.2.2.2.1
  rcases hSn with hSn8 | hSn9
  · have hBN : bn=0 :=
      small_eight_back_zero bn bnn hSN.2.2.2.2.1
        (by simpa only [hSn8] using hSN.2.2.2.2.2.2.2.1)
    have hB : b=0 :=
      small_s_nine_back_zero b
        (by simpa only [hBN] using hS.2.2.2.2.2.2.2.1)
    have hV : v=9 :=
      small_s_nine_v_nine v
        (by simpa only [hLC,hB,hBN] using hMap)
    exact ⟨Or.inl ⟨hSn8,hV⟩,
      by simpa only [hBN] using small_current_guard_zero w hW⟩
  · rcases small_bit_cases bn hS.2.2.2.2.1 with hBN0 | hBN1
    · have hB : b=0 :=
        small_s_nine_back_zero b
          (by simpa only [hBN0] using hS.2.2.2.2.2.2.2.1)
      have hV : v=9 :=
        small_s_nine_v_nine v
          (by simpa only [hLC,hB,hBN0] using hMap)
      exact ⟨Or.inr ⟨hSn9,Or.inr hV⟩,
        by simpa only [hBN0] using small_current_guard_zero w hW⟩
    · have hB : b=1 :=
        small_ten_forces_one b hS.2.2.2.1
          (by simpa only [hBN1] using hS.2.2.2.2.2.2.2.2)
      have hBNN : bnn=1 :=
        small_nine_reflect_one bnn hSN.2.2.2.2.1
          (by simpa only [hSn9,hBN1] using hSN.2.2.2.2.2.2.2.1)
      have hLCN : lcn=1 :=
        small_ten_forces_one lcn hSN.2.2.1
          (by simpa only [hSn9,hLC] using hSN.2.2.2.2.2.2.1)
      have hV : v=0 :=
        small_s_nine_v_zero v
          (by simpa only [hLC,hB,hBN1] using hMap)
      have hVN : vn=0 :=
        small_s_nine_v_zero vn
          (by simpa only [hSn9,hLC,hLCN,hBN1,hBNN] using hNextMap)
      have hWZero : w=0 :=
        small_zero_v_back_zero w wn hWN
          (by simpa only [hVN] using hVNLower)
      exact ⟨Or.inr ⟨hSn9,Or.inl hV⟩,
        by simpa only [hBN1,hWZero] using small_current_guard_one_zero⟩

private theorem scalar_s_ten_v_guard
    (v vn lc lcn b bn bnn w wn : Nat)
    (hS : ScalarColumn 10 1 lc b bn)
    (hSN : ScalarColumn 11 lc lcn bn bnn)
    (hWN : wn≤1) (hVNLower : 10*w≤vn+wn)
    (hMap : v+10*(lc+b)=2*10+1+bn)
    (hNextMap : vn+10*(lcn+bn)=2*11+lc+bnn) :
    v=2 ∧ 2*(1+bn)+(1+w)≤5 := by
  rcases small_s_ten_ports lc b bn hS.2.2.1 hS.2.2.2.2.2.2.1
      hS.2.2.2.1 hS.2.2.2.2.2.2.2.2 with ⟨hLC,hB⟩
  rcases small_s_eleven_ports lcn bn bnn hSN.2.2.1
      (by simpa only [hLC] using hSN.2.2.2.2.2.2.1)
      hSN.2.2.2.1 hSN.2.2.2.2.2.2.2.2 with ⟨hLCN,hBN⟩
  have hV : v=2 :=
    small_s_ten_v_two v
      (by simpa only [hLC,hB,hBN] using hMap)
  have hVNSmall : vn≤8 :=
    small_s_eleven_v_small vn bnn hSN.2.2.2.2.1
      (by simpa only [hLC,hLCN,hBN] using hNextMap)
  have hWZero : w=0 := small_small_v_back_zero vn w wn hVNSmall hWN hVNLower
  exact ⟨hV,by simpa only [hBN,hWZero] using small_current_guard_one_zero⟩

private theorem scalar_s_eleven_v_guard
    (sn v lc lcn b bn bnn w : Nat)
    (hS : ScalarColumn 11 1 lc b bn)
    (hSN : ScalarColumn sn lc lcn bn bnn)
    (hSn : sn=2 ∨ sn=3) (hW : w≤1)
    (hMap : v+10*(lc+b)=2*11+1+bn) :
    v=3 ∧ 2*(1+bn)+(1+w)≤5 := by
  rcases small_s_eleven_ports lc b bn hS.2.2.1 hS.2.2.2.2.2.2.1
      hS.2.2.2.1 hS.2.2.2.2.2.2.2.2 with ⟨hLC,hB⟩
  have hBN : bn=0 :=
    small_two_three_back_zero sn bn bnn hSn hSN.2.2.2.2.1
      hSN.2.2.2.2.2.2.2.1
  have hV : v=3 :=
    small_s_eleven_v_three v
      (by simpa only [hLC,hB,hBN] using hMap)
  exact ⟨hV,by simpa only [hBN] using small_current_guard_zero w hW⟩

private theorem scalar_nine_v_union (sn v : Nat)
    (hV : (sn=8 ∧ v=9) ∨ (sn=9 ∧ (v=0 ∨ v=9))) :
    v=0 ∨ v=2 ∨ v=3 ∨ v=9 := by
  rcases hV with ⟨_hSn,hV⟩ | ⟨_hSn,hV | hV⟩
  · exact Or.inr (Or.inr (Or.inr hV))
  · exact Or.inl hV
  · exact Or.inr (Or.inr (Or.inr hV))

theorem high_seventeen_zero_next_nine_correlated_rows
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
    carry v i=1 ∧
    (v i=0 ∨ v i=2 ∨ v i=3 ∨ v i=9) ∧
    (2*(carry s i+backCarry s (N+1) (i+1))+
      (carry v i+backCarry v (N+1) (i+1))≤5) ∧
    ((r i=4 ∧ q i=10 ∧ s i=9 ∧ r (i+1)=18 ∧
      (q (i+1)=16 ∨ q (i+1)=17) ∧
      (s (i+1)=8 ∨ s (i+1)=9) ∧
      q (i+1)=s (i+1)+8 ∧
      ((s (i+1)=8 ∧ v i=9) ∨
        (s (i+1)=9 ∧ (v i=0 ∨ v i=9)))) ∨
     (r i=5 ∧ q i=11 ∧ s i=10 ∧ r (i+1)=9 ∧
      q (i+1)=18 ∧ s (i+1)=11 ∧ v i=2) ∨
     (r i=5 ∧ q i=12 ∧ s i=11 ∧ r (i+1)=9 ∧
      q (i+1)=9 ∧ (s (i+1)=2 ∨ s (i+1)=3) ∧ v i=3)) := by
  rcases P196.Direct196Nongrowth.HighSeventeenZeroNextNinePorts.high_seventeen_zero_next_nine_ports
      d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG
      hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue hNextNine with
    ⟨hUTwo,hUNextNine,_hDB1,_hDB2,_hDL1,_hDL2,hUL1,hUL2⟩
  rcases scalar_future_indices N i hi hRoom with
    ⟨hPrevN,hIN,hIS,hPrevS,hPred⟩
  rcases scalar_corridor_indices N i hRoom with
    ⟨_hINAgain,_hNextN,_hISAgain,hNextS,_hIWide,_hNextWide,hNextPositive,hNextPred⟩
  rcases hLow with
    ⟨_hDL0,hUL0,hRL0,hQL0,hSL0,hSPrevLow,hVPrevLow⟩
  rcases hBack with ⟨hUB0,hRB0⟩
  have hUNext := column_constraints u N (i+1) hu hRoom
  have hRI := column_constraints r N i hr hIN
  have hRNext := column_constraints r N (i+1) hr hRoom
  have hQI := column_constraints q N i hq hIN
  have hQNext := column_constraints q N (i+1) hq hRoom
  have hSI := column_constraints s (N+1) i hs hIS
  have hSNext := column_constraints s (N+1) (i+1) hs hNextS
  have hVNext := column_constraints v (N+1) (i+1) hv hNextS
  have hQPrev := column_constraints q N (i-1) hq hPrevN
  rw [hPred] at hQPrev
  have hSPrev := column_constraints s (N+1) (i-1) hs hPrevS
  rw [hPred] at hSPrev
  have hVPrev := column_constraints v (N+1) (i-1) hv hPrevS
  rw [hPred] at hVPrev
  have hUMap := nongrowing_balance u N i hu hIN hUNG
  rw [hUR i hIN] at hUMap
  have hUNextMap := nongrowing_balance u N (i+1) hu hRoom hUNG
  rw [hUR (i+1) hRoom] at hUNextMap
  have hRMap := nongrowing_balance r N i hr hIN hRNG
  rw [hRQ i hIN] at hRMap
  have hRNextMap := nongrowing_balance r N (i+1) hr hRoom hRNG
  rw [hRQ (i+1) hRoom] at hRNextMap
  have hQMap := growing_balance q N i hq hi hIN hQG
  rw [hQS i hIN] at hQMap
  have hQNextMap := growing_balance q N (i+1) hq hNextPositive hRoom hQG
  rw [hQS (i+1) hRoom] at hQNextMap
  simp only [hNextPred] at hQNextMap
  have hSMap := nongrowing_balance s (N+1) i hs hIS hSNG
  rw [hSV i hIS] at hSMap
  have hSNextMap := nongrowing_balance s (N+1) (i+1) hs hNextS hSNG
  rw [hSV (i+1) hNextS] at hSNextMap
  have hSPrevMap := nongrowing_balance s (N+1) (i-1) hs hPrevS hSNG
  rw [hSV (i-1) hPrevS,hPred] at hSPrevMap

  have hRFormula : r i=4+backCarry u N (i+1) :=
    small_u_two_r (r i) (backCarry u N (i+1))
      (by simpa only [hUTwo,hUL0,hUL1,hUB0] using hUMap)
  have hRL1 : carry r (i+1)=0 :=
    small_r_low_zero (r i) (backCarry u N (i+1)) (carry r (i+1))
      hRFormula hUNext.2.2.2.1
      (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
  have hQFormula : q i=2*r i+1+backCarry r N (i+1) :=
    small_r_current_q (q i) (r i) (backCarry r N (i+1))
      (by simpa only [hRL0,hRL1,hRB0] using hRMap)
  have hQBPrev : backCarry q N (i-1)=1 :=
    small_seventeen_previous_back (backCarry q N (i-1)) (backCarry q N i)
      hQPrev.2.2.2.1
      (by simpa only [hPrev.1] using hQPrev.2.2.2.2.2.2.2.2)
  have hVPrevFormula : v (i-1)=13+backCarry s (N+1) i :=
    small_sixteen_previous_map (v (i-1))
      (backCarry s (N+1) (i-1)) (backCarry s (N+1) i)
      hSPrev.2.2.2.1
      (by simpa only [hPrev.2] using hSPrev.2.2.2.2.2.2.2.2)
      (by simpa only [hPrev.2,hSL0,hSPrevLow] using hSPrevMap)
  have hVL0 : carry v i=1 :=
    small_previous_v_low (v (i-1)) (backCarry s (N+1) i) (carry v i)
      hVPrevFormula hSPrev.2.2.2.2.1 hVPrev.2.2.1
      (by simpa only [hVPrevLow] using hVPrev.2.2.2.2.2.2.1)

  rcases small_bit_cases (backCarry u N (i+1)) hUNext.2.2.2.1 with hUBNext0 | hUBNext1
  · have hRFour : r i=4 := by
      simpa only [hUBNext0] using hRFormula
    rcases small_nine_zero_next (r (i+1)) (backCarry u N (i+2))
        (by simpa only [hUNextNine,hUBNext0] using hUNext.2.2.2.2.2.2.2.2)
        (by simpa only [hUNextNine,hUL1,hUL2,hUBNext0] using hUNextMap) with
      ⟨_hUBSecond0,hRNext18⟩
    have hRBNext1 : backCarry r N (i+1)=1 :=
      small_eighteen_back_one (backCarry r N (i+1)) (backCarry r N (i+2))
        hRNext.2.2.2.1
        (by simpa only [hRNext18] using hRNext.2.2.2.2.2.2.2.2)
    have hQTen : q i=10 := by
      simpa only [hRFour,hRBNext1] using hQFormula
    rcases small_current_q_ports (q i) (s i) (carry q (i+1))
        (backCarry q N i) (backCarry q N (i+1))
        (Or.inl hQTen) hQI.2.2.1
        (by simpa only [hQL0] using hQI.2.2.2.2.2.2.1)
        hQI.2.2.2.1 hQI.2.2.2.2.2.2.2.2
        (by simpa only [hPrev.1,hQL0,hQBPrev] using hQMap) with
      ⟨hQL1,hQB0One,hSPlus⟩
    have hSNine : s i=9 := small_predecessor_value (s i) (q i) 9 hSPlus hQTen
    have hRL2 : carry r (i+2)=1 :=
      small_eighteen_low_one (carry r (i+2)) hRNext.2.2.1
        (by simpa only [hRNext18,hRL1] using hRNext.2.2.2.2.2.2.1)
    have hQNextCases : q (i+1)=16 ∨ q (i+1)=17 :=
      small_eighteen_r_next_q (q (i+1)) (backCarry r N (i+2)) hRNext.2.2.2.2.1
        (by simpa only [hRNext18,hRL1,hRL2,hRBNext1] using hRNextMap)
    rcases small_first_next_q_ports (q (i+1)) (carry q (i+2))
        (backCarry q N (i+1)) (backCarry q N (i+2))
        hQNextCases hQNext.2.2.1
        (by simpa only [hQL1] using hQNext.2.2.2.2.2.2.1)
        hQNext.2.2.2.1 hQNext.2.2.2.2.2.2.2.2 with
      ⟨hQL2,hQBNext1⟩
    rcases small_first_next_s (q (i+1)) (s (i+1)) hQNextCases
        (by simpa only [hQTen,hQL1,hQL2,hQB0One,hQBNext1] using hQNextMap) with
      ⟨hSNextCases,hQSNext⟩
    rcases scalar_s_nine_v_guard
        (s (i+1)) (v i) (v (i+1)) (carry s (i+1)) (carry s (i+2))
        (backCarry s (N+1) i) (backCarry s (N+1) (i+1)) (backCarry s (N+1) (i+2))
        (backCarry v (N+1) (i+1)) (backCarry v (N+1) (i+2))
        (by simpa only [hSNine,hSL0] using hSI)
        hSNext hSNextCases hVNext.2.2.2.1 hVNext.2.2.2.2.1
        hVNext.2.2.2.2.2.2.2.1
        (by simpa only [hSNine,hSL0] using hSMap) hSNextMap with
      ⟨hVCases,hGuard⟩
    exact ⟨hVL0,scalar_nine_v_union (s (i+1)) (v i) hVCases,
      by simpa only [hSL0,hVL0] using hGuard,
      Or.inl ⟨hRFour,hQTen,hSNine,hRNext18,hQNextCases,hSNextCases,hQSNext,hVCases⟩⟩
  · have hRFive : r i=5 := by
      simpa only [hUBNext1] using hRFormula
    rcases small_nine_one_next (r (i+1)) (backCarry u N (i+2))
        hUNext.2.2.2.2.1
        (by simpa only [hUNextNine,hUBNext1] using hUNext.2.2.2.2.2.2.2.1)
        (by simpa only [hUNextNine,hUL1,hUL2,hUBNext1] using hUNextMap) with
      ⟨_hUBSecond1,hRNextNine⟩
    have hRL2 : carry r (i+2)=0 :=
      small_nine_low_zero (carry r (i+2))
        (by simpa only [hRNextNine,hRL1] using hRNext.2.2.2.2.2.1)
    rcases small_bit_cases (backCarry r N (i+1)) hRNext.2.2.2.1 with hRBNext0 | hRBNext1
    · have hRBSecond0 : backCarry r N (i+2)=0 :=
        small_nine_reflect_zero (backCarry r N (i+2))
          (by simpa only [hRNextNine,hRBNext0] using hRNext.2.2.2.2.2.2.2.2)
      have hQEleven : q i=11 := by
        simpa only [hRFive,hRBNext0] using hQFormula
      have hQNext18 : q (i+1)=18 :=
        small_nine_r_zero_next_q (q (i+1))
          (by simpa only [hRNextNine,hRL1,hRL2,hRBNext0,hRBSecond0] using hRNextMap)
      rcases small_current_q_ports (q i) (s i) (carry q (i+1))
          (backCarry q N i) (backCarry q N (i+1))
          (Or.inr (Or.inl hQEleven)) hQI.2.2.1
          (by simpa only [hQL0] using hQI.2.2.2.2.2.2.1)
          hQI.2.2.2.1 hQI.2.2.2.2.2.2.2.2
          (by simpa only [hPrev.1,hQL0,hQBPrev] using hQMap) with
        ⟨hQL1,hQB0One,hSPlus⟩
      have hSTen : s i=10 := small_predecessor_value (s i) (q i) 10 hSPlus hQEleven
      rcases small_eighteen_q_ports (carry q (i+2))
          (backCarry q N (i+1)) (backCarry q N (i+2))
          hQNext.2.2.1
          (by simpa only [hQNext18,hQL1] using hQNext.2.2.2.2.2.2.1)
          hQNext.2.2.2.1
          (by simpa only [hQNext18] using hQNext.2.2.2.2.2.2.2.2) with
        ⟨hQL2,hQBNext1⟩
      have hSNextEleven : s (i+1)=11 :=
        small_second_next_s (s (i+1))
          (by simpa only [hQNext18,hQEleven,hQL1,hQL2,hQB0One,hQBNext1] using hQNextMap)
      rcases scalar_s_ten_v_guard
          (v i) (v (i+1)) (carry s (i+1)) (carry s (i+2))
          (backCarry s (N+1) i) (backCarry s (N+1) (i+1)) (backCarry s (N+1) (i+2))
          (backCarry v (N+1) (i+1)) (backCarry v (N+1) (i+2))
          (by simpa only [hSTen,hSL0] using hSI)
          (by simpa only [hSNextEleven] using hSNext)
          hVNext.2.2.2.2.1 hVNext.2.2.2.2.2.2.2.1
          (by simpa only [hSTen,hSL0] using hSMap)
          (by simpa only [hSNextEleven] using hSNextMap) with
        ⟨hVTwo,hGuard⟩
      exact ⟨hVL0,Or.inr (Or.inl hVTwo),
        by simpa only [hSL0,hVL0] using hGuard,
        Or.inr (Or.inl ⟨hRFive,hQEleven,hSTen,hRNextNine,hQNext18,hSNextEleven,hVTwo⟩)⟩
    · have hRBSecond1 : backCarry r N (i+2)=1 :=
        small_nine_reflect_one (backCarry r N (i+2)) hRNext.2.2.2.2.1
          (by simpa only [hRNextNine,hRBNext1] using hRNext.2.2.2.2.2.2.2.1)
      have hQTwelve : q i=12 := by
        simpa only [hRFive,hRBNext1] using hQFormula
      have hQNextNine : q (i+1)=9 :=
        small_nine_r_one_next_q (q (i+1))
          (by simpa only [hRNextNine,hRL1,hRL2,hRBNext1,hRBSecond1] using hRNextMap)
      rcases small_current_q_ports (q i) (s i) (carry q (i+1))
          (backCarry q N i) (backCarry q N (i+1))
          (Or.inr (Or.inr hQTwelve)) hQI.2.2.1
          (by simpa only [hQL0] using hQI.2.2.2.2.2.2.1)
          hQI.2.2.2.1 hQI.2.2.2.2.2.2.2.2
          (by simpa only [hPrev.1,hQL0,hQBPrev] using hQMap) with
        ⟨hQL1,hQB0One,hSPlus⟩
      have hSEleven : s i=11 := small_predecessor_value (s i) (q i) 11 hSPlus hQTwelve
      have hQL2 : carry q (i+2)=1 :=
        small_ten_forces_one (carry q (i+2)) hQNext.2.2.1
          (by simpa only [hQNextNine,hQL1] using hQNext.2.2.2.2.2.2.1)
      have hSNextCases : s (i+1)=2 ∨ s (i+1)=3 :=
        small_third_next_s (s (i+1)) (backCarry q N (i+1)) hQNext.2.2.2.1
          (by simpa only [hQNextNine,hQTwelve,hQL1,hQL2,hQB0One] using hQNextMap)
      rcases scalar_s_eleven_v_guard
          (s (i+1)) (v i) (carry s (i+1)) (carry s (i+2))
          (backCarry s (N+1) i) (backCarry s (N+1) (i+1)) (backCarry s (N+1) (i+2))
          (backCarry v (N+1) (i+1))
          (by simpa only [hSEleven,hSL0] using hSI)
          hSNext hSNextCases hVNext.2.2.2.1
          (by simpa only [hSEleven,hSL0] using hSMap) with
        ⟨hVThree,hGuard⟩
      exact ⟨hVL0,Or.inr (Or.inr (Or.inl hVThree)),
        by simpa only [hSL0,hVL0] using hGuard,
        Or.inr (Or.inr ⟨hRFive,hQTwelve,hSEleven,hRNextNine,hQNextNine,hSNextCases,hVThree⟩)⟩

#print axioms high_seventeen_zero_next_nine_correlated_rows

end P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows
