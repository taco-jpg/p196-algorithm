import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED.
The literal joint56 frame plus Q_(i+1)=11 and the explicit SAME following
DoubleLowGuard at T=i+3. This is the complementary B branch.
All twelve necessary D/U/R/Q/S rows remain correlated. Both S_T=9
reflected-carry profiles remain explicit. F9 translation and extra room
are conditional; no additional F18 room or actual occurrence is asserted.
No guard at T+1 is assumed or concluded.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation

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

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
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

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind := scalar_growing_index L i hi0 hi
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

private theorem scalar_future_indices (L i : Nat) (_h : i+1<L) :
    0<i+1 ∧ i+1<L+3 ∧ i+2<L+3 ∧ i+3<L+3 ∧
    i+1<L+4 ∧ i+2<L+4 ∧ i+3<L+4 ∧
    0<i+3 ∧ (i+3)-1=i+2 := by
  omega

private theorem small_ten_eleven_false (x : Nat)
    (hTen : x=10) (hEleven : x=11) : False := by
  omega

private theorem small_nine_eighteen_false (x : Nat)
    (hNine : x=9) (hEighteen : x=18) : False := by
  omega

private theorem small_b_residual (x : Nat)
    (hRange : x=9 ∨ (14≤x ∧ x≤17))
    (hForbidden : ¬(x=9 ∨ x=14)) : x=15 ∨ x=16 ∨ x=17 := by
  omega

private theorem small_b_lower (x : Nat)
    (hCases : x=15 ∨ x=16 ∨ x=17) : 15≤x := by
  omega

private theorem small_large_low_one (x l c : Nat)
    (hX : 10≤x) (hBit : c≤1) (hUpper : x+l≤10*c+9) : c=1 := by
  omega

private theorem small_large_back_one (x b n : Nat)
    (hX : 10≤x) (hBit : b≤1) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_low_zero (x c : Nat)
    (hX : x≤9) (hLow : 10*c≤x+0) : c=0 := by
  omega

private theorem small_small_low_zero (x l c : Nat)
    (hX : x≤4) (hL : l≤1) (hLow : 10*c≤x+l) : c=0 := by
  omega

private theorem small_small_back_zero (x b n : Nat)
    (hX : x≤4) (hN : n≤1) (hLow : 10*b≤x+n) : b=0 := by
  omega

private theorem small_five_low_zero (c : Nat)
    (hLow : 10*c≤5+1) : c=0 := by
  omega

private theorem small_v_next (x b : Nat)
    (hB : b≤1) (hMap : x+10*(1+1)=2*11+1+b) :
    x=3+b ∧ 3≤x ∧ x≤4 := by
  constructor <;> omega

private theorem small_d_u_lower (x y b : Nat)
    (hX : 15≤x) (hMap : y+20=2*x+b) : 10≤y := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_u_upper (u r b : Nat)
    (hR : r≤9) (hMap : r+20=2*u+b) : u≤14 := by
  omega

private theorem small_twenty_window (x y b : Nat)
    (hB : b≤1) (hMap : y+20=2*x+b) :
    2*x≤y+20 ∧ y+20≤2*x+1 := by
  constructor <;> omega

private theorem small_zero_window (x y b : Nat)
    (hB : b≤1) (hMap : y=2*x+b) :
    2*x≤y ∧ y≤2*x+1 := by
  constructor <;> omega

private theorem small_guard_low_one (x b c : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard x (1+b) c) :
    x%5≠2 ∧ x%5≠3 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  constructor <;> intro hBad <;> omega

private theorem small_q_s_guarded (q s c b n : Nat)
    (hQ : q≤18) (hC : c≤1) (hB : b≤1) (hN : n≤1)
    (hLow : 10*c≤q+1) (hHigh : q+1≤10*c+9)
    (hBack : 10*b≤q+n) (hBackHigh : q+n≤10*b+9)
    (hMap : s+10*(c+1)=q+18+1+b)
    (hTwo : s%5≠2) (hThree : s%5≠3) :
    b=c ∧ s+9*c=q+9 ∧ (q=9 → n=1) ∧
    (s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) := by
  by_cases hSmall : q≤8
  · have hCZero : c=0 := by omega
    have hBZero : b=0 := by omega
    have hS : s=q+9 := by omega
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · have hQLower : 9≤q := by omega
    have hCOne : c=1 := by omega
    have hBOne : b=1 := by
      by_cases hNine : q=9
      · have hSCases : s=8 ∨ s=9 := by omega
        have hSNine : s=9 := by omega
        omega
      · omega
    have hS : s=q := by omega
    refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem small_chain_fifteen (u r q s c : Nat)
    (hDU : 30≤u+20 ∧ u+20≤31)
    (hUR : 2*u≤r+20 ∧ r+20≤2*u+1)
    (hRQ : 2*r≤q ∧ q≤2*r+1)
    (hR : r≤9) (hC : c≤1)
    (hLow : 10*c≤q+1) (hHigh : q+1≤10*c+9)
    (hQS : s+9*c=q+9)
    (hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) :
    (u=10 ∧ ((r=0 ∧ ((q=0 ∧ s=9) ∨ (q=1 ∧ s=10))) ∨
              (r=1 ∧ q=2 ∧ s=11))) ∨
    (u=11 ∧ ((r=2 ∧ q=5 ∧ s=14) ∨
              (r=3 ∧ ((q=6 ∧ s=15) ∨ (q=7 ∧ s=16))))) := by
  rcases hS with h9 | h10 | h11 | h14 | h15 | h16 <;> omega

private theorem small_chain_sixteen (u r q s c : Nat)
    (hDU : 32≤u+20 ∧ u+20≤33)
    (hUR : 2*u≤r+20 ∧ r+20≤2*u+1)
    (hRQ : 2*r≤q ∧ q≤2*r+1)
    (hR : r≤9) (hC : c≤1)
    (hLow : 10*c≤q+1) (hHigh : q+1≤10*c+9)
    (hQS : s+9*c=q+9)
    (hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) :
    (u=12 ∧ ((r=4 ∧ q=9 ∧ s=9) ∨
              (r=5 ∧ ((q=10 ∧ s=10) ∨ (q=11 ∧ s=11))))) ∨
    (u=13 ∧ r=7 ∧ ((q=14 ∧ s=14) ∨ (q=15 ∧ s=15))) := by
  rcases hS with h9 | h10 | h11 | h14 | h15 | h16 <;> omega

private theorem small_chain_seventeen (u r q s c : Nat)
    (hDU : 34≤u+20 ∧ u+20≤35) (hU : u≤14)
    (hUR : 2*u≤r+20 ∧ r+20≤2*u+1)
    (hRQ : 2*r≤q ∧ q≤2*r+1)
    (hR : r≤9) (hC : c≤1)
    (hLow : 10*c≤q+1) (hHigh : q+1≤10*c+9)
    (hQS : s+9*c=q+9)
    (hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) :
    u=14 ∧ r=8 ∧ q=16 ∧ s=16 := by
  rcases hS with h9 | h10 | h11 | h14 | h15 | h16 <;> omega

private theorem small_s_out (s c : Nat)
    (hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16)
    (hLow : 10*c≤s+1) (hHigh : s+1≤10*c+9) : c=1 := by
  omega

private theorem small_s_nine_profile (v b n : Nat)
    (hB : b≤1) (hN : n≤1)
    (hBack : 10*b≤9+n) (hHigh : 9+n≤10*b+9)
    (hMap : v+10*(1+b)=2*9+1+n) :
    (b=0 ∧ n=0 ∧ v=9) ∨ (b=1 ∧ n=1 ∧ v=0) := by
  omega

private theorem small_guard_nine_zero (b : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard 9 (1+0) (0+b))
    (hB : b≤1) : b=1 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

private theorem small_nine_back_one (b : Nat)
    (hB : b≤1) (hHigh : 9+1≤10*b+9) : b=1 := by
  omega

private theorem small_ng_relation (x y b : Nat)
    (hMap : y+10*(1+1)=2*x+1+b) : y+19=2*x+b := by
  omega

private theorem small_small_profile (x y b : Nat)
    (hX : x=10 ∨ x=11) (hB : b≤1) (hMap : y+19=2*x+b) :
    1≤y ∧ y≤4 := by
  omega

private theorem small_large_profile (x y b : Nat)
    (hX : x=15 ∨ x=16) (hB : b≤1) (hMap : y+19=2*x+b) :
    11≤y ∧ y≤14 := by
  omega

private theorem small_v_low_one (y c : Nat)
    (hLower : 11≤y) (hUpper : y≤14)
    (hLow : 10*c≤y+0) (hHigh : y+0≤10*c+9) : c=1 := by
  omega

private theorem small_fourteen_profile (y b : Nat)
    (hB : b≤1) (hMap : y+19=2*14+b) : y=9+b := by
  omega

private theorem small_fourteen_low (b c : Nat)
    (hB : b≤1) (hLow : 10*c≤9+b+0) (hHigh : 9+b+0≤10*c+9) :
    c=b := by
  omega

private theorem small_guard_fourteen (b c : Nat)
    (hC : c≤1)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard 14 (1+b) (0+c)) :
    b=0 → c=1 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  intro hZero
  omega

private theorem small_fourteen_back (b c r : Nat)
    (hCase : b=0 → c=1) (hR : r≤1)
    (hHigh : 9+b+c≤10*r+9) : r=1 := by
  by_cases hZero : b=0
  · have hC := hCase hZero
    omega
  · omega

private theorem small_offset_fifteen_seventeen (x z : Nat)
    (hCases : x=15 ∨ x=16 ∨ x=17) (hMap : x=z+9) :
    z=6 ∨ z=7 ∨ z=8 := by
  omega

private theorem small_ten_eleven_lower (s : Nat)
    (hS : s=10 ∨ s=11) : 10≤s := by
  omega

private theorem small_fifteen_sixteen_lower (s : Nat)
    (hS : s=15 ∨ s=16) : 10≤s := by
  omega

private theorem following_sv_profiles (s v : Nat → Nat) (M T : Nat)
    (hs : Admissible M s) (hv : Admissible M v) (hRoom : T<M)
    (hSNG : carry s M=0) (hSV : nextColumns s M T=v T)
    (hSLow : carry s T=1) (hVLow : carry v T=0)
    (hS : s T=9 ∨ s T=10 ∨ s T=11 ∨ s T=14 ∨ s T=15 ∨ s T=16)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s T)
      (carry s T+backCarry s M (T+1))
      (carry v T+backCarry v M (T+1))) :
    carry s (T+1)=1 ∧
    v T+10*(1+backCarry s M T)=2*s T+1+backCarry s M (T+1) ∧
    ((s T=9 ∧ backCarry s M T=0 ∧ backCarry s M (T+1)=0 ∧
      v T=9 ∧ carry v (T+1)=0 ∧ backCarry v M T=1 ∧
      backCarry v M (T+1)=1) ∨
     (s T=9 ∧ backCarry s M T=1 ∧ backCarry s M (T+1)=1 ∧
      v T=0 ∧ carry v (T+1)=0 ∧ backCarry v M T=0) ∨
     ((s T=10 ∨ s T=11) ∧ backCarry s M T=1 ∧
      1≤v T ∧ v T≤4 ∧ carry v (T+1)=0 ∧ backCarry v M T=0) ∨
     (s T=14 ∧ backCarry s M T=1 ∧
      v T=9+backCarry s M (T+1) ∧
      carry v (T+1)=backCarry s M (T+1) ∧ backCarry v M T=1 ∧
      (backCarry s M (T+1)=0 → backCarry v M (T+1)=1)) ∨
     ((s T=15 ∨ s T=16) ∧ backCarry s M T=1 ∧
      11≤v T ∧ v T≤14 ∧ carry v (T+1)=1 ∧ backCarry v M T=1)) := by
  have hSC := column_constraints s M T hs hRoom
  have hVC := column_constraints v M T hv hRoom
  have hSOut : carry s (T+1)=1 :=
    small_s_out (s T) (carry s (T+1)) hS
      (by simpa only [hSLow] using hSC.2.2.2.2.2.1)
      (by simpa only [hSLow] using hSC.2.2.2.2.2.2.1)
  have hRawMap := nongrowing_balance s M T hs hRoom hSNG
  rw [hSV] at hRawMap
  have hMap : v T+10*(1+backCarry s M T)=
      2*s T+1+backCarry s M (T+1) := by
    simpa only [hSOut,hSLow] using hRawMap
  have hVLowBound : 10*carry v (T+1)≤v T+0 := by
    simpa only [hVLow] using hVC.2.2.2.2.2.1
  have hVHighBound : v T+0≤10*carry v (T+1)+9 := by
    simpa only [hVLow] using hVC.2.2.2.2.2.2.1
  refine ⟨hSOut,hMap,?_⟩
  rcases hS with hNine | hTen | hEleven | hFourteen | hFifteen | hSixteen
  · rcases small_s_nine_profile (v T) (backCarry s M T) (backCarry s M (T+1))
        hSC.2.2.2.1 hSC.2.2.2.2.1
        (by simpa only [hNine] using hSC.2.2.2.2.2.2.2.1)
        (by simpa only [hNine] using hSC.2.2.2.2.2.2.2.2)
        (by simpa only [hNine] using hMap) with
      hZero | hOne
    · rcases hZero with ⟨hB,hN,hV⟩
      have hVN : backCarry v M (T+1)=1 :=
        small_guard_nine_zero (backCarry v M (T+1))
          (by simpa only [hNine,hSLow,hVLow,hN] using hGuard)
          hVC.2.2.2.2.1
      have hVB : backCarry v M T=1 :=
        small_nine_back_one (backCarry v M T) hVC.2.2.2.1
          (by simpa only [hV,hVN] using hVC.2.2.2.2.2.2.2.2)
      have hVL : carry v (T+1)=0 :=
        small_low_zero 9 (carry v (T+1)) (by decide)
          (by simpa only [hV] using hVLowBound)
      exact Or.inl ⟨hNine,hB,hN,hV,hVL,hVB,hVN⟩
    · rcases hOne with ⟨hB,hN,hV⟩
      have hVL : carry v (T+1)=0 :=
        small_low_zero 0 (carry v (T+1)) (by decide)
          (by simpa only [hV] using hVLowBound)
      have hVB : backCarry v M T=0 :=
        small_small_back_zero 0 (backCarry v M T) (backCarry v M (T+1))
          (by decide) hVC.2.2.2.2.1
          (by simpa only [hV] using hVC.2.2.2.2.2.2.2.1)
      exact Or.inr (Or.inl ⟨hNine,hB,hN,hV,hVL,hVB⟩)
  · have hSmall : s T=10 ∨ s T=11 := Or.inl hTen
    have hSB : backCarry s M T=1 :=
      small_large_back_one (s T) (backCarry s M T) (backCarry s M (T+1))
        (small_ten_eleven_lower (s T) hSmall) hSC.2.2.2.1
        hSC.2.2.2.2.2.2.2.2
    have hReduced := small_ng_relation (s T) (v T) (backCarry s M (T+1))
      (by simpa only [hSB] using hMap)
    have hBounds := small_small_profile (s T) (v T) (backCarry s M (T+1))
      hSmall hSC.2.2.2.2.1 hReduced
    have hVL := small_small_low_zero (v T) 0 (carry v (T+1))
      hBounds.2 (by decide) hVLowBound
    have hVB := small_small_back_zero (v T) (backCarry v M T)
      (backCarry v M (T+1)) hBounds.2 hVC.2.2.2.2.1 hVC.2.2.2.2.2.2.2.1
    exact Or.inr (Or.inr (Or.inl ⟨hSmall,hSB,hBounds.1,hBounds.2,hVL,hVB⟩))
  · have hSmall : s T=10 ∨ s T=11 := Or.inr hEleven
    have hSB : backCarry s M T=1 :=
      small_large_back_one (s T) (backCarry s M T) (backCarry s M (T+1))
        (small_ten_eleven_lower (s T) hSmall) hSC.2.2.2.1
        hSC.2.2.2.2.2.2.2.2
    have hReduced := small_ng_relation (s T) (v T) (backCarry s M (T+1))
      (by simpa only [hSB] using hMap)
    have hBounds := small_small_profile (s T) (v T) (backCarry s M (T+1))
      hSmall hSC.2.2.2.2.1 hReduced
    have hVL := small_small_low_zero (v T) 0 (carry v (T+1))
      hBounds.2 (by decide) hVLowBound
    have hVB := small_small_back_zero (v T) (backCarry v M T)
      (backCarry v M (T+1)) hBounds.2 hVC.2.2.2.2.1 hVC.2.2.2.2.2.2.2.1
    exact Or.inr (Or.inr (Or.inl ⟨hSmall,hSB,hBounds.1,hBounds.2,hVL,hVB⟩))
  · have hSB : backCarry s M T=1 :=
      small_large_back_one 14 (backCarry s M T) (backCarry s M (T+1))
        (by decide) hSC.2.2.2.1
        (by simpa only [hFourteen] using hSC.2.2.2.2.2.2.2.2)
    have hReduced := small_ng_relation 14 (v T) (backCarry s M (T+1))
      (by simpa only [hSB,hFourteen] using hMap)
    have hV := small_fourteen_profile (v T) (backCarry s M (T+1))
      hSC.2.2.2.2.1 hReduced
    have hVL := small_fourteen_low (backCarry s M (T+1)) (carry v (T+1))
      hSC.2.2.2.2.1
      (by simpa only [hV] using hVLowBound)
      (by simpa only [hV] using hVHighBound)
    have hVN := small_guard_fourteen (backCarry s M (T+1)) (backCarry v M (T+1))
      hVC.2.2.2.2.1
      (by simpa only [hFourteen,hSLow,hVLow] using hGuard)
    have hVB := small_fourteen_back (backCarry s M (T+1))
      (backCarry v M (T+1)) (backCarry v M T) hVN hVC.2.2.2.1
      (by simpa only [hV] using hVC.2.2.2.2.2.2.2.2)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hFourteen,hSB,hV,hVL,hVB,hVN⟩)))
  · have hLarge : s T=15 ∨ s T=16 := Or.inl hFifteen
    have hSB : backCarry s M T=1 :=
      small_large_back_one (s T) (backCarry s M T) (backCarry s M (T+1))
        (small_fifteen_sixteen_lower (s T) hLarge) hSC.2.2.2.1
        hSC.2.2.2.2.2.2.2.2
    have hReduced := small_ng_relation (s T) (v T) (backCarry s M (T+1))
      (by simpa only [hSB] using hMap)
    have hBounds := small_large_profile (s T) (v T) (backCarry s M (T+1))
      hLarge hSC.2.2.2.2.1 hReduced
    have hVL := small_v_low_one (v T) (carry v (T+1))
      hBounds.1 hBounds.2 hVLowBound hVHighBound
    have hVB := small_large_back_one (v T) (backCarry v M T)
      (backCarry v M (T+1)) (Nat.le_trans (by decide : 10≤11) hBounds.1)
      hVC.2.2.2.1 hVC.2.2.2.2.2.2.2.2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hLarge,hSB,hBounds.1,hBounds.2,hVL,hVB⟩)))
  · have hLarge : s T=15 ∨ s T=16 := Or.inr hSixteen
    have hSB : backCarry s M T=1 :=
      small_large_back_one (s T) (backCarry s M T) (backCarry s M (T+1))
        (small_fifteen_sixteen_lower (s T) hLarge) hSC.2.2.2.1
        hSC.2.2.2.2.2.2.2.2
    have hReduced := small_ng_relation (s T) (v T) (backCarry s M (T+1))
      (by simpa only [hSB] using hMap)
    have hBounds := small_large_profile (s T) (v T) (backCarry s M (T+1))
      hLarge hSC.2.2.2.2.1 hReduced
    have hVL := small_v_low_one (v T) (carry v (T+1))
      hBounds.1 hBounds.2 hVLowBound hVHighBound
    have hVB := small_large_back_one (v T) (backCarry v M T)
      (backCarry v M (T+1)) (Nat.le_trans (by decide : 10≤11) hBounds.1)
      hVC.2.2.2.1 hVC.2.2.2.2.2.2.2.2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hLarge,hSB,hBounds.1,hBounds.2,hVL,hVB⟩)))

theorem three_growing_zero_following_b_guarded_correlation
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1)
    (hZero : f (i+1)=0)
    (u r q s : Nat → Nat)
    (hd : Admissible (L+3) d) (hu : Admissible (L+3) u)
    (hr : Admissible (L+3) r) (hq : Admissible (L+3) q)
    (hDNG : carry d (L+3)=0) (hUNG : carry u (L+3)=0)
    (hRNG : carry r (L+3)=0) (hQG : carry q (L+3)=1)
    (hDU : ∀ j, j<L+3 → nextColumns d (L+3) j=u j)
    (hUR : ∀ j, j<L+3 → nextColumns u (L+3) j=r j)
    (hRQ : ∀ j, j<L+3 → nextColumns r (L+3) j=q j)
    (hQS : ∀ j, j<L+3 → nextColumns q (L+3) j=s j)
    (hQPrev : q i=17)
    (hFutureLow : carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
      carry r (i+1)=1 ∧ carry q (i+1)=1)
    (hFutureBack : backCarry u (L+3) (i+1)=0 ∧
      backCarry r (L+3) (i+1)=0)
    (hResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3)
    (v : Nat → Nat)
    (hs : Admissible (L+4) s) (hv : Admissible (L+4) v)
    (hSNG : carry s (L+4)=0)
    (hSV : ∀ j, j<L+4 → nextColumns s (L+4) j=v j)
    (hSPrev : s i=16)
    (hExtraLow : carry s (i+1)=1 ∧ carry s i=1 ∧ carry v i=1)
    (hGuardPrev : 2*(carry s i+backCarry s (L+4) (i+1))+
      (carry v i+backCarry v (L+4) (i+1))≤5)
    (hNextResidue : s (i+2)%5≠2 ∧ s (i+2)%5≠3)
    (hQEleven : q (i+1)=11)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4))) :
    a (i+3)=d (i+3) ∧
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ d (i+3)=f (i+3)+9 ∧
      (f (i+3)=6 ∨ f (i+3)=7 ∨ f (i+3)=8) ∧
      carry f (i+4)=0 ∧ i+4<L) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) ∧
    (carry s (i+2)=1 ∧ carry s (i+3)=1 ∧
      backCarry s (L+4) (i+1)=1 ∧ backCarry s (L+4) (i+2)=1 ∧
      v (i+2)=3+backCarry s (L+4) (i+3) ∧ 3≤v (i+2) ∧ v (i+2)≤4 ∧
      carry v (i+2)=0 ∧ carry v (i+3)=0 ∧
      backCarry v (L+4) (i+1)=0 ∧ backCarry v (L+4) (i+2)=0) ∧
    (carry d (i+3)=0 ∧ carry u (i+3)=0 ∧ carry r (i+3)=0 ∧ carry q (i+3)=1 ∧
      backCarry d (L+3) (i+3)=1 ∧ backCarry u (L+3) (i+3)=1 ∧
      backCarry r (L+3) (i+3)=0 ∧ backCarry q (L+3) (i+2)=1) ∧
    ((d (i+3)=15 ∨ d (i+3)=16 ∨ d (i+3)=17) ∧
      carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
      u (i+3)+20=2*d (i+3)+backCarry d (L+3) (i+4) ∧
      r (i+3)+20=2*u (i+3)+backCarry u (L+3) (i+4) ∧
      q (i+3)=2*r (i+3)+backCarry r (L+3) (i+4) ∧
      backCarry q (L+3) (i+3)=carry q (i+4) ∧
      s (i+3)+9*carry q (i+4)=q (i+3)+9 ∧
      (q (i+3)=9 → backCarry q (L+3) (i+4)=1)) ∧
    ((d (i+3)=15 ∧ u (i+3)=10 ∧
      ((r (i+3)=0 ∧ ((q (i+3)=0 ∧ s (i+3)=9) ∨ (q (i+3)=1 ∧ s (i+3)=10))) ∨
       (r (i+3)=1 ∧ q (i+3)=2 ∧ s (i+3)=11))) ∨
     (d (i+3)=15 ∧ u (i+3)=11 ∧
      ((r (i+3)=2 ∧ q (i+3)=5 ∧ s (i+3)=14) ∨
       (r (i+3)=3 ∧ ((q (i+3)=6 ∧ s (i+3)=15) ∨ (q (i+3)=7 ∧ s (i+3)=16))))) ∨
     (d (i+3)=16 ∧ u (i+3)=12 ∧
      ((r (i+3)=4 ∧ q (i+3)=9 ∧ s (i+3)=9) ∨
       (r (i+3)=5 ∧ ((q (i+3)=10 ∧ s (i+3)=10) ∨ (q (i+3)=11 ∧ s (i+3)=11))))) ∨
     (d (i+3)=16 ∧ u (i+3)=13 ∧ r (i+3)=7 ∧
      ((q (i+3)=14 ∧ s (i+3)=14) ∨ (q (i+3)=15 ∧ s (i+3)=15))) ∨
     (d (i+3)=17 ∧ u (i+3)=14 ∧ r (i+3)=8 ∧ q (i+3)=16 ∧ s (i+3)=16)) ∧
    (carry s (i+4)=1 ∧
    v (i+3)+10*(1+backCarry s (L+4) (i+3))=2*s (i+3)+1+backCarry s (L+4) (i+4) ∧
    ((s (i+3)=9 ∧ backCarry s (L+4) (i+3)=0 ∧ backCarry s (L+4) (i+4)=0 ∧
      v (i+3)=9 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=1 ∧
      backCarry v (L+4) (i+4)=1) ∨
     (s (i+3)=9 ∧ backCarry s (L+4) (i+3)=1 ∧ backCarry s (L+4) (i+4)=1 ∧
      v (i+3)=0 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     ((s (i+3)=10 ∨ s (i+3)=11) ∧ backCarry s (L+4) (i+3)=1 ∧
      1≤v (i+3) ∧ v (i+3)≤4 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=14 ∧ backCarry s (L+4) (i+3)=1 ∧
      v (i+3)=9+backCarry s (L+4) (i+4) ∧
      carry v (i+4)=backCarry s (L+4) (i+4) ∧ backCarry v (L+4) (i+3)=1 ∧
      (backCarry s (L+4) (i+4)=0 → backCarry v (L+4) (i+4)=1)) ∨
     ((s (i+3)=15 ∨ s (i+3)=16) ∧ backCarry s (L+4) (i+3)=1 ∧
      11≤v (i+3) ∧ v (i+3)≤14 ∧ carry v (i+4)=1 ∧ backCarry v (L+4) (i+3)=1))) := by

  have hJoint := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
  rcases hJoint with ⟨hDNine,hVLowJ,_hCurrentGuard,hAD,hBridge,hRows⟩
  rcases hRows with hA9 | hB
  · exact False.elim (small_ten_eleven_false (q (i+1)) hA9.2.1 hQEleven)
  · rcases hB with
      ⟨hRjFive,_hQj,hSJTen,hRKNine,hQKEighteen,hSKEleven,
        hVJTwo,hUBT,hRBT,hDRange,_hOldFRange⟩
    rcases scalar_future_indices L i hRoom with
      ⟨hJPositive,hJN,hKN,hTN,hJS,hKS,hTS,hTPositive,hPred⟩
    have hDZero : d (i+1)=0 :=
      (P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles.three_growing_zero_following_next_profiles
        f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
        hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero).1
    have hPrev : q ((i+1)-1)=17 ∧ s ((i+1)-1)=16 :=
      ⟨hQPrev,hSPrev⟩
    have hLowFull : carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
        carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1 ∧
        carry s ((i+1)-1)=1 ∧ carry v ((i+1)-1)=1 :=
      ⟨hFutureLow.1,hFutureLow.2.1,hFutureLow.2.2.1,hFutureLow.2.2.2,
        hExtraLow.1,hExtraLow.2.1,hExtraLow.2.2⟩
    rcases P196.Direct196Nongrowth.HighSeventeenZeroNextNinePorts.high_seventeen_zero_next_nine_ports
        d u r q s v (L+3) (i+1) hd hu hr hq hs hv hJPositive hKN
        hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDZero
        hLowFull hFutureBack hGuardPrev hResidue hDNine with
      ⟨_hUTwo,_hUNine,_hDBK,hDBT,_hDLK,hDLT,_hULK,hULT⟩
    have hDT := column_constraints d (L+3) (i+3) hd hTN
    have hUT := column_constraints u (L+3) (i+3) hu hTN
    have hRJ := column_constraints r (L+3) (i+1) hr hJN
    have hRK := column_constraints r (L+3) (i+2) hr hKN
    have hRT := column_constraints r (L+3) (i+3) hr hTN
    have hQK := column_constraints q (L+3) (i+2) hq hKN
    have hQT := column_constraints q (L+3) (i+3) hq hTN
    have hSJ := column_constraints s (L+4) (i+1) hs hJS
    have hSK := column_constraints s (L+4) (i+2) hs hKS
    have hST := column_constraints s (L+4) (i+3) hs hTS
    have hVJ := column_constraints v (L+4) (i+1) hv hJS
    have hVK := column_constraints v (L+4) (i+2) hv hKS
    have hSLowK : carry s (i+2)=1 :=
      small_large_low_one 10 (carry s (i+1)) (carry s (i+2))
        (by decide) hSJ.2.2.1
        (by simpa only [hSJTen] using hSJ.2.2.2.2.2.2.1)
    have hSLowT : carry s (i+3)=1 :=
      small_large_low_one 11 (carry s (i+2)) (carry s (i+3))
        (by decide) hSK.2.2.1
        (by simpa only [hSKEleven] using hSK.2.2.2.2.2.2.1)
    have hSBackJ : backCarry s (L+4) (i+1)=1 :=
      small_large_back_one 10 (backCarry s (L+4) (i+1)) (backCarry s (L+4) (i+2))
        (by decide) hSJ.2.2.2.1
        (by simpa only [hSJTen] using hSJ.2.2.2.2.2.2.2.2)
    have hSBackK : backCarry s (L+4) (i+2)=1 :=
      small_large_back_one 11 (backCarry s (L+4) (i+2)) (backCarry s (L+4) (i+3))
        (by decide) hSK.2.2.2.1
        (by simpa only [hSKEleven] using hSK.2.2.2.2.2.2.2.2)
    have hSMapK := nongrowing_balance s (L+4) (i+2) hs hKS hSNG
    rw [hSV (i+2) hKS] at hSMapK
    have hVKPorts := small_v_next (v (i+2)) (backCarry s (L+4) (i+3))
      hSK.2.2.2.2.1
      (by simpa only [hSLowT,hSBackK,hSKEleven,hSLowK] using hSMapK)
    have hVLowK : carry v (i+2)=0 :=
      small_small_low_zero 2 1 (carry v (i+2)) (by decide) (by decide)
        (by simpa only [hVJTwo,hVLowJ] using hVJ.2.2.2.2.2.1)
    have hVLowT : carry v (i+3)=0 :=
      small_small_low_zero (v (i+2)) 0 (carry v (i+3))
        hVKPorts.2.2 (by decide)
        (by simpa only [hVLowK] using hVK.2.2.2.2.2.1)
    have hVBackJ : backCarry v (L+4) (i+1)=0 :=
      small_small_back_zero 2 (backCarry v (L+4) (i+1)) (backCarry v (L+4) (i+2))
        (by decide) hVJ.2.2.2.2.1
        (by simpa only [hVJTwo] using hVJ.2.2.2.2.2.2.2.1)
    have hVBackK : backCarry v (L+4) (i+2)=0 :=
      small_small_back_zero (v (i+2)) (backCarry v (L+4) (i+2))
        (backCarry v (L+4) (i+3)) hVKPorts.2.2 hVK.2.2.2.2.1
        hVK.2.2.2.2.2.2.2.1
    have hGuardResidues := small_guard_low_one (s (i+3))
      (backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4))
      (by simpa only [hSLowT] using hFollowingGuard)
    have hForbidden : ¬(d (i+3)=9 ∨ d (i+3)=14) := by
      intro hBad
      have hBadPorts :=
        P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement.three_growing_zero_following_b_nine_fourteen_ports
          f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hBad
      have hBadResidue : s (i+3)%5=3 := by
        rw [hBadPorts.2.2.2]
        decide
      exact hGuardResidues.2 hBadResidue
    have hDAllowed := small_b_residual (d (i+3)) hDRange hForbidden
    have hDLower := small_b_lower (d (i+3)) hDAllowed
    have hRLowK : carry r (i+2)=0 :=
      small_five_low_zero (carry r (i+2))
        (by simpa only [hRjFive,hFutureLow.2.2.1] using hRJ.2.2.2.2.2.1)
    have hRLowT : carry r (i+3)=0 :=
      small_low_zero 9 (carry r (i+3)) (by decide)
        (by simpa only [hRKNine,hRLowK] using hRK.2.2.2.2.2.1)
    have hQLowT : carry q (i+3)=1 :=
      small_large_low_one 18 (carry q (i+2)) (carry q (i+3))
        (by decide) hQK.2.2.1
        (by simpa only [hQKEighteen] using hQK.2.2.2.2.2.2.1)
    have hQBackK : backCarry q (L+3) (i+2)=1 :=
      small_large_back_one 18 (backCarry q (L+3) (i+2)) (backCarry q (L+3) (i+3))
        (by decide) hQK.2.2.2.1
        (by simpa only [hQKEighteen] using hQK.2.2.2.2.2.2.2.2)
    have hDMap := nongrowing_balance d (L+3) (i+3) hd hTN hDNG
    rw [hDU (i+3) hTN] at hDMap
    have hUMap := nongrowing_balance u (L+3) (i+3) hu hTN hUNG
    rw [hUR (i+3) hTN] at hUMap
    have hRMap := nongrowing_balance r (L+3) (i+3) hr hTN hRNG
    rw [hRQ (i+3) hTN] at hRMap
    have hQMap := growing_balance q (L+3) (i+3) hq hTPositive hTN hQG
    rw [hQS (i+3) hTN] at hQMap

    have hDOut : carry d (i+4)=1 :=
      small_large_low_one (d (i+3)) 0 (carry d (i+4))
        (Nat.le_trans (by decide : 10≤15) hDLower) hDT.2.2.1
        (by simpa only [hDLT] using hDT.2.2.2.2.2.2.1)
    have hDEq : u (i+3)+20=2*d (i+3)+backCarry d (L+3) (i+4) := by
      simpa only [hDOut,hDBT,hDLT] using hDMap
    have hULower := small_d_u_lower (d (i+3)) (u (i+3))
      (backCarry d (L+3) (i+4)) hDLower hDEq
    have hUOut : carry u (i+4)=1 :=
      small_large_low_one (u (i+3)) 0 (carry u (i+4))
        hULower hUT.2.2.1
        (by simpa only [hULT] using hUT.2.2.2.2.2.2.1)
    have hUEq : r (i+3)+20=2*u (i+3)+backCarry u (L+3) (i+4) := by
      simpa only [hUOut,hUBT,hULT] using hUMap
    have hRUpper := small_reflected_zero_bound (r (i+3)) (backCarry r (L+3) (i+4))
      (by simpa only [hRBT] using hRT.2.2.2.2.2.2.2.2)
    have hUUpper := small_u_upper (u (i+3)) (r (i+3))
      (backCarry u (L+3) (i+4)) hRUpper hUEq
    have hROut : carry r (i+4)=0 :=
      small_low_zero (r (i+3)) (carry r (i+4)) hRUpper
        (by simpa only [hRLowT] using hRT.2.2.2.2.2.1)
    have hREq : q (i+3)=2*r (i+3)+backCarry r (L+3) (i+4) := by
      simpa only [hROut,hRBT,hRLowT] using hRMap
    have hQPorts := small_q_s_guarded (q (i+3)) (s (i+3)) (carry q (i+4))
      (backCarry q (L+3) (i+3)) (backCarry q (L+3) (i+4))
      hQT.1 hQT.2.2.1 hQT.2.2.2.1 hQT.2.2.2.2.1
      (by simpa only [hQLowT] using hQT.2.2.2.2.2.1)
      (by simpa only [hQLowT] using hQT.2.2.2.2.2.2.1)
      hQT.2.2.2.2.2.2.2.1 hQT.2.2.2.2.2.2.2.2
      (by simpa only [hPred,hQKEighteen,hQLowT,hQBackK] using hQMap)
      hGuardResidues.1 hGuardResidues.2
    have hDWindow := small_twenty_window (d (i+3)) (u (i+3))
      (backCarry d (L+3) (i+4)) hDT.2.2.2.2.1 hDEq
    have hUWindow := small_twenty_window (u (i+3)) (r (i+3))
      (backCarry u (L+3) (i+4)) hUT.2.2.2.2.1 hUEq
    have hRWindow := small_zero_window (r (i+3)) (q (i+3))
      (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1 hREq
    have hQLowBound : 10*carry q (i+4)≤q (i+3)+1 := by
      simpa only [hQLowT] using hQT.2.2.2.2.2.1
    have hQHighBound : q (i+3)+1≤10*carry q (i+4)+9 := by
      simpa only [hQLowT] using hQT.2.2.2.2.2.2.1
    have hExactRows :
        ((d (i+3)=15 ∧ u (i+3)=10 ∧
      ((r (i+3)=0 ∧ ((q (i+3)=0 ∧ s (i+3)=9) ∨ (q (i+3)=1 ∧ s (i+3)=10))) ∨
       (r (i+3)=1 ∧ q (i+3)=2 ∧ s (i+3)=11))) ∨
     (d (i+3)=15 ∧ u (i+3)=11 ∧
      ((r (i+3)=2 ∧ q (i+3)=5 ∧ s (i+3)=14) ∨
       (r (i+3)=3 ∧ ((q (i+3)=6 ∧ s (i+3)=15) ∨ (q (i+3)=7 ∧ s (i+3)=16))))) ∨
     (d (i+3)=16 ∧ u (i+3)=12 ∧
      ((r (i+3)=4 ∧ q (i+3)=9 ∧ s (i+3)=9) ∨
       (r (i+3)=5 ∧ ((q (i+3)=10 ∧ s (i+3)=10) ∨ (q (i+3)=11 ∧ s (i+3)=11))))) ∨
     (d (i+3)=16 ∧ u (i+3)=13 ∧ r (i+3)=7 ∧
      ((q (i+3)=14 ∧ s (i+3)=14) ∨ (q (i+3)=15 ∧ s (i+3)=15))) ∨
     (d (i+3)=17 ∧ u (i+3)=14 ∧ r (i+3)=8 ∧ q (i+3)=16 ∧ s (i+3)=16)) := by
      rcases hDAllowed with h15 | h16 | h17
      · have hRows15 := small_chain_fifteen (u (i+3)) (r (i+3)) (q (i+3))
          (s (i+3)) (carry q (i+4))
          (by simpa only [h15] using hDWindow) hUWindow hRWindow hRUpper
          hQT.2.2.1 hQLowBound hQHighBound hQPorts.2.1 hQPorts.2.2.2
        rcases hRows15 with hU10 | hU11
        · exact Or.inl ⟨h15,hU10.1,hU10.2⟩
        · exact Or.inr (Or.inl ⟨h15,hU11.1,hU11.2⟩)
      · have hRows16 := small_chain_sixteen (u (i+3)) (r (i+3)) (q (i+3))
          (s (i+3)) (carry q (i+4))
          (by simpa only [h16] using hDWindow) hUWindow hRWindow hRUpper
          hQT.2.2.1 hQLowBound hQHighBound hQPorts.2.1 hQPorts.2.2.2
        rcases hRows16 with hU12 | hU13
        · exact Or.inr (Or.inr (Or.inl ⟨h16,hU12.1,hU12.2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h16,hU13⟩)))
      · have hRow17 := small_chain_seventeen (u (i+3)) (r (i+3)) (q (i+3))
          (s (i+3)) (carry q (i+4))
          (by simpa only [h17] using hDWindow) hUUpper hUWindow hRWindow hRUpper
          hQT.2.2.1 hQLowBound hQHighBound hQPorts.2.1 hQPorts.2.2.2
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h17,hRow17⟩)))
    have hNewBridge :
        ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ d (i+3)=f (i+3)+9 ∧
      (f (i+3)=6 ∨ f (i+3)=7 ∨ f (i+3)=8) ∧
      carry f (i+4)=0 ∧ i+4<L) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) := by
      rcases hBridge with hNine | hEighteen
      · rcases hNine with ⟨hFNine,hFB,hFL,hStrict,hAMap⟩
        have hOffset : d (i+3)=f (i+3)+9 := hAD.symm.trans hAMap
        have hFValues := small_offset_fifteen_seventeen
          (d (i+3)) (f (i+3)) hDAllowed hOffset
        have hExtra :=
          P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement.three_growing_zero_following_f9_extra_room
            f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hFNine
        exact Or.inl ⟨hFNine,hFB,hFL,hStrict,hOffset,hFValues,hExtra.1,hExtra.2⟩
      · exact Or.inr hEighteen
    have hSVPorts := following_sv_profiles s v (L+4) (i+3)
      hs hv hTS hSNG (hSV (i+3) hTS) hSLowT hVLowT
      hQPorts.2.2.2 hFollowingGuard
    refine ⟨hAD,hNewBridge,?_,?_,?_,hExactRows,?_⟩
    · exact ⟨hSLowK,hSLowT,hSBackJ,hSBackK,hVKPorts.1,hVKPorts.2.1,
        hVKPorts.2.2,hVLowK,hVLowT,hVBackJ,hVBackK⟩
    · exact ⟨hDLT,hULT,hRLowT,hQLowT,hDBT,hUBT,hRBT,hQBackK⟩
    · exact ⟨hDAllowed,hDOut,hUOut,hROut,hDEq,hUEq,hREq,
        hQPorts.1,hQPorts.2.1,hQPorts.2.2.1⟩
    · simpa only [Nat.add_assoc] using hSVPorts

#print axioms three_growing_zero_following_b_guarded_correlation

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation
