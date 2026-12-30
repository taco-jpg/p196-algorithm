import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVGuarded

/-!
SOURCE_ONLY_UNCOMPILED.
Literal full58: original56, V_(i+1)=0 and the explicit SAME following guard.
The new profiles correlate D/U/R/Q/S at T=i+3. No actual occurrence or F18
strict width is assumed. Existing guard and F9/F18 conclusions are retained.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVCorrelated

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

private theorem small_large_low_one (x l c : Nat)
    (_hX : 10≤x) (_hBit : c≤1)
    (_hUpper : x+l≤10*c+9) : c=1 := by
  omega

private theorem small_large_back_one (x b n : Nat)
    (_hX : 10≤x) (_hBit : b≤1)
    (_hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_zero_two_false (x : Nat)
    (_h0 : x=0) (_h2 : x=2) : False := by
  omega

private theorem small_s_allowed_lower (s : Nat)
    (_hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) : 9≤s := by
  omega

private theorem small_u_reflected_bound (u b : Nat)
    (_h : u+b≤10*0+9) : u≤9 := by
  omega

private theorem small_u_normal (u r c b : Nat)
    (_hU : u≤9) (_hLow : 10*c≤u+0)
    (_hMap : r+10*(c+0)=2*u+0+b) :
    c=0 ∧ r=2*u+b := by
  constructor <;> omega

private theorem small_r_lower (r b : Nat)
    (_hB : b≤1) (_hLow : 10*1≤r+b) : 9≤r := by
  omega

private theorem small_r_low_one (r c : Nat)
    (_hR : 9≤r) (_hC : c≤1) (_hUpper : r+1≤10*c+9) : c=1 := by
  omega

private theorem small_r_normal (r q b : Nat)
    (_hMap : q+10*(1+1)=2*r+1+b) : q+19=2*r+b := by
  omega

private theorem small_q_s_relation (q s c b n : Nat)
    (_hC : c≤1) (_hB : b≤1) (_hN : n≤1)
    (_hLow : 10*c≤q+1) (_hUpper : q+1≤10*c+9)
    (_hBackLow : 10*b≤q+n) (_hBackUpper : q+n≤10*b+9)
    (_hS : 9≤s) (_hMap : s+10*(c+1)=q+17+1+b) :
    (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q) := by
  by_cases hSmall : q≤8
  · have hC : c=0 := by omega
    have hB : b=0 := by omega
    exact Or.inl ⟨hSmall,by omega⟩
  · have hC : c=1 := by omega
    have hNotNine : q≠9 := by
      intro hNine
      omega
    have hLarge : 10≤q := by omega
    have hB : b=1 := by omega
    exact Or.inr ⟨hLarge,by omega⟩

private theorem small_r_nine_false (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*9+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) (_hS : 9≤s) : False := by
  rcases _hQS with hSmall | hLarge <;> omega

private theorem small_r_sixteen_false (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*16+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) (_hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) : False := by
  rcases _hQS with hSmall | hLarge <;> omega

private theorem small_r_ten_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*10+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) :
    (q=1 ∨ q=2) ∧ s=q+8 := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_r_eleven_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*11+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) (_hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) :
    q=3 ∧ s=11 := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_r_twelve_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*12+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) (_hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) :
    q=6 ∧ s=14 := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_r_thirteen_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*13+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) :
    (q=7 ∨ q=8) ∧ s=q+8 := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_r_fourteen_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*14+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) :
    q=10 ∧ s=9 := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_r_fifteen_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*15+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) :
    (q=11 ∨ q=12) ∧ s+1=q := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_r_seventeen_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*17+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) :
    (q=15 ∨ q=16) ∧ s+1=q := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_r_eighteen_profile (q s b : Nat)
    (_hB : b≤1) (_hMap : q+19=2*18+b)
    (_hQS : (q≤8 ∧ s=q+8) ∨ (10≤q ∧ s+1=q)) (_hS : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 ∨ s=16) :
    q=17 ∧ s=16 := by
  rcases _hQS with hSmall | hLarge <;> constructor <;> omega

private theorem small_d_cases (d : Nat)
    (_hD : d=9 ∨ (12≤d ∧ d≤14)) :
    d=9 ∨ d=12 ∨ d=13 ∨ d=14 := by
  omega

private theorem small_d_nine_ports (u c b : Nat)
    (_hB : b≤1) (_hLow : 10*c≤9+0) (_hBack : 10*1≤9+b)
    (_hMap : u+10*(c+1)=2*9+0+b) : u=9 ∧ b=1 := by
  constructor <;> omega

private theorem small_d_large_ports (d u c b : Nat)
    (_hD : 12≤d) (_hC : c≤1) (_hUpper : d+0≤10*c+9)
    (_hMap : u+10*(c+1)=2*d+0+b) : c=1 ∧ u+20=2*d+b := by
  constructor <;> omega

private theorem small_d_twelve_choices (u b : Nat)
    (_hB : b≤1) (_hMap : u+20=2*12+b) :
    (u=4 ∧ b=0) ∨ (u=5 ∧ b=1) := by
  omega

private theorem small_d_thirteen_choices (u b : Nat)
    (_hB : b≤1) (_hMap : u+20=2*13+b) :
    (u=6 ∧ b=0) ∨ (u=7 ∧ b=1) := by
  omega

private theorem small_d_fourteen_choices (u b : Nat)
    (_hB : b≤1) (_hMap : u+20=2*14+b) :
    (u=8 ∧ b=0) ∨ (u=9 ∧ b=1) := by
  omega

private theorem small_u_four_false (r b : Nat)
    (_hB : b≤1) (_hR : 9≤r) (_hNotNine : r≠9)
    (_hMap : r=2*4+b) : False := by
  omega

private theorem small_u_nine_r_eighteen (r b : Nat)
    (_hUpper : 9+b≤10*0+9) (_hMap : r=2*9+b) : r=18 := by
  omega

private theorem small_u_r_choices (u r b : Nat)
    (_hB : b≤1) (_hMap : r=2*u+b) : r=2*u ∨ r=2*u+1 := by
  omega


private def CorrelatedRows (d u r q s b : Nat) : Prop :=
    (d=9 ∧ b=1 ∧ u=9 ∧ r=18 ∧ q=17 ∧ s=16) ∨
    (d=12 ∧ b=1 ∧ u=5 ∧
      ((r=10 ∧ (q=1 ∨ q=2) ∧ s=q+8) ∨
       (r=11 ∧ q=3 ∧ s=11))) ∨
    (d=13 ∧
      ((b=0 ∧ u=6 ∧
        ((r=12 ∧ q=6 ∧ s=14) ∨
         (r=13 ∧ (q=7 ∨ q=8) ∧ s=q+8))) ∨
       (b=1 ∧ u=7 ∧
        ((r=14 ∧ q=10 ∧ s=9) ∨
         (r=15 ∧ (q=11 ∨ q=12) ∧ s+1=q))))) ∨
    (d=14 ∧
      ((b=0 ∧ u=8 ∧ r=17 ∧ (q=15 ∨ q=16) ∧ s+1=q) ∨
       (b=1 ∧ u=9 ∧ r=18 ∧ q=17 ∧ s=16)))


/-- Exact SAME58 guarded A9/V0 continuation; no occurrence or F18 strict-room claim. -/
theorem three_growing_zero_following_a9_zero_v_correlated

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
    (hVZero : v (i+1)=0)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4))) :
    (carry s (i+4)=1 ∧
    v (i+3)+19=2*s (i+3)+backCarry s (L+4) (i+4) ∧
    ((s (i+3)=9 ∧ v (i+3)=0 ∧ backCarry s (L+4) (i+4)=1 ∧
      carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     ((s (i+3)=10 ∨ s (i+3)=11) ∧ 1≤v (i+3) ∧ v (i+3)≤4 ∧
      carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=14 ∧ (v (i+3)=9 ∨ v (i+3)=10) ∧
      carry v (i+4)=backCarry s (L+4) (i+4) ∧
      backCarry v (L+4) (i+3)=1 ∧
      (backCarry s (L+4) (i+4)=0 → backCarry v (L+4) (i+4)=1)) ∨
     ((s (i+3)=15 ∨ s (i+3)=16) ∧ 11≤v (i+3) ∧ v (i+3)≤14 ∧
      carry v (i+4)=1 ∧ backCarry v (L+4) (i+3)=1))) ∧
    a (i+3)=d (i+3) ∧
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ a (i+3)=f (i+3)+9) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) ∧
    carry u (i+4)=0 ∧ carry r (i+3)=1 ∧ carry r (i+4)=1 ∧
    r (i+3)=2*u (i+3)+backCarry u (L+3) (i+4) ∧
    q (i+3)+19=2*r (i+3)+backCarry r (L+3) (i+4) ∧
    (((d (i+3))=9 ∧ (backCarry d (L+3) (i+4))=1 ∧ (u (i+3))=9 ∧ (r (i+3))=18 ∧ (q (i+3))=17 ∧ (s (i+3))=16) ∨
    ((d (i+3))=12 ∧ (backCarry d (L+3) (i+4))=1 ∧ (u (i+3))=5 ∧
      (((r (i+3))=10 ∧ ((q (i+3))=1 ∨ (q (i+3))=2) ∧ (s (i+3))=(q (i+3))+8) ∨
       ((r (i+3))=11 ∧ (q (i+3))=3 ∧ (s (i+3))=11))) ∨
    ((d (i+3))=13 ∧
      (((backCarry d (L+3) (i+4))=0 ∧ (u (i+3))=6 ∧
        (((r (i+3))=12 ∧ (q (i+3))=6 ∧ (s (i+3))=14) ∨
         ((r (i+3))=13 ∧ ((q (i+3))=7 ∨ (q (i+3))=8) ∧ (s (i+3))=(q (i+3))+8))) ∨
       ((backCarry d (L+3) (i+4))=1 ∧ (u (i+3))=7 ∧
        (((r (i+3))=14 ∧ (q (i+3))=10 ∧ (s (i+3))=9) ∨
         ((r (i+3))=15 ∧ ((q (i+3))=11 ∨ (q (i+3))=12) ∧ (s (i+3))+1=(q (i+3))))))) ∨
    ((d (i+3))=14 ∧
      (((backCarry d (L+3) (i+4))=0 ∧ (u (i+3))=8 ∧ (r (i+3))=17 ∧ ((q (i+3))=15 ∨ (q (i+3))=16) ∧ (s (i+3))+1=(q (i+3))) ∨
       ((backCarry d (L+3) (i+4))=1 ∧ (u (i+3))=9 ∧ (r (i+3))=18 ∧ (q (i+3))=17 ∧ (s (i+3))=16)))) := by
  have hGuarded :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVGuarded.three_growing_zero_following_a9_zero_v_guarded
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVZero hFollowingGuard
  have hJoint :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
  rcases hJoint with ⟨hDNine,_hVLow,_hCurrentGuard,hAD,hBridge,hRows⟩
  rcases hRows with hA9 | hB
  · rcases hA9 with
      ⟨_hRj,_hQj,_hSj,hRKEighteen,hQKSeventeen,_hSK,
        _hVProfile,hUBT,hRBT,hDRange,_hFRange⟩
    have hSAllowed : s (i+3)=9 ∨ s (i+3)=10 ∨ s (i+3)=11 ∨
        s (i+3)=14 ∨ s (i+3)=15 ∨ s (i+3)=16 := by
      rcases hGuarded.2.2 with hNine | hSmall | hFourteen | hLarge
      · exact Or.inl hNine.1
      · rcases hSmall.1 with hTen | hEleven
        · exact Or.inr (Or.inl hTen)
        · exact Or.inr (Or.inr (Or.inl hEleven))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hFourteen.1)))
      · rcases hLarge.1 with hFifteen | hSixteen
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hFifteen))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hSixteen))))
    have hSLower : 9≤s (i+3) := small_s_allowed_lower (s (i+3)) hSAllowed
    rcases scalar_future_indices L i hRoom with
      ⟨hJPositive,_hJN,hKN,hTN,_hJS,_hKS,_hTS,hTPositive,hPred⟩
    have hDZero : d (i+1)=0 :=
      (P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles.three_growing_zero_following_next_profiles
        f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero).1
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
    have hRK := column_constraints r (L+3) (i+2) hr hKN
    have hRT := column_constraints r (L+3) (i+3) hr hTN
    have hQK := column_constraints q (L+3) (i+2) hq hKN
    have hQT := column_constraints q (L+3) (i+3) hq hTN
    have hRLowT : carry r (i+3)=1 :=
      small_large_low_one 18 (carry r (i+2)) (carry r (i+3))
        (by decide) hRK.2.2.1
        (by simpa only [hRKEighteen] using hRK.2.2.2.2.2.2.1)
    have hQLowT : carry q (i+3)=1 :=
      small_large_low_one 17 (carry q (i+2)) (carry q (i+3))
        (by decide) hQK.2.2.1
        (by simpa only [hQKSeventeen] using hQK.2.2.2.2.2.2.1)
    have hQBackK : backCarry q (L+3) (i+2)=1 :=
      small_large_back_one 17 (backCarry q (L+3) (i+2)) (backCarry q (L+3) (i+3))
        (by decide) hQK.2.2.2.1
        (by simpa only [hQKSeventeen] using hQK.2.2.2.2.2.2.2.2)
    have hDMap := nongrowing_balance d (L+3) (i+3) hd hTN hDNG
    rw [hDU (i+3) hTN] at hDMap
    have hUMap := nongrowing_balance u (L+3) (i+3) hu hTN hUNG
    rw [hUR (i+3) hTN] at hUMap
    have hRMap := nongrowing_balance r (L+3) (i+3) hr hTN hRNG
    rw [hRQ (i+3) hTN] at hRMap
    have hQMap := growing_balance q (L+3) (i+3) hq hTPositive hTN hQG
    rw [hQS (i+3) hTN] at hQMap
    have hUBound : u (i+3)≤9 :=
      small_u_reflected_bound (u (i+3)) (backCarry u (L+3) (i+4))
        (by simpa only [hUBT] using hUT.2.2.2.2.2.2.2.2)
    rcases small_u_normal (u (i+3)) (r (i+3)) (carry u (i+4))
        (backCarry u (L+3) (i+4)) hUBound
        (by simpa only [hULT] using hUT.2.2.2.2.2.1)
        (by simpa only [hULT,hUBT] using hUMap) with
      ⟨hUOut,hURNorm⟩
    have hRLower : 9≤r (i+3) :=
      small_r_lower (r (i+3)) (backCarry r (L+3) (i+4))
        hRT.2.2.2.2.1
        (by simpa only [hRBT] using hRT.2.2.2.2.2.2.2.1)
    have hROut : carry r (i+4)=1 :=
      small_r_low_one (r (i+3)) (carry r (i+4)) hRLower hRT.2.2.1
        (by simpa only [hRLowT] using hRT.2.2.2.2.2.2.1)
    have hRQNorm : q (i+3)+19=2*r (i+3)+backCarry r (L+3) (i+4) :=
      small_r_normal (r (i+3)) (q (i+3)) (backCarry r (L+3) (i+4))
        (by simpa only [hROut,hRBT,hRLowT] using hRMap)
    have hQSRel : (q (i+3)≤8 ∧ s (i+3)=q (i+3)+8) ∨
        (10≤q (i+3) ∧ s (i+3)+1=q (i+3)) :=
      small_q_s_relation (q (i+3)) (s (i+3)) (carry q (i+4))
        (backCarry q (L+3) (i+3)) (backCarry q (L+3) (i+4))
        hQT.2.2.1 hQT.2.2.2.1 hQT.2.2.2.2.1
        (by simpa only [hQLowT] using hQT.2.2.2.2.2.1)
        (by simpa only [hQLowT] using hQT.2.2.2.2.2.2.1)
        hQT.2.2.2.2.2.2.2.1 hQT.2.2.2.2.2.2.2.2 hSLower
        (by simpa only [hPred,hQKSeventeen,hQLowT,hQBackK] using hQMap)
    have hRNotNine : r (i+3)≠9 := by
      intro hNine
      exact small_r_nine_false (q (i+3)) (s (i+3))
        (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
        (by simpa only [hNine] using hRQNorm) hQSRel hSLower
    have hRNotSixteen : r (i+3)≠16 := by
      intro hSixteen
      exact small_r_sixteen_false (q (i+3)) (s (i+3))
        (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
        (by simpa only [hSixteen] using hRQNorm) hQSRel hSAllowed
    have hProfiles : CorrelatedRows (d (i+3)) (u (i+3)) (r (i+3))
        (q (i+3)) (s (i+3)) (backCarry d (L+3) (i+4)) := by
      rcases small_d_cases (d (i+3)) hDRange with hD9 | hD12 | hD13 | hD14
      · rcases small_d_nine_ports (u (i+3)) (carry d (i+4))
            (backCarry d (L+3) (i+4)) hDT.2.2.2.2.1
            (by simpa only [hD9,hDLT] using hDT.2.2.2.2.2.1)
            (by simpa only [hD9,hDBT] using hDT.2.2.2.2.2.2.2.1)
            (by simpa only [hD9,hDLT,hDBT] using hDMap) with ⟨hU9,hDB1⟩
        have hR18 : r (i+3)=18 :=
          small_u_nine_r_eighteen (r (i+3)) (backCarry u (L+3) (i+4))
            (by simpa only [hU9,hUBT] using hUT.2.2.2.2.2.2.2.2)
            (by simpa only [hU9] using hURNorm)
        rcases small_r_eighteen_profile (q (i+3)) (s (i+3))
            (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
            (by simpa only [hR18] using hRQNorm) hQSRel hSAllowed with
          ⟨hQ17,hS16⟩
        exact Or.inl ⟨hD9,hDB1,hU9,hR18,hQ17,hS16⟩
      · rcases small_d_large_ports 12 (u (i+3)) (carry d (i+4))
            (backCarry d (L+3) (i+4)) (by decide) hDT.2.2.1
            (by simpa only [hD12,hDLT] using hDT.2.2.2.2.2.2.1)
            (by simpa only [hD12,hDLT,hDBT] using hDMap) with ⟨_hDOut,hUNorm⟩
        rcases small_d_twelve_choices (u (i+3)) (backCarry d (L+3) (i+4))
            hDT.2.2.2.2.1 hUNorm with hU4 | hU5
        · exact (small_u_four_false (r (i+3)) (backCarry u (L+3) (i+4))
            hUT.2.2.2.2.1 hRLower hRNotNine
            (by simpa only [hU4.1] using hURNorm)).elim
        · rcases small_u_r_choices 5 (r (i+3)) (backCarry u (L+3) (i+4))
              hUT.2.2.2.2.1
              (by simpa only [hU5.1] using hURNorm) with hR10 | hR11
          · rcases small_r_ten_profile (q (i+3)) (s (i+3))
                (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
                (by simpa only [hR10] using hRQNorm) hQSRel with ⟨hQ,hS⟩
            exact Or.inr (Or.inl ⟨hD12,hU5.2,hU5.1,Or.inl ⟨hR10,hQ,hS⟩⟩)
          · rcases small_r_eleven_profile (q (i+3)) (s (i+3))
                (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
                (by simpa only [hR11] using hRQNorm) hQSRel hSAllowed with ⟨hQ,hS⟩
            exact Or.inr (Or.inl ⟨hD12,hU5.2,hU5.1,Or.inr ⟨hR11,hQ,hS⟩⟩)
      · rcases small_d_large_ports 13 (u (i+3)) (carry d (i+4))
            (backCarry d (L+3) (i+4)) (by decide) hDT.2.2.1
            (by simpa only [hD13,hDLT] using hDT.2.2.2.2.2.2.1)
            (by simpa only [hD13,hDLT,hDBT] using hDMap) with ⟨_hDOut,hUNorm⟩
        rcases small_d_thirteen_choices (u (i+3)) (backCarry d (L+3) (i+4))
            hDT.2.2.2.2.1 hUNorm with hU6 | hU7
        · rcases small_u_r_choices 6 (r (i+3)) (backCarry u (L+3) (i+4))
              hUT.2.2.2.2.1
              (by simpa only [hU6.1] using hURNorm) with hR12 | hR13
          · rcases small_r_twelve_profile (q (i+3)) (s (i+3))
                (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
                (by simpa only [hR12] using hRQNorm) hQSRel hSAllowed with ⟨hQ,hS⟩
            exact Or.inr (Or.inr (Or.inl ⟨hD13,Or.inl ⟨hU6.2,hU6.1,Or.inl ⟨hR12,hQ,hS⟩⟩⟩))
          · rcases small_r_thirteen_profile (q (i+3)) (s (i+3))
                (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
                (by simpa only [hR13] using hRQNorm) hQSRel with ⟨hQ,hS⟩
            exact Or.inr (Or.inr (Or.inl ⟨hD13,Or.inl ⟨hU6.2,hU6.1,Or.inr ⟨hR13,hQ,hS⟩⟩⟩))
        · rcases small_u_r_choices 7 (r (i+3)) (backCarry u (L+3) (i+4))
              hUT.2.2.2.2.1
              (by simpa only [hU7.1] using hURNorm) with hR14 | hR15
          · rcases small_r_fourteen_profile (q (i+3)) (s (i+3))
                (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
                (by simpa only [hR14] using hRQNorm) hQSRel with ⟨hQ,hS⟩
            exact Or.inr (Or.inr (Or.inl ⟨hD13,Or.inr ⟨hU7.2,hU7.1,Or.inl ⟨hR14,hQ,hS⟩⟩⟩))
          · rcases small_r_fifteen_profile (q (i+3)) (s (i+3))
                (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
                (by simpa only [hR15] using hRQNorm) hQSRel with ⟨hQ,hS⟩
            exact Or.inr (Or.inr (Or.inl ⟨hD13,Or.inr ⟨hU7.2,hU7.1,Or.inr ⟨hR15,hQ,hS⟩⟩⟩))
      · rcases small_d_large_ports 14 (u (i+3)) (carry d (i+4))
            (backCarry d (L+3) (i+4)) (by decide) hDT.2.2.1
            (by simpa only [hD14,hDLT] using hDT.2.2.2.2.2.2.1)
            (by simpa only [hD14,hDLT,hDBT] using hDMap) with ⟨_hDOut,hUNorm⟩
        rcases small_d_fourteen_choices (u (i+3)) (backCarry d (L+3) (i+4))
            hDT.2.2.2.2.1 hUNorm with hU8 | hU9
        · rcases small_u_r_choices 8 (r (i+3)) (backCarry u (L+3) (i+4))
              hUT.2.2.2.2.1
              (by simpa only [hU8.1] using hURNorm) with hR16 | hR17
          · exact (hRNotSixteen hR16).elim
          · rcases small_r_seventeen_profile (q (i+3)) (s (i+3))
                (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
                (by simpa only [hR17] using hRQNorm) hQSRel with ⟨hQ,hS⟩
            exact Or.inr (Or.inr (Or.inr ⟨hD14,Or.inl ⟨hU8.2,hU8.1,hR17,hQ,hS⟩⟩))
        · have hR18 : r (i+3)=18 :=
            small_u_nine_r_eighteen (r (i+3)) (backCarry u (L+3) (i+4))
              (by simpa only [hU9.1,hUBT] using hUT.2.2.2.2.2.2.2.2)
              (by simpa only [hU9.1] using hURNorm)
          rcases small_r_eighteen_profile (q (i+3)) (s (i+3))
              (backCarry r (L+3) (i+4)) hRT.2.2.2.2.1
              (by simpa only [hR18] using hRQNorm) hQSRel hSAllowed with ⟨hQ,hS⟩
          exact Or.inr (Or.inr (Or.inr ⟨hD14,Or.inr ⟨hU9.2,hU9.1,hR18,hQ,hS⟩⟩))
    exact ⟨hGuarded,hAD,hBridge,hUOut,hRLowT,hROut,hURNorm,hRQNorm,hProfiles⟩
  · exact (small_zero_two_false (v (i+1)) hVZero hB.2.2.2.2.2.2.1).elim

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVCorrelated

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVCorrelated.three_growing_zero_following_a9_zero_v_correlated
