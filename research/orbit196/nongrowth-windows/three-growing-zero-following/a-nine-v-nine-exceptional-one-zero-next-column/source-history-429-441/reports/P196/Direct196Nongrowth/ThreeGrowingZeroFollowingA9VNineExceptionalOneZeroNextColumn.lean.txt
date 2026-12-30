import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNext

/-!
SOURCE_ONLY_UNCOMPILED.
The unchanged original63 interface and entire parent result are retained.
At T=i+7 the inherited SAME D/U/R/Q low bits are 0/0/1/1 and reflected
bits are 1/1/0/1. The exact columns imply D_T in {9,14,16,17}, with the
correlated U/R/Q/S rows and outgoing ports stated below.
The relation S_T+9=Q_T retains the growing Q predecessor at J=i+6.
All earlier E/A/F phases and free S/V bits remain in the whole parent.
No guardT, new room premise, finite search, ray, or realization is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumn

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

private theorem scalar_t_indices (L i : Nat) (_h : i+7<L) :
    0<i+7 ∧ i+7<L+3 ∧ i+7-1=i+6 := by
  omega

private theorem small_reflected_one_lower (x b : Nat)
    (_hb : b≤1) (_h : 10≤x+b) : 9≤x := by
  omega

private theorem small_reflected_zero_upper (x b : Nat)
    (_h : x+b≤9) : x≤9 := by
  omega

private theorem small_u_upper (y z c b : Nat)
    (_hz : z≤9) (_hc : c≤1)
    (_h : z+10*(c+1)=2*y+b) : y≤14 := by
  omega

private theorem small_q_low_one (x c : Nat)
    (_hx : 9≤x) (_hc : c≤1) (_h : x+1≤10*c+9) : c=1 := by
  omega

private theorem small_s_balance (s q : Nat)
    (_h : s+20=q+11) : s+9=q := by
  omega

private theorem small_s_upper (s q : Nat)
    (_hq : q≤18) (_h : s+9=q) : s≤9 := by
  omega

private theorem small_d_candidates (x y c b : Nat)
    (_hx : 9≤x) (_hy : 9≤y) (_hyUpper : y≤14)
    (_hc : c≤1) (_hb : b≤1) (_hWindow : x≤10*c+9)
    (_hMap : y+10*(c+1)=2*x+b) :
    x=9 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 := by
  omega

private theorem small_fifteen_u (y c b : Nat)
    (_hc : c≤1) (_hb : b≤1) (_hWindow : 15≤10*c+9)
    (_hMap : y+10*(c+1)=30+b) : y=10 ∨ y=11 := by
  omega

private theorem small_fifteen_r (y z c b : Nat)
    (_hy : y=10 ∨ y=11) (_hc : c≤1) (_hb : b≤1)
    (_hWindow : y≤10*c+9) (_hMap : z+10*(c+1)=2*y+b) :
    z≤3 := by
  omega

private theorem small_small_r_q_false (z q c b : Nat)
    (_hz : z≤3) (_hq : 9≤q) (_hb : b≤1)
    (_hWindow : 10*c≤z+1) (_hMap : q+10*c=2*z+1+b) : False := by
  omega

private theorem small_without_fifteen (x : Nat)
    (_h : x=9 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17) (_hne : x≠15) :
    x=9 ∨ x=14 ∨ x=16 ∨ x=17 := by
  omega

private theorem small_nine_u (y c b : Nat)
    (_hy : 9≤y) (_hb : b≤1) (_hWindow : 10*c≤9)
    (_hMap : y+10*(c+1)=18+b) :
    y=9 ∧ c=0 ∧ b=1 := by
  omega

private theorem small_fourteen_u (y c b : Nat)
    (_hy : 9≤y) (_hc : c≤1) (_hb : b≤1)
    (_hWindow : 14≤10*c+9) (_hMap : y+10*(c+1)=28+b) :
    y=9 ∧ c=1 ∧ b=1 := by
  omega

private theorem small_nine_r (z c b : Nat)
    (_hb : b≤1) (_hLow : 10*c≤9) (_hBack : 10≤9+b)
    (_hMap : z+10*(c+1)=18+b) :
    z=9 ∧ c=0 ∧ b=1 := by
  omega

private theorem small_nine_q (q c b : Nat)
    (_hc : c≤1) (_hLow : 10≤10*c+9) (_hBack : 9+b≤9)
    (_hMap : q+10*c=19+b) :
    q=9 ∧ c=1 ∧ b=0 := by
  omega

private theorem small_nine_back (b : Nat)
    (_hb : b≤1) (_h : 10≤9+b) : b=1 := by
  omega

private theorem small_zero_s (s : Nat) (_h : s+9=9) : s=0 := by
  omega

private theorem small_sixteen_u (y c b : Nat)
    (_hc : c≤1) (_hb : b≤1) (_hWindow : 16≤10*c+9)
    (_hMap : y+10*(c+1)=32+b) :
    (y=12 ∨ y=13) ∧ c=1 := by
  omega

private theorem small_sixteen_r (y z c b : Nat)
    (_hy : y=12 ∨ y=13) (_hc : c≤1) (_hb : b≤1)
    (_hWindow : y≤10*c+9) (_hMap : z+10*(c+1)=2*y+b) :
    4≤z ∧ z≤7 ∧ c=1 := by
  omega

private theorem small_sixteen_q (z q c b : Nat)
    (_hzLower : 4≤z) (_hzUpper : z≤7) (_hb : b≤1)
    (_hWindow : 10*c≤z+1) (_hMap : q+10*c=2*z+1+b) :
    9≤q ∧ q≤16 ∧ c=0 := by
  omega

private theorem small_sixteen_s (s q : Nat)
    (_hq : q≤16) (_h : s+9=q) : s≤7 := by
  omega

private theorem small_seventeen_u (y c b : Nat)
    (_hy : y≤14) (_hc : c≤1) (_hb : b≤1)
    (_hWindow : 17≤10*c+9) (_hMap : y+10*(c+1)=34+b) :
    y=14 ∧ c=1 ∧ b=0 := by
  omega

private theorem small_seventeen_r (z c b : Nat)
    (_hc : c≤1) (_hb : b≤1) (_hWindow : 14≤10*c+9)
    (_hMap : z+10*(c+1)=28+b) :
    c=1 ∧ ((z=8 ∧ b=0) ∨ (z=9 ∧ b=1)) := by
  omega

private theorem small_eight_q (q c b : Nat)
    (_hb : b≤1) (_hWindow : 10*c≤9) (_hMap : q+10*c=17+b) :
    (q=17 ∨ q=18) ∧ c=0 := by
  omega

private theorem small_eight_nine_s (s q : Nat)
    (_hq : q=17 ∨ q=18) (_h : s+9=q) : s=8 ∨ s=9 := by
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_next_column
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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0) :
    ((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
    backCarry e (L+2) (i+3)=0 ∧
    9≤d (i+4) ∧ d (i+4)≤13 ∧ u (i+4)≤9 ∧ s (i+4)≤9 ∧
    carry d (i+5)=1 ∧ carry u (i+5)=0 ∧
    v (i+4)+10*carry s (i+5)=2*s (i+4)+1+backCarry s (L+4) (i+5) ∧
    ((d (i+3)=12 ∧ carry r (i+5)=0 ∧
      ((d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=2 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=3 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=10 ∧ u (i+4)=2 ∧ r (i+4)=5 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=14 ∧ s (i+4)=6) ∨
      (d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=8 ∧ q (i+4)=17 ∧ s (i+4)=9))) ∨
     (d (i+3)=13 ∧ carry r (i+5)=1 ∧
      ((d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=9 ∧ q (i+4)=0 ∧ s (i+4)=1) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=12 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=13 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=0) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=1) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=15 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=14 ∧ s (i+4)=6))))) ∧
    (f 0=18 ∧ a 0=9 ∧ e 0=10) ∧ i+4<L ∧
    (a (i+3)=d (i+3) ∧ e (i+3)+10=d (i+3) ∧
      carry a (i+4)=1 ∧ backCarry a (L+1) (i+3)=1) ∧
    ((f (i+3)+9=d (i+3) ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=d (i+3) ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    e (i+4)≤9 ∧ carry e (i+5)=0 ∧
    d (i+4)=e (i+4)+e (i+3)+backCarry e (L+2) (i+4) ∧
    e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+d (i+3)+1+backCarry a (L+1) (i+4) ∧
    a (i+4)+10*carry f (i+5)+9=
      f (i+4)+d (i+3)+backCarry f L (i+4) ∧
    ((d (i+3)=12 ∧
      ((d (i+4)=9 ∧ e (i+4)=7 ∧
        ((a (i+4)=4 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=13 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1))) ∨
       (d (i+4)=10 ∧ e (i+4)=8 ∧ a (i+4)=5 ∧
        (f (i+4)=2 ∨ f (i+4)=11)) ∨
       (d (i+4)=11 ∧ e (i+4)=9 ∧ a (i+4)=6 ∧
        (f (i+4)=3 ∨ f (i+4)=12)))) ∨
     (d (i+3)=13 ∧
      ((d (i+4)=11 ∧ e (i+4)=8 ∧
        ((a (i+4)=4 ∧ (f (i+4)=0 ∨ f (i+4)=9)) ∨
         (a (i+4)=13 ∧ (f (i+4)=9 ∨ f (i+4)=18)))) ∨
       ((d (i+4)=12 ∨ d (i+4)=13) ∧ e (i+4)=9 ∧
        ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1))))))) ∧
    (d (i+3)=13 ∧ d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧
      q (i+4)=9 ∧ e (i+4)=9) ∧
    (carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
      backCarry s (L+4) (i+4)=0 ∧ backCarry v (L+4) (i+4)=0) ∧
    i+5<L ∧ i+6<L ∧
    (carry d (i+5)=1 ∧ carry u (i+5)=0 ∧ carry r (i+5)=1 ∧
      carry q (i+5)=1 ∧ carry s (i+5)=0 ∧ carry v (i+5)=0) ∧
    (backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=0 ∧
      backCarry r (L+3) (i+5)=0 ∧ backCarry q (L+3) (i+5)=s (i+4) ∧
      backCarry e (L+2) (i+5)=1 ∧ backCarry a (L+1) (i+5)=0) ∧
    d (i+5)≤1 ∧ e (i+5)=d (i+5)+10 ∧ a (i+5)=d (i+5)+5 ∧
    (carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry a (i+6)=0 ∧ carry e (i+6)=1) ∧
    (u (i+5)=2*d (i+5)+1+backCarry d (L+3) (i+6) ∧
      r (i+5)=2*u (i+5)+backCarry u (L+3) (i+6) ∧
      q (i+5)+10*carry r (i+6)=2*r (i+5)+1+backCarry r (L+3) (i+6) ∧
      s (i+5)+10*(carry q (i+6)+s (i+4))=q (i+5)+9+1+s (i+4) ∧
      v (i+5)+10*(carry s (i+6)+backCarry s (L+4) (i+5))=
        2*s (i+5)+backCarry s (L+4) (i+6)) ∧
    f (i+5)≤16 ∧
    ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10) ∧
        ((f (i+5)+1=a (i+5) ∧ carry f (i+6)=0 ∧ backCarry f L (i+5)=0) ∨
         (f (i+5)=a (i+5)+8 ∧ carry f (i+6)=1 ∧ backCarry f L (i+5)=1)) ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ (f (i+5)=4 ∨ f (i+5)=13)) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ (f (i+5)=5 ∨ f (i+5)=14)))) ∨
      (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+5)=0 ∧
        backCarry f L (i+5)=1 ∧ carry f (i+6)=1 ∧
        f (i+5)=a (i+5)+10 ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ f (i+5)=15) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ f (i+5)=16)))) ∧
    ((s (i+4)=0 ∧ v (i+4)=2 ∧
      backCarry s (L+4) (i+5)=1 ∧ backCarry v (L+4) (i+5)=1 ∧
      ((d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=2 ∧ q (i+5)=5 ∧ s (i+5)=15) ∨
        (d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=2 ∧ q (i+5)=6 ∧ s (i+5)=16) ∨
        (d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=3 ∧ q (i+5)=7 ∧ s (i+5)=17) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=9 ∧ s (i+5)=9) ∨
        (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧ s (i+5)=9)) ∧
      ((s (i+5)=9 ∧ v (i+5)=9 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0 ∧
         backCarry s (L+4) (i+6)=1 ∧ backCarry v (L+4) (i+6)=1) ∨
       (carry s (i+6)=1 ∧ carry v (i+6)=1 ∧
        ((s (i+5)=15 ∧ (v (i+5)=10 ∨ v (i+5)=11)) ∨
         (s (i+5)=16 ∧ (v (i+5)=12 ∨ v (i+5)=13)) ∨
         (s (i+5)=17 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0))))) ∨
     (s (i+4)=1 ∧ v (i+4)=3 ∧ backCarry s (L+4) (i+5)=0 ∧
      carry s (i+6)=0 ∧
      ((d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=9 ∧ s (i+5)=0) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=10 ∧ s (i+5)=1) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=5 ∧ q (i+5)=11 ∧ s (i+5)=2) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=6 ∧ q (i+5)=13 ∧ s (i+5)=4) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=6 ∧ q (i+5)=14 ∧ s (i+5)=5) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=7 ∧ q (i+5)=15 ∧ s (i+5)=6) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=7 ∧ q (i+5)=16 ∧ s (i+5)=7) ∨
        (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧ s (i+5)=0)) ∧
      v (i+5)=2*s (i+5)+backCarry s (L+4) (i+6) ∧
      ((s (i+5)=0 ∧ (v (i+5)=0 ∨ v (i+5)=1)) ∨
       (s (i+5)=1 ∧ (v (i+5)=2 ∨ v (i+5)=3)) ∨
       (s (i+5)=2 ∧ v (i+5)=4 ∧ backCarry s (L+4) (i+6)=0) ∨
       (s (i+5)=4 ∧ v (i+5)=9 ∧ backCarry s (L+4) (i+6)=1 ∧
         backCarry v (L+4) (i+6)=1) ∨
       (s (i+5)=5 ∧ (v (i+5)=10 ∨ v (i+5)=11)) ∨
       (s (i+5)=6 ∧ (v (i+5)=12 ∨ v (i+5)=13)) ∨
       (s (i+5)=7 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0))))) ∧
    (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧
      s (i+5)=0 ∧ v (i+5)=0 ∧ a (i+5)=6 ∧ e (i+5)=11) ∧
    backCarry v (L+4) (i+5)=0 ∧ i+7<L ∧
    (d (i+6)=9 ∧ u (i+6)=9 ∧ r (i+6)=9 ∧ q (i+6)=9 ∧ s (i+6)=0) ∧
    v (i+6)=backCarry s (L+4) (i+7) ∧ v (i+6)≤1 ∧
    (carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry r (i+6)=1 ∧
      carry q (i+6)=1 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0) ∧
    (backCarry d (L+3) (i+6)=1 ∧ backCarry u (L+3) (i+6)=1 ∧
      backCarry r (L+3) (i+6)=0 ∧ backCarry q (L+3) (i+6)=1 ∧
      backCarry s (L+4) (i+6)=0 ∧ backCarry v (L+4) (i+6)=0) ∧
    (carry d (i+7)=0 ∧ carry u (i+7)=0 ∧ carry r (i+7)=1 ∧
      carry q (i+7)=1 ∧ carry s (i+7)=0 ∧ carry v (i+7)=0) ∧
    (backCarry d (L+3) (i+7)=1 ∧ backCarry u (L+3) (i+7)=1 ∧
      backCarry r (L+3) (i+7)=0 ∧ backCarry q (L+3) (i+7)=1) ∧
    (backCarry s (L+4) (i+7)≤1 ∧ backCarry v (L+4) (i+7)≤1) ∧
    ((e (i+6)=7 ∧ a (i+6)=10 ∧ carry e (i+7)=0 ∧
            backCarry e (L+2) (i+6)=0 ∧ carry a (i+7)=1 ∧
            backCarry a (L+1) (i+6)=1) ∨
          (e (i+6)=16 ∧ a (i+6)=9 ∧ carry e (i+7)=1 ∧
            backCarry e (L+2) (i+6)=1 ∧ carry a (i+7)=0 ∧
            backCarry a (L+1) (i+6)=1)) ∧
    ((a (i+4)=5 ∧ (f (i+5)=5 ∨ f (i+5)=14) ∧
            ((f (i+6)+5=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
             (f (i+6)=a (i+6)+4 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1))) ∨
          (a (i+4)=14 ∧ f (i+5)=16 ∧
            ((f (i+6)+7=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
             (f (i+6)=a (i+6)+2 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1)))) ∧ f (i+6)≤14) ∧
    (9≤d (i+7) ∧ 9≤u (i+7) ∧ u (i+7)≤14 ∧
      r (i+7)≤9 ∧ 9≤q (i+7) ∧ q (i+7)≤18 ∧ s (i+7)≤9) ∧
    carry q (i+8)=1 ∧
    (backCarry d (L+3) (i+8)≤1 ∧ backCarry u (L+3) (i+8)≤1 ∧
      backCarry r (L+3) (i+8)≤1 ∧ backCarry q (L+3) (i+8)≤1) ∧
    (u (i+7)+10*(carry d (i+8)+1)=
        2*d (i+7)+backCarry d (L+3) (i+8) ∧
      r (i+7)+10*(carry u (i+8)+1)=
        2*u (i+7)+backCarry u (L+3) (i+8) ∧
      q (i+7)+10*carry r (i+8)=
        2*r (i+7)+1+backCarry r (L+3) (i+8) ∧
      s (i+7)+9=q (i+7)) ∧
    (d (i+7)=9 ∨ d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) ∧
    ((d (i+7)=9 ∧ u (i+7)=9 ∧ r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧
       carry d (i+8)=0 ∧ carry u (i+8)=0 ∧ carry r (i+8)=1 ∧
       backCarry d (L+3) (i+8)=1 ∧ backCarry u (L+3) (i+8)=1 ∧
       backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∨
     (d (i+7)=14 ∧ u (i+7)=9 ∧ r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=0 ∧ carry r (i+8)=1 ∧
       backCarry d (L+3) (i+8)=1 ∧ backCarry u (L+3) (i+8)=1 ∧
       backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∨
     (d (i+7)=16 ∧ (u (i+7)=12 ∨ u (i+7)=13) ∧
       4≤r (i+7) ∧ r (i+7)≤7 ∧ 9≤q (i+7) ∧ q (i+7)≤16 ∧ s (i+7)≤7 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ carry r (i+8)=0) ∨
     (d (i+7)=17 ∧ u (i+7)=14 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ backCarry d (L+3) (i+8)=0 ∧
       ((r (i+7)=8 ∧ (q (i+7)=17 ∨ q (i+7)=18) ∧
           (s (i+7)=8 ∨ s (i+7)=9) ∧ carry r (i+8)=0 ∧
           backCarry u (L+3) (i+8)=0) ∨
        (r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧ carry r (i+8)=1 ∧
           backCarry u (L+3) (i+8)=1 ∧ backCarry r (L+3) (i+8)=0 ∧
           backCarry q (L+3) (i+8)=1)))) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNext.three_growing_zero_following_a9_v_nine_exceptional_one_zero_next
    f a e d L i hf ha he hi hRoom hFG
    hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
    hDi hSmall hZero u r q s hd hu hr hq hDNG
    hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
    hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
    hNextGuard hSHOne hSKZero
  refine ⟨hWhole, ?_⟩
  rcases hWhole with
    ⟨_hOld,_hKFixed,_hBVK,hTRoom,hJFixed,_hVJ,_hVJSmall,
      _hJLows,hJBacks,hTLows,hTBacks,_hSVBits,_hEAPhase,_hFPhase,_hFSmall⟩
  rcases hJFixed with ⟨_hDJ,_hUJ,_hRJ,hQJ,_hSJ⟩
  rcases hJBacks with ⟨_hBDJ,_hBUJ,_hBRJ,hBQJ,_hBSJ,_hBVJ⟩
  rcases hTLows with ⟨hLDT,hLUT,hLRT,hLQT,_hLST,_hLVT⟩
  rcases hTBacks with ⟨hBDT,hBUT,hBRT,hBQT⟩
  rcases scalar_t_indices L i hTRoom with ⟨hTPos,hTNRoom,hTPred⟩
  have hDc := column_constraints d (L+3) (i+7) hd hTNRoom
  have hUc := column_constraints u (L+3) (i+7) hu hTNRoom
  have hRc := column_constraints r (L+3) (i+7) hr hTNRoom
  have hQc := column_constraints q (L+3) (i+7) hq hTNRoom
  have hDMap := nongrowing_balance d (L+3) (i+7) hd hTNRoom hDNG
  have hUMap := nongrowing_balance u (L+3) (i+7) hu hTNRoom hUNG
  have hRMap := nongrowing_balance r (L+3) (i+7) hr hTNRoom hRNG
  have hQMap := growing_balance q (L+3) (i+7) hq hTPos hTNRoom hQG
  rw [hDU (i+7) hTNRoom] at hDMap
  rw [hUR (i+7) hTNRoom] at hUMap
  rw [hRQ (i+7) hTNRoom] at hRMap
  rw [hQS (i+7) hTNRoom] at hQMap
  have hDM : u (i+7)+10*(carry d (i+8)+1)=
      2*d (i+7)+backCarry d (L+3) (i+8) := by
    simpa only [hLDT,hBDT,Nat.add_zero] using hDMap
  have hUM : r (i+7)+10*(carry u (i+8)+1)=
      2*u (i+7)+backCarry u (L+3) (i+8) := by
    simpa only [hLUT,hBUT,Nat.add_zero] using hUMap
  have hRM : q (i+7)+10*carry r (i+8)=
      2*r (i+7)+1+backCarry r (L+3) (i+8) := by
    simpa only [hLRT,hBRT,Nat.add_zero] using hRMap
  have hDLower : 9≤d (i+7) :=
    small_reflected_one_lower (d (i+7)) (backCarry d (L+3) (i+8))
      hDc.2.2.2.2.1
      (by simpa only [hBDT,Nat.mul_one] using hDc.2.2.2.2.2.2.2.1)
  have hULower : 9≤u (i+7) :=
    small_reflected_one_lower (u (i+7)) (backCarry u (L+3) (i+8))
      hUc.2.2.2.2.1
      (by simpa only [hBUT,Nat.mul_one] using hUc.2.2.2.2.2.2.2.1)
  have hRUpper : r (i+7)≤9 :=
    small_reflected_zero_upper (r (i+7)) (backCarry r (L+3) (i+8))
      (by simpa only [hBRT,Nat.mul_zero,Nat.zero_add]
        using hRc.2.2.2.2.2.2.2.2)
  have hQLower : 9≤q (i+7) :=
    small_reflected_one_lower (q (i+7)) (backCarry q (L+3) (i+8))
      hQc.2.2.2.2.1
      (by simpa only [hBQT,Nat.mul_one] using hQc.2.2.2.2.2.2.2.1)
  have hUUpper : u (i+7)≤14 :=
    small_u_upper (u (i+7)) (r (i+7))
      (carry u (i+8)) (backCarry u (L+3) (i+8))
      hRUpper hUc.2.2.1 hUM
  have hLQN : carry q (i+8)=1 :=
    small_q_low_one (q (i+7)) (carry q (i+8))
      hQLower hQc.2.2.1
      (by simpa only [hLQT] using hQc.2.2.2.2.2.2.1)
  have hSM : s (i+7)+9=q (i+7) :=
    small_s_balance (s (i+7)) (q (i+7))
      (by simpa only [hTPred,hQJ,hBQJ,hLQT,hBQT,hLQN] using hQMap)
  have hSUpper : s (i+7)≤9 :=
    small_s_upper (s (i+7)) (q (i+7)) hQc.1 hSM
  have hDCandidates := small_d_candidates
      (d (i+7)) (u (i+7)) (carry d (i+8)) (backCarry d (L+3) (i+8))
      hDLower hULower hUUpper hDc.2.2.1 hDc.2.2.2.2.1
      (by simpa only [hLDT,Nat.add_zero] using hDc.2.2.2.2.2.2.1) hDM
  have hDNotFifteen : d (i+7)≠15 := by
    intro hDFifteen
    have hU := small_fifteen_u (u (i+7))
        (carry d (i+8)) (backCarry d (L+3) (i+8))
        hDc.2.2.1 hDc.2.2.2.2.1
        (by simpa only [hDFifteen,hLDT,Nat.add_zero] using hDc.2.2.2.2.2.2.1)
        (by simpa only [hDFifteen] using hDM)
    have hR := small_fifteen_r (u (i+7)) (r (i+7))
        (carry u (i+8)) (backCarry u (L+3) (i+8))
        hU hUc.2.2.1 hUc.2.2.2.2.1
        (by simpa only [hLUT,Nat.add_zero] using hUc.2.2.2.2.2.2.1) hUM
    exact small_small_r_q_false (r (i+7)) (q (i+7))
      (carry r (i+8)) (backCarry r (L+3) (i+8))
      hR hQLower hRc.2.2.2.2.1
      (by simpa only [hLRT] using hRc.2.2.2.2.2.1) hRM
  have hDRange := small_without_fifteen (d (i+7)) hDCandidates hDNotFifteen
  refine ⟨⟨hDLower,hULower,hUUpper,hRUpper,hQLower,hQc.1,hSUpper⟩,hLQN,
    ⟨hDc.2.2.2.2.1,hUc.2.2.2.2.1,hRc.2.2.2.2.1,hQc.2.2.2.2.1⟩,
    ⟨hDM,hUM,hRM,hSM⟩,hDRange,?_⟩
  rcases hDRange with hDNine | hDFourteen | hDSixteen | hDSeventeen
  · have hUP := small_nine_u (u (i+7))
        (carry d (i+8)) (backCarry d (L+3) (i+8))
        hULower hDc.2.2.2.2.1
        (by simpa only [hDNine,hLDT,Nat.add_zero] using hDc.2.2.2.2.2.1)
        (by simpa only [hDNine] using hDM)
    have hRP := small_nine_r (r (i+7))
        (carry u (i+8)) (backCarry u (L+3) (i+8))
        hUc.2.2.2.2.1
        (by simpa only [hUP.1,hLUT,Nat.add_zero] using hUc.2.2.2.2.2.1)
        (by simpa only [hUP.1,hBUT,Nat.mul_one] using hUc.2.2.2.2.2.2.2.1)
        (by simpa only [hUP.1] using hUM)
    have hQP := small_nine_q (q (i+7))
        (carry r (i+8)) (backCarry r (L+3) (i+8))
        hRc.2.2.1
        (by simpa only [hRP.1,hLRT] using hRc.2.2.2.2.2.2.1)
        (by simpa only [hRP.1,hBRT,Nat.mul_zero,Nat.zero_add]
          using hRc.2.2.2.2.2.2.2.2)
        (by simpa only [hRP.1] using hRM)
    have hSZero : s (i+7)=0 :=
      small_zero_s (s (i+7)) (by simpa only [hQP.1] using hSM)
    have hBQOne : backCarry q (L+3) (i+8)=1 :=
      small_nine_back (backCarry q (L+3) (i+8)) hQc.2.2.2.2.1
        (by simpa only [hQP.1,hBQT,Nat.mul_one] using hQc.2.2.2.2.2.2.2.1)
    exact Or.inl ⟨hDNine,hUP.1,hRP.1,hQP.1,hSZero,
      hUP.2.1,hRP.2.1,hQP.2.1,hUP.2.2,hRP.2.2,hQP.2.2,hBQOne⟩
  · have hUP := small_fourteen_u (u (i+7))
        (carry d (i+8)) (backCarry d (L+3) (i+8))
        hULower hDc.2.2.1 hDc.2.2.2.2.1
        (by simpa only [hDFourteen,hLDT,Nat.add_zero] using hDc.2.2.2.2.2.2.1)
        (by simpa only [hDFourteen] using hDM)
    have hRP := small_nine_r (r (i+7))
        (carry u (i+8)) (backCarry u (L+3) (i+8))
        hUc.2.2.2.2.1
        (by simpa only [hUP.1,hLUT,Nat.add_zero] using hUc.2.2.2.2.2.1)
        (by simpa only [hUP.1,hBUT,Nat.mul_one] using hUc.2.2.2.2.2.2.2.1)
        (by simpa only [hUP.1] using hUM)
    have hQP := small_nine_q (q (i+7))
        (carry r (i+8)) (backCarry r (L+3) (i+8))
        hRc.2.2.1
        (by simpa only [hRP.1,hLRT] using hRc.2.2.2.2.2.2.1)
        (by simpa only [hRP.1,hBRT,Nat.mul_zero,Nat.zero_add]
          using hRc.2.2.2.2.2.2.2.2)
        (by simpa only [hRP.1] using hRM)
    have hSZero : s (i+7)=0 :=
      small_zero_s (s (i+7)) (by simpa only [hQP.1] using hSM)
    have hBQOne : backCarry q (L+3) (i+8)=1 :=
      small_nine_back (backCarry q (L+3) (i+8)) hQc.2.2.2.2.1
        (by simpa only [hQP.1,hBQT,Nat.mul_one] using hQc.2.2.2.2.2.2.2.1)
    exact Or.inr (Or.inl ⟨hDFourteen,hUP.1,hRP.1,hQP.1,hSZero,
      hUP.2.1,hRP.2.1,hQP.2.1,hUP.2.2,hRP.2.2,hQP.2.2,hBQOne⟩)
  · have hUP := small_sixteen_u (u (i+7))
        (carry d (i+8)) (backCarry d (L+3) (i+8))
        hDc.2.2.1 hDc.2.2.2.2.1
        (by simpa only [hDSixteen,hLDT,Nat.add_zero] using hDc.2.2.2.2.2.2.1)
        (by simpa only [hDSixteen] using hDM)
    have hRP := small_sixteen_r (u (i+7)) (r (i+7))
        (carry u (i+8)) (backCarry u (L+3) (i+8))
        hUP.1 hUc.2.2.1 hUc.2.2.2.2.1
        (by simpa only [hLUT,Nat.add_zero] using hUc.2.2.2.2.2.2.1) hUM
    have hQP := small_sixteen_q (r (i+7)) (q (i+7))
        (carry r (i+8)) (backCarry r (L+3) (i+8))
        hRP.1 hRP.2.1 hRc.2.2.2.2.1
        (by simpa only [hLRT] using hRc.2.2.2.2.2.1) hRM
    have hSSeven : s (i+7)≤7 :=
      small_sixteen_s (s (i+7)) (q (i+7)) hQP.2.1 hSM
    exact Or.inr (Or.inr (Or.inl
      ⟨hDSixteen,hUP.1,hRP.1,hRP.2.1,hQP.1,hQP.2.1,hSSeven,
        hUP.2,hRP.2.2,hQP.2.2⟩))
  · have hUP := small_seventeen_u (u (i+7))
        (carry d (i+8)) (backCarry d (L+3) (i+8))
        hUUpper hDc.2.2.1 hDc.2.2.2.2.1
        (by simpa only [hDSeventeen,hLDT,Nat.add_zero] using hDc.2.2.2.2.2.2.1)
        (by simpa only [hDSeventeen] using hDM)
    have hRP := small_seventeen_r (r (i+7))
        (carry u (i+8)) (backCarry u (L+3) (i+8))
        hUc.2.2.1 hUc.2.2.2.2.1
        (by simpa only [hUP.1,hLUT,Nat.add_zero] using hUc.2.2.2.2.2.2.1)
        (by simpa only [hUP.1] using hUM)
    refine Or.inr (Or.inr (Or.inr
      ⟨hDSeventeen,hUP.1,hUP.2.1,hRP.1,hUP.2.2,?_⟩))
    rcases hRP.2 with hREight | hRNine
    · have hQP := small_eight_q (q (i+7))
          (carry r (i+8)) (backCarry r (L+3) (i+8))
          hRc.2.2.2.2.1
          (by simpa only [hREight.1,hLRT] using hRc.2.2.2.2.2.1)
          (by simpa only [hREight.1] using hRM)
      have hSEightNine := small_eight_nine_s (s (i+7)) (q (i+7)) hQP.1 hSM
      exact Or.inl ⟨hREight.1,hQP.1,hSEightNine,hQP.2,hREight.2⟩
    · have hQP := small_nine_q (q (i+7))
          (carry r (i+8)) (backCarry r (L+3) (i+8))
          hRc.2.2.1
          (by simpa only [hRNine.1,hLRT] using hRc.2.2.2.2.2.2.1)
          (by simpa only [hRNine.1,hBRT,Nat.mul_zero,Nat.zero_add]
            using hRc.2.2.2.2.2.2.2.2)
          (by simpa only [hRNine.1] using hRM)
      have hSZero : s (i+7)=0 :=
        small_zero_s (s (i+7)) (by simpa only [hQP.1] using hSM)
      have hBQOne : backCarry q (L+3) (i+8)=1 :=
        small_nine_back (backCarry q (L+3) (i+8)) hQc.2.2.2.2.1
          (by simpa only [hQP.1,hBQT,Nat.mul_one] using hQc.2.2.2.2.2.2.2.1)
      exact Or.inr ⟨hRNine.1,hQP.1,hSZero,hQP.2.1,hRNine.2,hQP.2.2,hBQOne⟩

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumn

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumn.three_growing_zero_following_a9_v_nine_exceptional_one_zero_next_column
