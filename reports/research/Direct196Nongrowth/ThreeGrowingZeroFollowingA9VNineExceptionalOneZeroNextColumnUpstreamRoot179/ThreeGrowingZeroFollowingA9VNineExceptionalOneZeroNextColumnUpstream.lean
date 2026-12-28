import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumn

/-! SOURCE_ONLY_UNCOMPILED. Root179/fence1, p196-r179-one-zero-t17-upstream63.
The original63 frame and whole raw T=i+7 result are retained. No guardT or
room assumption is added. Every growing balance uses the CURRENT low carry.
The high-D implications retain D_T17 with E_T9/A_T8; they do not exclude it.
Existing F phases rule out A_T17. No D_T9 refinement is claimed here. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumnUpstream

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

private theorem small_nine_back_next (n : Nat)
    (hn : n≤1) (h : 10≤9+n) : n=1 := by
  omega

private theorem small_a_next_upper (x y n b k : Nat)
    (hb : b≤1) (hCol : x≤10*n+9)
    (hMap : y+10*n=x+k+b) : y≤k+10 := by
  omega

private theorem upstream_t_indices (L i : Nat) (hT : i+7<L) :
    0<i+7 ∧ i+7<L+1 ∧ i+7<L+2 ∧ i+6<L+1 ∧ i+7-1=i+6 := by
  omega

private theorem small_low_predecessor_upper (x a : Nat)
    (ha : a≤10) (h : x+5=a ∨ x+7=a) : x≤5 := by
  omega

private theorem small_upper_fifteen (y k : Nat)
    (hk : k≤5) (hy : y≤k+10) : y≤15 := by
  omega

private theorem small_high_growing_upper (x y n b k : Nat)
    (hk : k≤14) (hb : b≤1) (hCol : x+1≤10*n+9)
    (hMap : y+10*(n+1)=x+k+1+b) : y≤15 := by
  omega

private theorem small_e_seven_high (e d c b n : Nat)
    (hCol : ScalarColumn e 0 c b n)
    (hd : d=14 ∨ d=16 ∨ d=17)
    (hMap : d+10*c=e+7+b) :
    (d=14 ∧ (e=7 ∨ e=16)) ∨
    (d=16 ∧ (e=9 ∨ e=18)) ∨
    (d=17 ∧ e=9) := by
  rcases hCol with ⟨he,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases hd with h14 | h16 | h17 <;> omega

private theorem small_a_ten_high (a e c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (he : e=7 ∨ e=9 ∨ e=16 ∨ e=18)
    (ha : a≤15)
    (hMap : e+10*(c+1)=a+11+b) :
    (e=7 ∧ (a=6 ∨ a=15)) ∨ (e=9 ∧ a=8) := by
  rcases hCol with ⟨hBound,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases he with h7 | h9 | h16 | h18 <;> omega

private theorem small_e_sixteen_high (e d c b n : Nat)
    (hCol : ScalarColumn e 1 c b n)
    (hd : d=14 ∨ d=16 ∨ d=17)
    (hMap : d+10*(c+1)=e+16+1+b) :
    e=7 ∨ e=16 ∨ e=18 := by
  rcases hCol with ⟨he,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases hd with h14 | h16 | h17 <;> omega

private theorem small_a_nine_high_false (a e c n : Nat)
    (hCol : ScalarColumn a 0 c 1 n)
    (he : e=7 ∨ e=16 ∨ e=18)
    (ha : a≤15)
    (hMap : e+10*(c+1)=a+10) : False := by
  rcases hCol with ⟨hBound,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases he with h7 | h16 | h18 <;> omega

private theorem small_high_profile_ports (d e a : Nat)
    (hE : (d=14 ∧ (e=7 ∨ e=16)) ∨
      (d=16 ∧ (e=9 ∨ e=18)) ∨ (d=17 ∧ e=9))
    (hA : (e=7 ∧ (a=6 ∨ a=15)) ∨ (e=9 ∧ a=8)) :
    (d=14 → e=7 ∧ (a=6 ∨ a=15)) ∧
    ((d=16 ∨ d=17) → e=9 ∧ a=8) := by
  constructor <;> intro hd <;> omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_next_column_upstream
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
    (((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
           backCarry q (L+3) (i+8)=1))))) ∧
    ((d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) →
      e (i+6)=7 ∧ a (i+6)=10) ∧
    (d (i+7)=14 → e (i+7)=7 ∧ (a (i+7)=6 ∨ a (i+7)=15)) ∧
    ((d (i+7)=16 ∨ d (i+7)=17) → e (i+7)=9 ∧ a (i+7)=8) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumn.three_growing_zero_following_a9_v_nine_exceptional_one_zero_next_column
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard hSHOne hSKZero
  have hRetained := hWhole
  rcases hWhole with
    ⟨hPrior,_hTBounds,_hLQNext,_hNextBits,_hTMaps,_hDValues,_hTRows⟩
  rcases hPrior with
    ⟨_hOld,_hKFixed,_hBVK,hTRoom,_hJFixed,_hVJ,_hVJSmall,
      _hJLows,_hJBacks,_hTLows,_hTBacks,_hSVBits,hEAPhase,hFPhase,hFSmall⟩
  rcases upstream_t_indices L i hTRoom with
    ⟨hTPos,hATRoom,hETRoom,hAJRoom,hTPred⟩
  have hFcT : ScalarColumn (f (i+7)) (carry f (i+7)) (carry f (i+8))
      (backCarry f L (i+7)) (backCarry f L (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints f L (i+7) hf hTRoom
  have hAcT : ScalarColumn (a (i+7)) (carry a (i+7)) (carry a (i+8))
      (backCarry a (L+1) (i+7)) (backCarry a (L+1) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints a (L+1) (i+7) ha hATRoom
  have hEcT : ScalarColumn (e (i+7)) (carry e (i+7)) (carry e (i+8))
      (backCarry e (L+2) (i+7)) (backCarry e (L+2) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints e (L+2) (i+7) he hETRoom
  have hAcJ : ScalarColumn (a (i+6)) (carry a (i+6)) (carry a (i+7))
      (backCarry a (L+1) (i+6)) (backCarry a (L+1) (i+7)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints a (L+1) (i+6) ha hAJRoom
  have hFM : a (i+7)+10*(carry f (i+8)+backCarry f L (i+6))=
      f (i+7)+f (i+6)+carry f (i+7)+backCarry f L (i+7) := by
    have h := growing_balance f L (i+7) hf hTPos hTRoom hFG
    rw [hFA (i+7) hTRoom] at h
    simpa only [hTPred,Nat.add_assoc] using h
  have hAM : e (i+7)+10*(carry a (i+8)+backCarry a (L+1) (i+6))=
      a (i+7)+a (i+6)+carry a (i+7)+backCarry a (L+1) (i+7) := by
    have h := growing_balance a (L+1) (i+7) ha hTPos hATRoom hAG
    rw [hAE (i+7) hATRoom] at h
    simpa only [hTPred,Nat.add_assoc] using h
  have hEM : d (i+7)+10*(carry e (i+8)+backCarry e (L+2) (i+6))=
      e (i+7)+e (i+6)+carry e (i+7)+backCarry e (L+2) (i+7) := by
    have h := growing_balance e (L+2) (i+7) he hTPos hETRoom hEG
    rw [hED (i+7) hETRoom] at h
    simpa only [hTPred,Nat.add_assoc] using h
  have hAJUpper : a (i+6)≤10 := by
    rcases hEAPhase with hSeven | hSixteen
    · rw [hSeven.2.1]
      exact Nat.le_refl 10
    · rw [hSixteen.2.1]
      exact (by decide : (9 : Nat)≤10)
  have hFIncoming :
      (f (i+6)≤5 ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
      (f (i+6)≤14 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1) := by
    rcases hFPhase with hFive | hSeven
    · rcases hFive with ⟨_hAH,_hFK,hFJ⟩
      rcases hFJ with hLow | hHigh
      · exact Or.inl ⟨small_low_predecessor_upper (f (i+6)) (a (i+6))
          hAJUpper (Or.inl hLow.1),hLow.2.1,hLow.2.2⟩
      · exact Or.inr ⟨hFSmall,hHigh.2.1,hHigh.2.2⟩
    · rcases hSeven with ⟨_hAH,_hFK,hFJ⟩
      rcases hFJ with hLow | hHigh
      · exact Or.inl ⟨small_low_predecessor_upper (f (i+6)) (a (i+6))
          hAJUpper (Or.inr hLow.1),hLow.2.1,hLow.2.2⟩
      · exact Or.inr ⟨hFSmall,hHigh.2.1,hHigh.2.2⟩
  have hATUpper : a (i+7)≤15 := by
    rcases hFIncoming with hLow | hHigh
    · have hBound := small_a_next_upper
        (f (i+7)) (a (i+7)) (carry f (i+8))
        (backCarry f L (i+7)) (f (i+6))
        hFcT.2.2.2.1
        (by simpa only [hLow.2.1,Nat.add_zero] using hFcT.2.2.2.2.2.2.1)
        (by simpa only [hLow.2.1,hLow.2.2,Nat.add_zero] using hFM)
      exact small_upper_fifteen (a (i+7)) (f (i+6)) hLow.1 hBound
    · exact small_high_growing_upper
        (f (i+7)) (a (i+7)) (carry f (i+8))
        (backCarry f L (i+7)) (f (i+6))
        hHigh.1 hFcT.2.2.2.1
        (by simpa only [hHigh.2.1] using hFcT.2.2.2.2.2.2.1)
        (by simpa only [hHigh.2.1,hHigh.2.2] using hFM)
  have hRefined :
      (d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) →
      e (i+6)=7 ∧ a (i+6)=10 ∧
      (d (i+7)=14 → e (i+7)=7 ∧ (a (i+7)=6 ∨ a (i+7)=15)) ∧
      ((d (i+7)=16 ∨ d (i+7)=17) → e (i+7)=9 ∧ a (i+7)=8) := by
    intro hHigh
    rcases hEAPhase with hSeven | hSixteen
    · rcases hSeven with ⟨hEJ,hAJ,hLET,hBEJ,hLAT,hBAJ⟩
      have hEColumn : ScalarColumn (e (i+7)) 0 (carry e (i+8))
          (backCarry e (L+2) (i+7)) (backCarry e (L+2) (i+8)) := by
        simpa only [hLET] using hEcT
      have hEMap : d (i+7)+10*carry e (i+8)=
          e (i+7)+7+backCarry e (L+2) (i+7) := by
        simpa only [hEJ,hLET,hBEJ,Nat.add_zero] using hEM
      have hEProfiles := small_e_seven_high
        (e (i+7)) (d (i+7)) (carry e (i+8))
        (backCarry e (L+2) (i+7)) (backCarry e (L+2) (i+8))
        hEColumn hHigh hEMap
      have hEValues : e (i+7)=7 ∨ e (i+7)=9 ∨ e (i+7)=16 ∨ e (i+7)=18 := by
        rcases hEProfiles with hFourteen | hSixteen | hSeventeen
        · rcases hFourteen.2 with h7 | h16
          · exact Or.inl h7
          · exact Or.inr (Or.inr (Or.inl h16))
        · rcases hSixteen.2 with h9 | h18
          · exact Or.inr (Or.inl h9)
          · exact Or.inr (Or.inr (Or.inr h18))
        · exact Or.inr (Or.inl hSeventeen.2)
      have hAColumn : ScalarColumn (a (i+7)) 1 (carry a (i+8))
          (backCarry a (L+1) (i+7)) (backCarry a (L+1) (i+8)) := by
        simpa only [hLAT] using hAcT
      have hAMap : e (i+7)+10*(carry a (i+8)+1)=
          a (i+7)+11+backCarry a (L+1) (i+7) := by
        simpa only [hAJ,hLAT,hBAJ,Nat.add_assoc] using hAM
      have hAProfiles := small_a_ten_high
        (a (i+7)) (e (i+7)) (carry a (i+8))
        (backCarry a (L+1) (i+7)) (backCarry a (L+1) (i+8))
        hAColumn hEValues hATUpper hAMap
      have hPorts := small_high_profile_ports
        (d (i+7)) (e (i+7)) (a (i+7)) hEProfiles hAProfiles
      exact ⟨hEJ,hAJ,hPorts.1,hPorts.2⟩
    · rcases hSixteen with ⟨hEJ,hAJ,hLET,hBEJ,hLAT,hBAJ⟩
      have hBAT : backCarry a (L+1) (i+7)=1 :=
        small_nine_back_next (backCarry a (L+1) (i+7))
          hAcJ.2.2.2.2.1
          (by simpa only [hAJ,hBAJ,Nat.mul_one] using hAcJ.2.2.2.2.2.2.2.1)
      have hEColumn : ScalarColumn (e (i+7)) 1 (carry e (i+8))
          (backCarry e (L+2) (i+7)) (backCarry e (L+2) (i+8)) := by
        simpa only [hLET] using hEcT
      have hEMap : d (i+7)+10*(carry e (i+8)+1)=
          e (i+7)+16+1+backCarry e (L+2) (i+7) := by
        simpa only [hEJ,hLET,hBEJ] using hEM
      have hEValues := small_e_sixteen_high
        (e (i+7)) (d (i+7)) (carry e (i+8))
        (backCarry e (L+2) (i+7)) (backCarry e (L+2) (i+8))
        hEColumn hHigh hEMap
      have hAColumn : ScalarColumn (a (i+7)) 0 (carry a (i+8)) 1
          (backCarry a (L+1) (i+8)) := by
        simpa only [hLAT,hBAT] using hAcT
      have hAMap : e (i+7)+10*(carry a (i+8)+1)=a (i+7)+10 := by
        simpa only [hAJ,hLAT,hBAJ,hBAT,Nat.add_zero,Nat.add_assoc] using hAM
      exact False.elim (small_a_nine_high_false
        (a (i+7)) (e (i+7)) (carry a (i+8))
        (backCarry a (L+1) (i+8)) hAColumn hEValues hATUpper hAMap)
  refine ⟨hRetained, ?_, ?_, ?_⟩
  · intro hHigh
    have h := hRefined hHigh
    exact ⟨h.1,h.2.1⟩
  · intro hFourteen
    exact (hRefined (Or.inl hFourteen)).2.2.1 hFourteen
  · intro hHigh
    exact (hRefined (Or.inr hHigh)).2.2.2 hHigh

#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_zero_next_column_upstream

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumnUpstream
