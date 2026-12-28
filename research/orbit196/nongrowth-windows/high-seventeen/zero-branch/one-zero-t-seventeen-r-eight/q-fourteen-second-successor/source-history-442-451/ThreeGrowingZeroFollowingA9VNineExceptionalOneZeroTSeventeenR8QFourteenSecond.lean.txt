import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenNext
import P196.Direct196Nongrowth.GrowingLeadingColumns

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the entire original63 Q-fourteen successor.
The next guard is a returned implication, not a new caller hypothesis.
At Z=i+10 the branch forces D/U/R/Q/S=9/9/18/16/16, E10, A7/16,
strict Z<L, V=13+backS_next and 2*backS_next+backV_next<=2.
The free future reflected bits remain explicit.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSecond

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

private theorem admissible_last (a : Nat → Nat) (L : Nat)
    (ha : Admissible (L+1) a) : a L=a 0 := by
  have h := ha.2.2.2.1 L (Nat.lt_succ_self L)
  simpa only [Nat.add_sub_cancel,Nat.sub_self] using h

private theorem small_strict_room (x y : Nat) (_h : x≤y) (_hne : x≠y) :
    x<y := by
  omega

private theorem q14_second_indices (L i : Nat) (_h : i+9<L) :
    i+9<L+4 ∧ i+10≤L ∧ 0<i+10 ∧ i+10<L+1 ∧
    i+10<L+2 ∧ i+10<L+3 ∧ i+10<L+4 ∧ i+10-1=i+9 := by
  omega

private theorem q14_second_d_lower (d e c b : Nat)
    (_hLow : 10*c≤e) (_hMap : d+10*c=e+8+b) : 8≤d := by
  omega

private theorem q14_second_u_upper (u b : Nat)
    (_h : u+b≤9) : u≤9 := by
  omega

private theorem q14_second_d_u (d u c b : Nat)
    (h : ScalarColumn d 1 c 0 b) (_hD : 8≤d) (_hU : u≤9)
    (_hMap : u+10*c=2*d+1+b) :
    d=9 ∧ u=9 ∧ c=1 ∧ b=0 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_e_cases (e c b n : Nat)
    (h : ScalarColumn e 0 c b n) (_hMap : 9+10*c=e+8+b) :
    (e=1 ∧ c=0 ∧ b=0) ∨ (e=10 ∧ c=1 ∧ b=1) := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_a_cancel (e a c b : Nat)
    (_h : e+10*(c+1)=a+13+b) : e+10*c=a+3+b := by
  omega

private theorem q14_second_e_lower (e a l c b : Nat)
    (_hl : l≤1) (_hLow : 10*c≤a+l)
    (_hMap : e+10*c=a+3+b) : 2≤e := by
  omega

private theorem q14_second_e_ten (e c b : Nat)
    (_hCases : (e=1 ∧ c=0 ∧ b=0) ∨ (e=10 ∧ c=1 ∧ b=1))
    (_hE : 2≤e) : e=10 ∧ c=1 ∧ b=1 := by
  omega

private theorem q14_second_a_rows (a l c b n : Nat)
    (h : ScalarColumn a l c b n) (_hMap : 10+10*c=a+3+b) :
    (a=7 ∧ c=0 ∧ b=0) ∨ (a=16 ∧ c=1 ∧ b=1) := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_a_not_nine (a : Nat)
    (_h : a=7 ∨ a=16) : a≠9 := by
  omega

private theorem q14_second_u_r (r c b : Nat)
    (h : ScalarColumn 9 0 c 0 b) (_hMap : r+10*c=18+b) :
    r=18 ∧ c=0 ∧ b=0 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_r_q (q c b : Nat)
    (h : ScalarColumn 18 0 c 1 b) (_hMap : q+10*(c+1)=36+b) :
    q=16+b ∧ c=1 ∧ (q=16 ∨ q=17) := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_q_s (q s c b n : Nat)
    (h : ScalarColumn q 1 c b n) (_hQ : q=16 ∨ q=17)
    (_hMap : s+10*(c+1)=q+19+b) :
    s=q ∧ c=1 ∧ b=1 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_s_sixteen (s b t : Nat)
    (_hS : s=16 ∨ s=17)
    (_hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) t) :
    s=16 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at _hGuard
  omega

private theorem q14_second_r_next_back (b : Nat)
    (_h : 16=16+b) : b=0 := by
  omega

private theorem q14_second_s_v (v c b n : Nat)
    (h : ScalarColumn 16 1 c b n)
    (_hMap : v+10*(c+b)=33+n) :
    c=1 ∧ b=1 ∧ v=13+n := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_v_low (c n : Nat)
    (h : ScalarColumn 10 0 c 1 n) : c=1 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_v_ports (b c r n : Nat)
    (_hb : b≤1) (h : ScalarColumn (13+b) 1 c r n) :
    c=1 ∧ r=1 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

private theorem q14_second_guard_bound (b n : Nat)
    (_h : _root_.Direct196Nongrowth.DoubleLowGuard 16 (1+b) (1+n)) :
    2*b+n≤2 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at _h
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_second (f a e d : Nat → Nat) (L i : Nat)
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
    ((((((((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
    ((d (i+7)=16 ∨ d (i+7)=17) → e (i+7)=9 ∧ a (i+7)=8)) ∧
    (d (i+7)=17 → i+8<L ∧ e (i+7)=9 ∧ a (i+7)=8 ∧
    (carry e (i+7)=0 ∧ carry e (i+8)=0 ∧
      backCarry e (L+2) (i+7)=1 ∧ backCarry e (L+2) (i+8)=1) ∧
    (carry a (i+7)=1 ∧ carry a (i+8)=0 ∧ backCarry a (L+1) (i+7)=0) ∧
    ((a (i+4)=5 ∧
      ((f (i+7)=3 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=12 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+7)=5 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=14 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1)))) ∧
    (r (i+7)=9 → i+9<L ∧
    ((d (i+8)=5 ∧ e (i+8)=15 ∧ a (i+8)=7) ∨
     (d (i+8)=6 ∧ e (i+8)=16 ∧ a (i+8)=8)) ∧
    (carry e (i+9)=1 ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∧
    (carry d (i+9)=0 ∧ carry u (i+9)=1 ∧ carry q (i+9)=1) ∧
    (11≤u (i+8) ∧ u (i+8)≤14 ∧ 4≤r (i+8) ∧ r (i+8)≤9 ∧
      9≤q (i+8) ∧ q (i+8)≤18 ∧ s (i+8)≤9) ∧
    (backCarry d (L+3) (i+8)=0 ∧ backCarry u (L+3) (i+8)=1 ∧
      backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∧
    (carry s (i+8)=0 ∧ carry v (i+8)=0 ∧
      backCarry s (L+4) (i+7)=0 ∧ backCarry v (L+4) (i+7)=0 ∧
      v (i+7)=backCarry s (L+4) (i+8) ∧ carry s (i+9)=0) ∧
    (u (i+8)=2*d (i+8)+1+backCarry d (L+3) (i+9) ∧
      r (i+8)+20=2*u (i+8)+1+backCarry u (L+3) (i+9) ∧
      q (i+8)+10*carry r (i+9)=2*r (i+8)+1+backCarry r (L+3) (i+9) ∧
      s (i+8)+9=q (i+8) ∧
      v (i+8)+10*backCarry s (L+4) (i+8)=
        2*s (i+8)+backCarry s (L+4) (i+9)) ∧
    ((a (i+4)=5 ∧
      ((f (i+8)+3=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+6 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+8)+5=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+4 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1)))) ∧ f (i+8)≤14))) ∧
    (d (i+7)=17 → i+8<L ∧
    (r (i+7)=8 → (s (i+7)=8 ∨ s (i+7)=9) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) → i+8<L ∧ q (i+7)=18 ∧ s (i+7)=9 ∧ v (i+7)=9 ∧
    (carry s (i+8)=0 ∧ carry v (i+8)=0 ∧
      backCarry s (L+4) (i+7)=1 ∧ backCarry v (L+4) (i+7)=1 ∧
      backCarry s (L+4) (i+8)=1 ∧ backCarry v (L+4) (i+8)=1) ∧
    (carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ carry r (i+8)=0 ∧ carry q (i+8)=1 ∧
      backCarry d (L+3) (i+8)=0 ∧ backCarry u (L+3) (i+8)=0 ∧
      backCarry r (L+3) (i+8)=1) ∧
    (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4 ∨ d (i+8)=9) ∧
    ((d (i+8)=1 ∧ u (i+8)=4 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=1 ∧ u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9) ∨
      (d (i+8)=2 ∧ u (i+8)=5 ∧ r (i+8)=12 ∧ q (i+8)=5 ∧ s (i+8)=14) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=13 ∧ q (i+8)=6 ∧ s (i+8)=15) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=13 ∧ q (i+8)=7 ∧ s (i+8)=16) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=14 ∧ q (i+8)=8 ∧ s (i+8)=17) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=14 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=17 ∧ q (i+8)=14 ∧ s (i+8)=14) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=17 ∧ q (i+8)=15 ∧ s (i+8)=15) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=18 ∧ q (i+8)=16 ∧ s (i+8)=16) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=18 ∧ q (i+8)=17 ∧ s (i+8)=17) ∨
      (d (i+8)=4 ∧ u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=9 ∧ u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9)) ∧
    ((d (i+8)=9 ∧ e (i+8)=9 ∧ a (i+8)=10 ∧ carry e (i+9)=0 ∧
        carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1) ∨
      ((d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4) ∧
        e (i+8)=d (i+8)+10 ∧ carry e (i+9)=1 ∧
        ((a (i+8)+8=e (i+8) ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∨
         (a (i+8)=e (i+8)+1 ∧ carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1)))) ∧
    ((a (i+4)=5 ∧ a (i+8)+10*carry f (i+9)=
          f (i+8)+3+backCarry f L (i+8)) ∨
      (a (i+4)=14 ∧ a (i+8)+10*carry f (i+9)=
          f (i+8)+5+backCarry f L (i+8))) ∧
    ((s (i+8)=9 ∧ v (i+8)=9 ∧ backCarry s (L+4) (i+9)=1 ∧
       backCarry v (L+4) (i+9)=1 ∧ carry s (i+9)=0 ∧ carry v (i+9)=0) ∨
      (s (i+8)=14 ∧ v (i+8)=9 ∧ backCarry s (L+4) (i+9)=1 ∧
       backCarry v (L+4) (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=0) ∨
      (s (i+8)=15 ∧ v (i+8)=10+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1) ∨
      (s (i+8)=16 ∧ v (i+8)=12+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1) ∨
      (s (i+8)=17 ∧ v (i+8)=14+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1)) ∧
    (u (i+8)+10*carry d (i+9)=2*d (i+8)+1+backCarry d (L+3) (i+9) ∧
      r (i+8)+10*carry u (i+9)=2*u (i+8)+1+backCarry u (L+3) (i+9) ∧
      q (i+8)+10*(carry r (i+9)+1)=2*r (i+8)+backCarry r (L+3) (i+9) ∧
      s (i+8)+10*(carry q (i+9)+1)=q (i+8)+18+1+backCarry q (L+3) (i+8) ∧
      v (i+8)+10*(carry s (i+9)+1)=2*s (i+8)+backCarry s (L+4) (i+9)) ∧
    q (i+8)≤17 ∧
    (d (i+8)=9 → u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9 ∧ v (i+8)=9 ∧
      carry r (i+9)=0 ∧ backCarry r (L+3) (i+9)=1 ∧ carry q (i+9)=1 ∧
      backCarry q (L+3) (i+8)=1 ∧ backCarry s (L+4) (i+9)=1))))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      d (i+8)≠9 ∧
      (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      r (i+8)≠9 ∧ (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3) ∧
      (d (i+8)=1 → u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      q (i+8)=17 → d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=9 ∧ q (i+9)=0 ∧ s (i+9)=8 ∧
      ¬ _root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
        (carry s (i+9)+backCarry s (L+4) (i+10))
        (carry v (i+9)+backCarry v (L+4) (i+10)))) ∧
    (d (i+7)=17 → r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 →
    i+9<L ∧
      d (i+9)=12 ∧ u (i+9)=4 ∧ r (i+9)=8 ∧ q (i+9)=18 ∧ s (i+9)=14 ∧
      v (i+9)=9+backCarry s (L+4) (i+10) ∧ e (i+9)=8 ∧
      ((a (i+9)=3 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨
       (a (i+9)=12 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1)) ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
        (carry s (i+9)+backCarry s (L+4) (i+10))
        (carry v (i+9)+backCarry v (L+4) (i+10))) ∧
      (carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧
        carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=0) ∧
      (backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=0 ∧
        backCarry r (L+3) (i+9)=0 ∧ backCarry q (L+3) (i+9)=1 ∧
        backCarry s (L+4) (i+9)=1 ∧ backCarry v (L+4) (i+9)=1) ∧
      (carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=0 ∧
        carry u (i+10)=0 ∧ backCarry u (L+3) (i+10)=0 ∧
        carry r (i+10)=0 ∧ backCarry r (L+3) (i+10)=1 ∧
        carry q (i+10)=1 ∧ carry s (i+10)=1 ∧
        carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0))) ∧
    (d (i+7)=17 → r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    i+10<L ∧
      d (i+10)=9 ∧ u (i+10)=9 ∧ r (i+10)=18 ∧ q (i+10)=16 ∧ s (i+10)=16 ∧
      e (i+10)=10 ∧
      ((a (i+10)=7 ∧ carry a (i+11)=0 ∧ backCarry a (L+1) (i+10)=0) ∨
       (a (i+10)=16 ∧ carry a (i+11)=1 ∧ backCarry a (L+1) (i+10)=1)) ∧
      v (i+10)=13+backCarry s (L+4) (i+11) ∧
      2*backCarry s (L+4) (i+11)+backCarry v (L+4) (i+11)≤2 ∧
      v (i+9)=10 ∧ carry v (i+10)=1 ∧
      (backCarry q (L+3) (i+10)=1 ∧ backCarry s (L+4) (i+10)=1 ∧
        backCarry v (L+4) (i+10)=1 ∧ backCarry e (L+2) (i+10)=1) ∧
      (carry d (i+11)=1 ∧ backCarry d (L+3) (i+11)=0 ∧
        carry u (i+11)=0 ∧ backCarry u (L+3) (i+11)=0 ∧
        carry r (i+11)=1 ∧ backCarry r (L+3) (i+11)=0 ∧
        carry q (i+11)=1 ∧ carry s (i+11)=1 ∧ carry v (i+11)=1 ∧
        carry e (i+11)=1)) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenNext.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard hSHOne hSKZero
  refine ⟨hWhole, ?_⟩
  intro hDT hRT hGuardT hQX hGuardZ
  have hProfile := hWhole.2 hDT hRT hGuardT hQX
  rcases hProfile with
    ⟨hYRoom,_hDY,_hUY,_hRY,hQY,_hSY,hVY,hEY,hAY,_hGuardY,hLowY,hBackY,hZPorts⟩
  rcases hZPorts with ⟨hLDZ,hBDZ,hLUZ,hBUZ,hLRZ,hBRZ,hLQZ,hLSZ,hLEZ,hBEY⟩
  rcases hBackY with ⟨_hBDY,_hBUY,_hBRY,hBQY,_hBSY,hBVY⟩
  rcases q14_second_indices L i hYRoom with
    ⟨hY4,hZLe,hZPos,hZ1,hZ2,hZ3,hZ4,hZPred⟩
  have hAc := column_constraints a (L+1) (i+10) ha hZ1
  have hEc := column_constraints e (L+2) (i+10) he hZ2
  have hDc := column_constraints d (L+3) (i+10) hd hZ3
  have hUc := column_constraints u (L+3) (i+10) hu hZ3
  have hRc := column_constraints r (L+3) (i+10) hr hZ3
  have hQc := column_constraints q (L+3) (i+10) hq hZ3
  have hSc := column_constraints s (L+4) (i+10) hs hZ4
  have hVc := column_constraints v (L+4) (i+10) hv hZ4
  have hEMap : d (i+10)+10*carry e (i+11)=
      e (i+10)+8+backCarry e (L+2) (i+10) := by
    have h := growing_balance e (L+2) (i+10) he hZPos hZ2 hEG
    rw [hED (i+10) hZ2] at h
    simpa only [hZPred,hEY,hLEZ,hBEY,Nat.add_zero,Nat.add_assoc] using h
  have hDLower : 8≤d (i+10) :=
    q14_second_d_lower (d (i+10)) (e (i+10)) (carry e (i+11))
      (backCarry e (L+2) (i+10))
      (by simpa only [hLEZ,Nat.add_zero,Nat.add_assoc] using hEc.2.2.2.2.2.1)
      hEMap
  have hUUpper : u (i+10)≤9 :=
    q14_second_u_upper (u (i+10)) (backCarry u (L+3) (i+11))
      (by simpa only [hBUZ,Nat.mul_zero,Nat.zero_add,Nat.add_assoc] using
        hUc.2.2.2.2.2.2.2.2)
  have hDMap : u (i+10)+10*carry d (i+11)=
      2*d (i+10)+1+backCarry d (L+3) (i+11) := by
    have h := nongrowing_balance d (L+3) (i+10) hd hZ3 hDNG
    rw [hDU (i+10) hZ3] at h
    simpa only [hLDZ,hBDZ,Nat.add_zero,Nat.add_assoc] using h
  have hDUZ := q14_second_d_u (d (i+10)) (u (i+10))
    (carry d (i+11)) (backCarry d (L+3) (i+11))
    (by simpa only [ScalarColumn,hLDZ,hBDZ,Nat.add_assoc] using hDc)
    hDLower hUUpper hDMap
  have hECases := q14_second_e_cases (e (i+10)) (carry e (i+11))
    (backCarry e (L+2) (i+10)) (backCarry e (L+2) (i+11))
    (by simpa only [ScalarColumn,hLEZ,Nat.add_assoc] using hEc)
    (by simpa only [hDUZ.1] using hEMap)
  have hAMap : e (i+10)+10*carry a (i+11)=
      a (i+10)+3+backCarry a (L+1) (i+10) := by
    rcases hAY with hLow | hHigh
    · have h := growing_balance a (L+1) (i+10) ha hZPos hZ1 hAG
      rw [hAE (i+10) hZ1] at h
      simpa only [hZPred,hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero,Nat.add_assoc] using h
    · apply q14_second_a_cancel (e (i+10)) (a (i+10))
        (carry a (i+11)) (backCarry a (L+1) (i+10))
      have h := growing_balance a (L+1) (i+10) ha hZPos hZ1 hAG
      rw [hAE (i+10) hZ1] at h
      simpa only [hZPred,hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc] using h
  have hELower : 2≤e (i+10) :=
    q14_second_e_lower (e (i+10)) (a (i+10)) (carry a (i+10))
      (carry a (i+11)) (backCarry a (L+1) (i+10))
      hAc.2.1
      (by simpa only [Nat.add_assoc] using hAc.2.2.2.2.2.1) hAMap
  have hEZ := q14_second_e_ten (e (i+10)) (carry e (i+11))
    (backCarry e (L+2) (i+10)) hECases hELower
  have hAZ := q14_second_a_rows (a (i+10)) (carry a (i+10))
    (carry a (i+11)) (backCarry a (L+1) (i+10)) (backCarry a (L+1) (i+11))
    (by simpa only [ScalarColumn,Nat.add_assoc] using hAc)
    (by simpa only [hEZ.1] using hAMap)
  have hUMap : r (i+10)+10*carry u (i+11)=
      2*u (i+10)+backCarry u (L+3) (i+11) := by
    have h := nongrowing_balance u (L+3) (i+10) hu hZ3 hUNG
    rw [hUR (i+10) hZ3] at h
    simpa only [hLUZ,hBUZ,Nat.add_zero,Nat.add_assoc] using h
  have hURZ := q14_second_u_r (r (i+10)) (carry u (i+11))
    (backCarry u (L+3) (i+11))
    (by simpa only [ScalarColumn,hDUZ.2.1,hLUZ,hBUZ,Nat.add_assoc] using hUc)
    (by simpa only [hDUZ.2.1] using hUMap)
  have hRMap : q (i+10)+10*(carry r (i+11)+1)=
      2*r (i+10)+backCarry r (L+3) (i+11) := by
    have h := nongrowing_balance r (L+3) (i+10) hr hZ3 hRNG
    rw [hRQ (i+10) hZ3] at h
    simpa only [hLRZ,hBRZ,Nat.add_zero,Nat.add_assoc] using h
  have hRQZ := q14_second_r_q (q (i+10)) (carry r (i+11))
    (backCarry r (L+3) (i+11))
    (by simpa only [ScalarColumn,hURZ.1,hLRZ,hBRZ,Nat.add_assoc] using hRc)
    (by simpa only [hURZ.1] using hRMap)
  have hQMap : s (i+10)+10*(carry q (i+11)+1)=
      q (i+10)+19+backCarry q (L+3) (i+10) := by
    have h := growing_balance q (L+3) (i+10) hq hZPos hZ3 hQG
    rw [hQS (i+10) hZ3] at h
    simpa only [hZPred,hQY,hLQZ,hBQY,Nat.add_assoc] using h
  have hQSZ := q14_second_q_s (q (i+10)) (s (i+10)) (carry q (i+11))
    (backCarry q (L+3) (i+10)) (backCarry q (L+3) (i+11))
    (by simpa only [ScalarColumn,hLQZ,Nat.add_assoc] using hQc) hRQZ.2.2 hQMap
  have hSAlternatives : s (i+10)=16 ∨ s (i+10)=17 := by
    simpa only [hQSZ.1] using hRQZ.2.2
  have hS16 : s (i+10)=16 :=
    q14_second_s_sixteen (s (i+10)) (backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11)) hSAlternatives
      (by simpa only [hLSZ] using hGuardZ)
  have hQ16 : q (i+10)=16 := hQSZ.1.symm.trans hS16
  have hRNext : backCarry r (L+3) (i+11)=0 :=
    q14_second_r_next_back (backCarry r (L+3) (i+11))
      (by simpa only [hQ16] using hRQZ.1)
  have hSMap : v (i+10)+10*(carry s (i+11)+backCarry s (L+4) (i+10))=
      2*s (i+10)+1+backCarry s (L+4) (i+11) := by
    have h := nongrowing_balance s (L+4) (i+10) hs hZ4 hSNG
    rw [hSV (i+10) hZ4] at h
    simpa only [hLSZ,Nat.add_assoc] using h
  have hSVZ := q14_second_s_v (v (i+10)) (carry s (i+11))
    (backCarry s (L+4) (i+10)) (backCarry s (L+4) (i+11))
    (by simpa only [ScalarColumn,hS16,hLSZ,Nat.add_assoc] using hSc)
    (by simpa only [hS16] using hSMap)
  have hVY10 : v (i+9)=10 := by
    simpa only [hSVZ.2.1] using hVY
  have hLVZ : carry v (i+10)=1 :=
    q14_second_v_low (carry v (i+10)) (backCarry v (L+4) (i+10))
      (by simpa only [ScalarColumn,hVY10,hLowY.2.2.2.2.2,hBVY,Nat.add_assoc] using
        column_constraints v (L+4) (i+9) hv hY4)
  have hVZPorts := q14_second_v_ports (backCarry s (L+4) (i+11))
    (carry v (i+11)) (backCarry v (L+4) (i+10)) (backCarry v (L+4) (i+11))
    (by simpa only [Nat.add_assoc] using hSc.2.2.2.2.1)
    (by simpa only [ScalarColumn,hSVZ.2.2,hLVZ,Nat.add_assoc] using hVc)
  have hGuardBound : 2*backCarry s (L+4) (i+11)+backCarry v (L+4) (i+11)≤2 :=
    q14_second_guard_bound (backCarry s (L+4) (i+11)) (backCarry v (L+4) (i+11))
      (by simpa only [hS16,hLSZ,hLVZ] using hGuardZ)
  have hAValues : a (i+10)=7 ∨ a (i+10)=16 := by
    rcases hAZ with hLow | hHigh
    · exact Or.inl hLow.1
    · exact Or.inr hHigh.1
  have hLeading :=
    P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns
      f a e L hf ha he hFG hAG hEG hFA hAE
  have hZNe : i+10≠L := by
    intro hLast
    have hAZ9 : a (i+10)=9 :=
      (congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1)
    exact q14_second_a_not_nine (a (i+10)) hAValues hAZ9
  have hZStrict : i+10<L := small_strict_room (i+10) L hZLe hZNe
  exact ⟨hZStrict,hDUZ.1,hDUZ.2.1,hURZ.1,hQ16,hS16,hEZ.1,hAZ,hSVZ.2.2,
    hGuardBound,hVY10,hLVZ,
    ⟨hQSZ.2.2,hSVZ.2.1,hVZPorts.2,hEZ.2.2⟩,
    ⟨hDUZ.2.2.1,hDUZ.2.2.2,hURZ.2.1,hURZ.2.2,hRQZ.2.1,hRNext,
      hQSZ.2.1,hSVZ.1,hVZPorts.1,hEZ.2.1⟩⟩

#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_second

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSecond
