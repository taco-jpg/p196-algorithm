import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated
import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse

/-!
SOURCE_ONLY_UNCOMPILED.
The literal V9 full58 frame plus an explicit DoubleLowGuard at H=i+4.
The SAME E growing history supplies D_H<=13, removing the relaxed D_H=14
continuation of the nongrowing D/U/R/Q chain. The two preceding T rows give
eight and ten necessary correlated H rows. A retained local row has S_H=4
and F_H=1, so no immediate S_H=9 ray or F9 contradiction is claimed.
No guard at H+1, extra F18 room, actual occurrence, or global claim is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineSuccessor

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

private theorem scalar_h_indices (L i : Nat) (_h : i+1<L) :
    i+3<L+2 ∧ i+4≤L+2 ∧ i+4<L+3 ∧ i+4<L+4 ∧
    0<i+4 ∧ (i+4)-1=i+3 := by
  omega

private theorem small_zero_one_false (x : Nat) (_hZero : x=0) (_hOne : x=1) :
    False := by
  omega

private theorem small_nine_twelve_thirteen_false (x : Nat)
    (_hNine : x=9) (_hCases : x=12 ∨ x=13) : False := by
  omega

private theorem small_e_predecessor (x y : Nat)
    (_hCases : x=12 ∨ x=13) (_hMap : x=y+10) : y≤3 := by
  omega

private theorem small_strict_room (h n : Nat)
    (_hLe : h≤n) (_hNe : h≠n) : h<n := by
  omega

private theorem small_e_back_zero (x b n : Nat)
    (_hX : x≤3) (_hN : n≤1) (_hLow : 10*b≤x+n) : b=0 := by
  omega

private theorem small_e_d_upper (x y z c b : Nat)
    (_hY : y≤3) (_hB : b≤1)
    (_hLow : x≤10*c+9) (_hMap : z+10*c=x+y+b) : z≤13 := by
  omega

private theorem small_reflected_one_low_next (x c b : Nat)
    (_hB : b≤1) (_hC : c≤1)
    (_hBack : 10*1≤x+b) (_hUpper : x+1≤10*c+9) :
    9≤x ∧ c=1 := by
  constructor <;> omega

private theorem small_reflected_zero_bound (x b : Nat)
    (_hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_low_zero (x c : Nat)
    (_hX : x≤9) (_hLow : 10*c≤x+0) : c=0 := by
  omega

private theorem small_guarded_s (s b n : Nat) (_hS : s≤9)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) (1+n)) :
    s=0 ∨ s=1 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=9 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

private theorem small_d_window (x y b : Nat)
    (_hB : b≤1) (_hMap : y+20=2*x+1+b) :
    2*x+1≤y+20 ∧ y+20≤2*x+2 := by
  constructor <;> omega

private theorem small_u_window (y z b : Nat)
    (_hB : b≤1) (_hMap : z=2*y+b) :
    2*y≤z ∧ z≤2*y+1 := by
  constructor <;> omega

private theorem small_r_nine (w c b : Nat)
    (_hC : c≤1) (_hLow : 9+1≤10*c+9)
    (_hBack : 9+b≤10*0+9) (_hMap : w+10*c=2*9+1+b) :
    w=9 := by
  omega

private theorem small_q_nine_false (s c b : Nat)
    (_hS : s≤9) (_hLow : 10*c≤9+0)
    (_hMap : s+10*c=9+1+b) : False := by
  omega

private theorem small_not_nine (x : Nat)
    (_hBound : x≤9) (_hNe : x≠9) : x≤8 := by
  omega

private theorem small_low_one_zero (x c : Nat)
    (_hX : x≤8) (_hLow : 10*c≤x+1) : c=0 := by
  omega

private theorem small_r_a_window (z w b : Nat)
    (_hB : b≤1) (_hMap : w=2*z+1+b) :
    1≤w ∧ (2*z+1≤w ∧ w≤2*z+2) := by
  constructor
  · omega
  · constructor <;> omega

private theorem small_u_eight (x y : Nat)
    (_hX : x≤13) (_hWindow : 2*x+1≤y+20 ∧ y+20≤2*x+2) :
    y≤8 := by
  omega

private theorem small_r_seventeen (y z : Nat)
    (_hY : y≤8) (_hWindow : 2*y≤z ∧ z≤2*y+1) : z≤17 := by
  omega

private theorem small_r_b_window (z w b : Nat)
    (_hB : b≤1) (_hMap : w+20=2*z+1+b) :
    2*z+1≤w+20 ∧ w+20≤2*z+2 := by
  constructor <;> omega

private theorem small_q_sixteen (z w : Nat)
    (_hZ : z≤17) (_hWindow : 2*z+1≤w+20 ∧ w+20≤2*z+2) : w≤16 := by
  omega

private theorem small_q_a_pairs (w s c b n : Nat)
    (_hPos : 1≤w) (_hS : s≤9)
    (_hC : c≤1) (_hB : b≤1) (_hN : n≤1)
    (_hLow : 10*c≤w+0) (_hUpper : w+0≤10*c+9)
    (_hBack : 10*b≤w+n) (_hBackUpper : w+n≤10*b+9)
    (_hMap : s+10*c=w+1+b)
    (hAllowed : s=0 ∨ s=1 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=9) :
    (w=3 ∧ s=4) ∨ (w=4 ∧ s=5) ∨ (w=5 ∧ s=6) ∨
    (w=8 ∧ s=9) ∨ (w=12 ∧ s=4) ∨ (w=13 ∧ s=5) ∨
    (w=14 ∧ s=6) ∨ (w=17 ∧ s=9) := by
  rcases hAllowed with hZero | hOne | hFour | hFive | hSix | hNine <;> omega

private theorem small_q_b_reduce (w s c b : Nat)
    (_hMap : s+10*(c+1)=w+10+1+b) : s+10*c=w+1+b := by
  omega

private theorem small_q_b_pairs (w s c b n : Nat)
    (_hW : w≤16) (_hS : s≤9)
    (_hC : c≤1) (_hB : b≤1) (_hN : n≤1)
    (_hLow : 10*c≤w+1) (_hUpper : w+1≤10*c+9)
    (_hBack : 10*b≤w+n) (_hBackUpper : w+n≤10*b+9)
    (_hMap : s+10*c=w+1+b)
    (hAllowed : s=0 ∨ s=1 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=9) :
    (w=0 ∧ s=1) ∨ (w=3 ∧ s=4) ∨ (w=4 ∧ s=5) ∨
    (w=5 ∧ s=6) ∨ (w=8 ∧ s=9) ∨ (w=9 ∧ s=0) ∨
    (w=9 ∧ s=1) ∨ (w=12 ∧ s=4) ∨ (w=13 ∧ s=5) ∨
    (w=14 ∧ s=6) := by
  rcases hAllowed with hZero | hOne | hFour | hFive | hSix | hNine <;> omega

private theorem small_chain_a (x y z w s : Nat)
    (_hD : 2*x+1≤y+20 ∧ y+20≤2*x+2)
    (_hU : 2*y≤z ∧ z≤2*y+1)
    (_hR : 2*z+1≤w ∧ w≤2*z+2)
    (hQ : (w=3 ∧ s=4) ∨ (w=4 ∧ s=5) ∨ (w=5 ∧ s=6) ∨
      (w=8 ∧ s=9) ∨ (w=12 ∧ s=4) ∨ (w=13 ∧ s=5) ∨
      (w=14 ∧ s=6) ∨ (w=17 ∧ s=9)) :
    (x=9 ∧ y=0 ∧ z=1 ∧ w=3 ∧ s=4) ∨
    (x=9 ∧ y=0 ∧ z=1 ∧ w=4 ∧ s=5) ∨
    (x=10 ∧ y=1 ∧ z=2 ∧ w=5 ∧ s=6) ∨
    (x=10 ∧ y=1 ∧ z=3 ∧ w=8 ∧ s=9) ∨
    (x=10 ∧ y=2 ∧ z=5 ∧ w=12 ∧ s=4) ∨
    (x=11 ∧ y=3 ∧ z=6 ∧ w=13 ∧ s=5) ∨
    (x=11 ∧ y=3 ∧ z=6 ∧ w=14 ∧ s=6) ∨
    (x=11 ∧ y=4 ∧ z=8 ∧ w=17 ∧ s=9) := by
  rcases hQ with h3 | h4 | h5 | h8 | h12 | h13 | h14 | h17 <;> omega

private theorem small_chain_b (x y z w s : Nat)
    (_hD : 2*x+1≤y+20 ∧ y+20≤2*x+2)
    (_hU : 2*y≤z ∧ z≤2*y+1)
    (_hR : 2*z+1≤w+20 ∧ w+20≤2*z+2)
    (hQ : (w=0 ∧ s=1) ∨ (w=3 ∧ s=4) ∨ (w=4 ∧ s=5) ∨
      (w=5 ∧ s=6) ∨ (w=8 ∧ s=9) ∨ (w=9 ∧ s=0) ∨
      (w=9 ∧ s=1) ∨ (w=12 ∧ s=4) ∨ (w=13 ∧ s=5) ∨
      (w=14 ∧ s=6)) :
    (x=11 ∧ y=4 ∧ z=9 ∧ w=0 ∧ s=1) ∨
    (x=12 ∧ y=5 ∧ z=11 ∧ w=3 ∧ s=4) ∨
    (x=12 ∧ y=5 ∧ z=11 ∧ w=4 ∧ s=5) ∨
    (x=12 ∧ y=6 ∧ z=12 ∧ w=5 ∧ s=6) ∨
    (x=12 ∧ y=6 ∧ z=13 ∧ w=8 ∧ s=9) ∨
    (x=13 ∧ y=7 ∧ z=14 ∧ w=9 ∧ s=0) ∨
    (x=13 ∧ y=7 ∧ z=14 ∧ w=9 ∧ s=1) ∨
    (x=13 ∧ y=7 ∧ z=15 ∧ w=12 ∧ s=4) ∨
    (x=13 ∧ y=8 ∧ z=16 ∧ w=13 ∧ s=5) ∨
    (x=13 ∧ y=8 ∧ z=16 ∧ w=14 ∧ s=6) := by
  rcases hQ with h0 | h3 | h4 | h5 | h8 | h90 | h91 | h12 | h13 | h14 <;> omega

theorem three_growing_zero_following_a9_v_nine_successor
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
      (carry v (i+4)+backCarry v (L+4) (i+5))) :
    i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=14 ∧ s (i+4)=6)))) := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated.three_growing_zero_following_a9_v_nine_correlated
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard
  have hDTCases : d (i+3)=12 ∨ d (i+3)=13 := hParent.1.1
  rcases hParent.2 with
    ⟨_hSTNine,_hVTNine,hSLowH,hVLowH,hSBackH,_hVBack,
      hDLowH,hDBackH,hULowH,hUBackH,hRLowH,hTCases⟩
  have hInverse :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue
  have hEPorts : e (i+3)≤3 ∧ carry e (i+4)=0 := by
    rcases hInverse.2.2 with
      ⟨_hANine,_hENine,hDNine,_hALow,_hELow⟩ |
      ⟨_hALower,_hAUpper,_hEA,hDE,_hALow,hELow⟩
    · exact False.elim
        (small_nine_twelve_thirteen_false (d (i+3)) hDNine hDTCases)
    · exact ⟨small_e_predecessor (d (i+3)) (e (i+3)) hDTCases hDE,hELow⟩
  rcases scalar_h_indices L i hRoom with
    ⟨hETRoom,hELe,hNH,hMH,hHPositive,hHPred⟩
  have hENe : i+4≠L+2 := by
    intro hEqual
    have hZeroAtEnd : carry e (L+2)=0 := by
      simpa only [hEqual] using hEPorts.2
    exact small_zero_one_false (carry e (L+2)) hZeroAtEnd hEG
  have hEHRoom : i+4<L+2 :=
    small_strict_room (i+4) (L+2) hELe hENe
  have hET := column_constraints e (L+2) (i+3) he hETRoom
  have hEH := column_constraints e (L+2) (i+4) he hEHRoom
  have hEBackT : backCarry e (L+2) (i+3)=0 :=
    small_e_back_zero (e (i+3)) (backCarry e (L+2) (i+3))
      (backCarry e (L+2) (i+4)) hEPorts.1 hET.2.2.2.2.1
      hET.2.2.2.2.2.2.2.1
  have hEMap := growing_balance e (L+2) (i+4) he hHPositive hEHRoom hEG
  rw [hED (i+4) hEHRoom] at hEMap
  have hDUpper : d (i+4)≤13 :=
    small_e_d_upper (e (i+4)) (e (i+3)) (d (i+4))
      (carry e (i+5)) (backCarry e (L+2) (i+4))
      hEPorts.1 hEH.2.2.2.1
      (by simpa only [hEPorts.2,Nat.add_zero] using hEH.2.2.2.2.2.2.1)
      (by simpa only [hHPred,hEPorts.2,hEBackT,Nat.add_zero] using hEMap)
  have hDH := column_constraints d (L+3) (i+4) hd hNH
  have hUH := column_constraints u (L+3) (i+4) hu hNH
  have hRH := column_constraints r (L+3) (i+4) hr hNH
  have hQH := column_constraints q (L+3) (i+4) hq hNH
  have hSH := column_constraints s (L+4) (i+4) hs hMH
  have hDNext := small_reflected_one_low_next
    (d (i+4)) (carry d (i+5)) (backCarry d (L+3) (i+5))
    hDH.2.2.2.2.1 hDH.2.2.1
    (by simpa only [hDBackH] using hDH.2.2.2.2.2.2.2.1)
    (by simpa only [hDLowH] using hDH.2.2.2.2.2.2.1)
  have hUSmall : u (i+4)≤9 :=
    small_reflected_zero_bound (u (i+4)) (backCarry u (L+3) (i+5))
      (by simpa only [hUBackH] using hUH.2.2.2.2.2.2.2.2)
  have hUNext : carry u (i+5)=0 :=
    small_low_zero (u (i+4)) (carry u (i+5)) hUSmall
      (by simpa only [hULowH] using hUH.2.2.2.2.2.1)
  have hSSmall : s (i+4)≤9 :=
    small_reflected_zero_bound (s (i+4)) (backCarry s (L+4) (i+5))
      (by simpa only [hSBackH] using hSH.2.2.2.2.2.2.2.2)
  have hSAllowed := small_guarded_s (s (i+4))
    (backCarry s (L+4) (i+5)) (backCarry v (L+4) (i+5)) hSSmall
    (by simpa only [hSLowH,hVLowH] using hSuccessorGuard)
  have hDMap := nongrowing_balance d (L+3) (i+4) hd hNH hDNG
  rw [hDU (i+4) hNH] at hDMap
  have hUMap := nongrowing_balance u (L+3) (i+4) hu hNH hUNG
  rw [hUR (i+4) hNH] at hUMap
  have hRMap := nongrowing_balance r (L+3) (i+4) hr hNH hRNG
  rw [hRQ (i+4) hNH] at hRMap
  have hQMap := growing_balance q (L+3) (i+4) hq hHPositive hNH hQG
  rw [hQS (i+4) hNH] at hQMap
  have hSMap := nongrowing_balance s (L+4) (i+4) hs hMH hSNG
  rw [hSV (i+4) hMH] at hSMap
  have hSVReduced :
      v (i+4)+10*carry s (i+5)=2*s (i+4)+1+backCarry s (L+4) (i+5) := by
    simpa only [hSLowH,hSBackH,Nat.add_zero] using hSMap
  have hDWindow := small_d_window (d (i+4)) (u (i+4))
    (backCarry d (L+3) (i+5)) hDH.2.2.2.2.1
    (by simpa only [hDNext.2,hDBackH,hDLowH] using hDMap)
  have hUWindow := small_u_window (u (i+4)) (r (i+4))
    (backCarry u (L+3) (i+5)) hUH.2.2.2.2.1
    (by simpa only [hUNext,hUBackH,hULowH,Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hUMap)
  refine ⟨hEHRoom,hEPorts.1,hEPorts.2,hEBackT,
    hDNext.1,hDUpper,hUSmall,hSSmall,hDNext.2,hUNext,hSVReduced,?_⟩
  rcases hTCases with
    ⟨hDTwelve,_hUFive,_hRTen,hQOne,hRBackH,hQLowH,hQBackT,_hFThree⟩ |
    ⟨hDThirteen,_hUSeven,_hRFourteen,hQTen,hRBackH,hQLowH,hQBackT,_hFFour⟩
  · have hQReduced :
        s (i+4)+10*carry q (i+5)=q (i+4)+1+backCarry q (L+3) (i+4) := by
      simpa only [hHPred,hQOne,hQBackT,hQLowH,Nat.add_zero] using hQMap
    have hRSmall : r (i+4)≤9 :=
      small_reflected_zero_bound (r (i+4)) (backCarry r (L+3) (i+5))
        (by simpa only [hRBackH] using hRH.2.2.2.2.2.2.2.2)
    have hRNotNine : r (i+4)≠9 := by
      intro hRNine
      have hQNine : q (i+4)=9 :=
        small_r_nine (q (i+4)) (carry r (i+5)) (backCarry r (L+3) (i+5))
          hRH.2.2.1
          (by simpa only [hRNine,hRLowH] using hRH.2.2.2.2.2.2.1)
          (by simpa only [hRNine,hRBackH] using hRH.2.2.2.2.2.2.2.2)
          (by simpa only [hRNine,hRBackH,hRLowH,Nat.add_zero] using hRMap)
      exact small_q_nine_false (s (i+4)) (carry q (i+5))
        (backCarry q (L+3) (i+4)) hSSmall
        (by simpa only [hQNine,hQLowH] using hQH.2.2.2.2.2.1)
        (by simpa only [hQNine] using hQReduced)
    have hREight : r (i+4)≤8 :=
      small_not_nine (r (i+4)) hRSmall hRNotNine
    have hRNext : carry r (i+5)=0 :=
      small_low_one_zero (r (i+4)) (carry r (i+5)) hREight
        (by simpa only [hRLowH] using hRH.2.2.2.2.2.1)
    have hRWindow := small_r_a_window (r (i+4)) (q (i+4))
      (backCarry r (L+3) (i+5)) hRH.2.2.2.2.1
      (by simpa only [hRNext,hRBackH,hRLowH,Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hRMap)
    have hQPairs := small_q_a_pairs (q (i+4)) (s (i+4)) (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
      hRWindow.1 hSSmall hQH.2.2.1 hQH.2.2.2.1 hQH.2.2.2.2.1
      (by simpa only [hQLowH] using hQH.2.2.2.2.2.1)
      (by simpa only [hQLowH] using hQH.2.2.2.2.2.2.1)
      hQH.2.2.2.2.2.2.2.1 hQH.2.2.2.2.2.2.2.2 hQReduced hSAllowed
    exact Or.inl ⟨hDTwelve,hRNext,
      small_chain_a (d (i+4)) (u (i+4)) (r (i+4)) (q (i+4)) (s (i+4))
        hDWindow hUWindow hRWindow.2 hQPairs⟩
  · have hQReduced :
        s (i+4)+10*carry q (i+5)=q (i+4)+1+backCarry q (L+3) (i+4) :=
      small_q_b_reduce (q (i+4)) (s (i+4)) (carry q (i+5))
        (backCarry q (L+3) (i+4))
        (by simpa only [hHPred,hQTen,hQBackT,hQLowH] using hQMap)
    have hRNext := small_reflected_one_low_next
      (r (i+4)) (carry r (i+5)) (backCarry r (L+3) (i+5))
      hRH.2.2.2.2.1 hRH.2.2.1
      (by simpa only [hRBackH] using hRH.2.2.2.2.2.2.2.1)
      (by simpa only [hRLowH] using hRH.2.2.2.2.2.2.1)
    have hRWindow := small_r_b_window (r (i+4)) (q (i+4))
      (backCarry r (L+3) (i+5)) hRH.2.2.2.2.1
      (by simpa only [hRNext.2,hRBackH,hRLowH] using hRMap)
    have hUEight : u (i+4)≤8 :=
      small_u_eight (d (i+4)) (u (i+4)) hDUpper hDWindow
    have hRSeventeen : r (i+4)≤17 :=
      small_r_seventeen (u (i+4)) (r (i+4)) hUEight hUWindow
    have hQSixteen : q (i+4)≤16 :=
      small_q_sixteen (r (i+4)) (q (i+4)) hRSeventeen hRWindow
    have hQPairs := small_q_b_pairs (q (i+4)) (s (i+4)) (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
      hQSixteen hSSmall hQH.2.2.1 hQH.2.2.2.1 hQH.2.2.2.2.1
      (by simpa only [hQLowH] using hQH.2.2.2.2.2.1)
      (by simpa only [hQLowH] using hQH.2.2.2.2.2.2.1)
      hQH.2.2.2.2.2.2.2.1 hQH.2.2.2.2.2.2.2.2 hQReduced hSAllowed
    exact Or.inr ⟨hDThirteen,hRNext.2,
      small_chain_b (d (i+4)) (u (i+4)) (r (i+4)) (q (i+4)) (s (i+4))
        hDWindow hUWindow hRWindow hQPairs⟩

#print axioms three_growing_zero_following_a9_v_nine_successor

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineSuccessor
