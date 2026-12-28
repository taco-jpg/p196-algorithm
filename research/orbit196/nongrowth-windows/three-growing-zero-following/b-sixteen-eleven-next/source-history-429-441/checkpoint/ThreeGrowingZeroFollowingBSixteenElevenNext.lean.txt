import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext

/-!
SOURCE_ONLY_UNCOMPILED. Exact corrected original59 plus Q_(i+3)=11.
The complete parent result is retained. H=i+4 and K=i+5 keep their literal widths.
SAME A/E K bounds give D_K<=10. Reflected D/U/R bits111 at K would force
U_K9 and R_K0, contradicting reflected R_K1. The two H profiles therefore
exclude Q_H9 and Q_H17 without a new guard or strict F-room assumption.
All remaining reflected bits stay explicit. A named H guard is used only in
conditional conclusions. No accepted-ray inlet is presumed, no finite search,
native run, accepted proof replay or global196 claim.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenElevenNext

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

private theorem q11_indices (L i : Nat) (h : i+4<L) :
    0<i+4 ∧ 0<i+5 ∧ i+4<L+1 ∧ i+4<L+2 ∧
    i+4<L+3 ∧ i+4<L+4 ∧ i+5<L+1 ∧ i+5<L+2 ∧
    i+5<L+3 ∧ i+5<L+4 ∧ i+5-1=i+4 := by
  omega

private theorem small_a_h_values (a e : Nat)
    (h : a=e+2) (he : e=10 ∨ e=11) : a=12 ∨ a=13 := by
  omega

private theorem small_a_h_ports (a c b n : Nat)
    (hCol : ScalarColumn a 1 c b n) (ha : a=12 ∨ a=13) :
    c=1 ∧ b=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_h_ports (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : e=10 ∨ e=11) :
    c=1 ∧ b=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_h_low (d c n : Nat)
    (hCol : ScalarColumn d 1 c 0 n) (hd : d=7 ∨ d=8) : c=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_u_h_lower (u d b : Nat)
    (hd : d=7 ∨ d=8) (h : u=2*d+1+b) : 15≤u := by
  omega

private theorem small_u_h_low (u c b n : Nat)
    (hCol : ScalarColumn u 1 c b n) (hu : 15≤u) : c=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_r_h_lower (r u b : Nat)
    (hu : 15≤u) (h : r+20=2*u+1+b) : 11≤r := by
  omega

private theorem small_r_h_low (r c b n : Nat)
    (hCol : ScalarColumn r 0 c b n) (hr : 11≤r) : c=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_k_upper (a e c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (hMap : e+10*(c+1)=a+12+1+b ∨ e+10*(c+1)=a+13+1+b) :
    e≤13 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_k_upper (e d c b n : Nat)
    (hCol : ScalarColumn e 1 c b n) (he : e≤13)
    (hMap : d+10*(c+1)=e+10+1+b ∨ d+10*(c+1)=e+11+1+b) :
    d≤10 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_reflected_one_lower (x c n : Nat)
    (hCol : ScalarColumn x 1 c 1 n) : 9≤x := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_k_to_u_nine (d u c n : Nat)
    (hCol : ScalarColumn d 0 c 1 n) (hd : d≤10) (hu : 9≤u)
    (hMap : u+10*(c+1)=2*d+n) : u=9 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_nine_one_bits (c n : Nat)
    (hCol : ScalarColumn 9 1 c 1 n) : c=1 ∧ n=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_r_zero_contradiction (r : Nat)
    (hr : 9≤r) (h : r+20=20) : False := by
  omega

private theorem small_h7_r (u r bd bu : Nat)
    (hu : u=15+bd) (hMap : r+20=2*u+1+bu) :
    r=11+2*bd+bu := by
  omega

private theorem small_h8_r (u r bd bu : Nat)
    (hu : u=17+bd) (hMap : r+20=2*u+1+bu) :
    r=15+2*bd+bu := by
  omega

private theorem small_h7_q (r q bd bu br : Nat)
    (hr : r=11+2*bd+bu) (hMap : q+20=2*r+br) :
    q=2+4*bd+2*bu+br := by
  omega

private theorem small_h8_q (r q bd bu br : Nat)
    (hr : r=15+2*bd+bu) (hMap : q+20=2*r+br) :
    q=10+4*bd+2*bu+br := by
  omega

private theorem small_h7_q_range (q bd bu br : Nat)
    (hd : bd≤1) (hu : bu≤1) (hr : br≤1)
    (hNo : ¬ (bd=1 ∧ bu=1 ∧ br=1))
    (h : q=2+4*bd+2*bu+br) : 2≤q ∧ q≤8 := by
  omega

private theorem small_h8_q_range (q bd bu br : Nat)
    (hd : bd≤1) (hu : bu≤1) (hr : br≤1)
    (hNo : ¬ (bd=1 ∧ bu=1 ∧ br=1))
    (h : q=10+4*bd+2*bu+br) : 10≤q ∧ q≤16 := by
  omega

private theorem small_small_q_ports (q c b n : Nat)
    (hCol : ScalarColumn q 1 c b n) (hq : 2≤q ∧ q≤8) :
    c=0 ∧ b=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_large_q_ports (q c b n : Nat)
    (hCol : ScalarColumn q 1 c b n) (hq : 10≤q ∧ q≤16) :
    c=1 ∧ b=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_h7_s (s q : Nat)
    (hq : 2≤q ∧ q≤8) (h : s+10=q+12) :
    s=q+2 ∧ 4≤s ∧ s≤10 := by
  omega

private theorem small_h8_s (s q : Nat)
    (hq : 10≤q ∧ q≤16) (h : s+20=q+13) :
    s+7=q ∧ 3≤s ∧ s≤9 := by
  omega

private theorem small_f_twelve (f : Nat)
    (h : f+7=12 ∨ f=12+2) : f=5 ∨ f=14 := by
  omega

private theorem small_f_thirteen (f : Nat)
    (h : f+7=13 ∨ f=13+2) : f=6 ∨ f=15 := by
  omega

private theorem small_h7_guard_q (q s b c : Nat)
    (hq : 2≤q ∧ q≤8) (hs : s=q+2)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) c) :
    q=2 ∨ q=3 ∨ q=4 ∨ q=7 ∨ q=8 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

private theorem small_h8_guard_q (q s b c : Nat)
    (hq : 10≤q ∧ q≤16) (hs : s+7=q)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) c) :
    q=11 ∨ q=12 ∨ q=13 ∨ q=16 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

theorem three_growing_zero_following_b_sixteen_eleven_next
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
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hDSixteen : d (i+3)=16)
    (hQAtT : q (i+3)=11) :
    ((a (i+3)=d (i+3) ∧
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
      11≤v (i+3) ∧ v (i+3)≤14 ∧ carry v (i+4)=1 ∧ backCarry v (L+4) (i+3)=1)))) ∧

    i+4<L ∧
    (a (i+3)=16 ∧ e (i+3)=6) ∧
    ((f (i+3)=7 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=16 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    a (i+4)=e (i+4)+2 ∧
    ((f (i+4)+7=a (i+4) ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0 ∧ i+5<L) ∨
     (f (i+4)=a (i+4)+2 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    (carry a (i+4)=1 ∧ carry e (i+4)=0 ∧
     carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
     carry q (i+4)=1 ∧ carry s (i+4)=1) ∧
    ((u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=10 ∧ s (i+3)=10 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      d (i+4)=9 ∧ e (i+4)=12 ∧
      (u (i+4)=9 ∨ u (i+4)=10) ∧ r (i+4)≤2 ∧ q (i+4)≤5 ∧
      s (i+4)=q (i+4)+1) ∨
     (u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=11 ∧ s (i+3)=11 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      ((d (i+4)=7 ∧ e (i+4)=10) ∨ (d (i+4)=8 ∧ e (i+4)=11))) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=14 ∧ s (i+3)=14 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      ((d (i+4)=14 ∧ e (i+4)=8) ∨
       ((d (i+4)=15 ∨ d (i+4)=16) ∧ e (i+4)=9)) ∧
      9≤u (i+4) ∧ u (i+4)≤14 ∧ r (i+4)≤9 ∧
      4≤s (i+4) ∧ s (i+4)≤14) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=15 ∧ s (i+3)=15 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      d (i+4)=16 ∧ e (i+4)=9 ∧ u (i+4)=14 ∧
      (r (i+4)=9 ∨ r (i+4)=10) ∧
      (q (i+4)=0 ∨ q (i+4)=1 ∨ q (i+4)=8 ∨ q (i+4)=9) ∧
      (s (i+4)=5 ∨ s (i+4)=6 ∨ s (i+4)=7 ∨ s (i+4)=14))) ∧
    s (i+4)+10*(carry q (i+5)+1)=
      q (i+4)+q (i+3)+1+backCarry q (L+3) (i+4)) ∧
    (u (i+3)=12 ∧ r (i+3)=5 ∧ s (i+3)=11 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1) ∧
    (carry d (i+5)=0 ∧ carry u (i+5)=1 ∧ carry r (i+5)=1 ∧
      carry a (i+5)=1 ∧ carry e (i+5)=1) ∧
    (backCarry a (L+1) (i+4)=1 ∧ backCarry e (L+2) (i+4)=1) ∧
    d (i+5)≤10 ∧
    ¬ (backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
      backCarry r (L+3) (i+5)=1) ∧
    ((d (i+4)=7 ∧ e (i+4)=10 ∧ a (i+4)=12 ∧
      (f (i+4)=5 ∨ f (i+4)=14) ∧
      u (i+4)=15+backCarry d (L+3) (i+5) ∧
      r (i+4)=11+2*backCarry d (L+3) (i+5)+backCarry u (L+3) (i+5) ∧
      q (i+4)=2+4*backCarry d (L+3) (i+5)+
        2*backCarry u (L+3) (i+5)+backCarry r (L+3) (i+5) ∧
      2≤q (i+4) ∧ q (i+4)≤8 ∧
      carry q (i+5)=0 ∧ backCarry q (L+3) (i+4)=0 ∧
      s (i+4)=q (i+4)+2 ∧ 4≤s (i+4) ∧ s (i+4)≤10 ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
        q (i+4)=2 ∨ q (i+4)=3 ∨ q (i+4)=4 ∨ q (i+4)=7 ∨ q (i+4)=8)) ∨
    (d (i+4)=8 ∧ e (i+4)=11 ∧ a (i+4)=13 ∧
      (f (i+4)=6 ∨ f (i+4)=15) ∧
      u (i+4)=17+backCarry d (L+3) (i+5) ∧
      r (i+4)=15+2*backCarry d (L+3) (i+5)+backCarry u (L+3) (i+5) ∧
      q (i+4)=10+4*backCarry d (L+3) (i+5)+
        2*backCarry u (L+3) (i+5)+backCarry r (L+3) (i+5) ∧
      10≤q (i+4) ∧ q (i+4)≤16 ∧
      carry q (i+5)=1 ∧ backCarry q (L+3) (i+4)=1 ∧
      s (i+4)+7=q (i+4) ∧ 3≤s (i+4) ∧ s (i+4)≤9 ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
        q (i+4)=11 ∨ q (i+4)=12 ∨ q (i+4)=13 ∨ q (i+4)=16))) ∧
    v (i+4)+10*(carry s (i+5)+backCarry s (L+4) (i+4))=
      2*s (i+4)+1+backCarry s (L+4) (i+5) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext.three_growing_zero_following_b_sixteen_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen
  have hParent := hWhole
  rcases hParent with ⟨hB,hHR,hATET,hFT,hAH,hFH,hLow,hRows,hQMapH⟩
  rcases hLow with ⟨hLAH,hLEH,hLDH,hLUH,hLRH,hLQH,hLSH⟩
  have hEleven :
      u (i+3)=12 ∧ r (i+3)=5 ∧ s (i+3)=11 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      ((d (i+4)=7 ∧ e (i+4)=10) ∨ (d (i+4)=8 ∧ e (i+4)=11)) := by
    rcases hRows with h10 | h11 | h14 | h15
    · exact False.elim ((by decide : (10 : Nat)≠11) (h10.2.2.1.symm.trans hQAtT))
    · rcases h11 with ⟨hUT,hRT,hQT,hST,hBDH,hBUH,hBRH,hDE⟩
      exact ⟨hUT,hRT,hST,hBDH,hBUH,hBRH,hDE⟩
    · exact False.elim ((by decide : (14 : Nat)≠11) (h14.2.2.1.symm.trans hQAtT))
    · exact False.elim ((by decide : (15 : Nat)≠11) (h15.2.2.1.symm.trans hQAtT))
  rcases hEleven with ⟨hUT,hRT,hST,hBDH,hBUH,hBRH,hDE⟩
  have hDValues : d (i+4)=7 ∨ d (i+4)=8 := by
    rcases hDE with h7 | h8
    · exact Or.inl h7.1
    · exact Or.inr h8.1
  have hEValues : e (i+4)=10 ∨ e (i+4)=11 := by
    rcases hDE with h7 | h8
    · exact Or.inl h7.2
    · exact Or.inr h8.2
  have hAValues : a (i+4)=12 ∨ a (i+4)=13 :=
    small_a_h_values (a (i+4)) (e (i+4)) hAH hEValues
  rcases q11_indices L i hHR with
    ⟨hHPos,hKPos,hAHR,hEHR,hDHR,hSHR,hAKR,hEKR,hDKR,hSKR,hKPrev⟩
  have hAcH : ScalarColumn (a (i+4)) 1 (carry a (i+5))
      (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5)) := by
    simpa only [hLAH,Nat.add_assoc] using
      column_constraints a (L+1) (i+4) ha hAHR
  have hEcH : ScalarColumn (e (i+4)) 0 (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) := by
    simpa only [hLEH,Nat.add_assoc] using
      column_constraints e (L+2) (i+4) he hEHR
  have hDcH : ScalarColumn (d (i+4)) 1 (carry d (i+5))
      0 (backCarry d (L+3) (i+5)) := by
    simpa only [hLDH,hBDH,Nat.add_assoc] using
      column_constraints d (L+3) (i+4) hd hDHR
  have hUcH : ScalarColumn (u (i+4)) 1 (carry u (i+5))
      1 (backCarry u (L+3) (i+5)) := by
    simpa only [hLUH,hBUH,Nat.add_assoc] using
      column_constraints u (L+3) (i+4) hu hDHR
  have hRcH : ScalarColumn (r (i+4)) 0 (carry r (i+5))
      1 (backCarry r (L+3) (i+5)) := by
    simpa only [hLRH,hBRH,Nat.add_assoc] using
      column_constraints r (L+3) (i+4) hr hDHR
  have hQcH : ScalarColumn (q (i+4)) 1 (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) := by
    simpa only [hLQH,Nat.add_assoc] using
      column_constraints q (L+3) (i+4) hq hDHR
  rcases small_a_h_ports (a (i+4)) (carry a (i+5))
    (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5)) hAcH hAValues
    with ⟨hLAK,hBAH⟩
  rcases small_e_h_ports (e (i+4)) (carry e (i+5))
    (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) hEcH hEValues
    with ⟨hLEK,hBEH⟩
  have hLDK : carry d (i+5)=0 :=
    small_d_h_low (d (i+4)) (carry d (i+5))
      (backCarry d (L+3) (i+5)) hDcH hDValues
  have hDMapH : u (i+4)=2*d (i+4)+1+backCarry d (L+3) (i+5) := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hLDK,hBDH,hLDH,Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.add_assoc] using h
  have hULower : 15≤u (i+4) :=
    small_u_h_lower (u (i+4)) (d (i+4)) (backCarry d (L+3) (i+5)) hDValues hDMapH
  have hLUK : carry u (i+5)=1 :=
    small_u_h_low (u (i+4)) (carry u (i+5)) 1
      (backCarry u (L+3) (i+5)) hUcH hULower
  have hUMapH : r (i+4)+20=2*u (i+4)+1+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hLUK,hBUH,hLUH,Nat.add_assoc] using h
  have hRLower : 11≤r (i+4) :=
    small_r_h_lower (r (i+4)) (u (i+4)) (backCarry u (L+3) (i+5)) hULower hUMapH
  have hLRK : carry r (i+5)=1 :=
    small_r_h_low (r (i+4)) (carry r (i+5)) 1
      (backCarry r (L+3) (i+5)) hRcH hRLower
  have hRMapH : q (i+4)+20=2*r (i+4)+backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
    rw [hRQ (i+4) hDHR] at h
    simpa only [hLRK,hBRH,hLRH,Nat.add_zero,Nat.add_assoc] using h
  have hAcK : ScalarColumn (a (i+5)) 1 (carry a (i+6))
      (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6)) := by
    simpa only [hLAK,Nat.add_assoc] using
      column_constraints a (L+1) (i+5) ha hAKR
  have hEcK : ScalarColumn (e (i+5)) 1 (carry e (i+6))
      (backCarry e (L+2) (i+5)) (backCarry e (L+2) (i+6)) := by
    simpa only [hLEK,Nat.add_assoc] using
      column_constraints e (L+2) (i+5) he hEKR
  have hDcK : ScalarColumn (d (i+5)) 0 (carry d (i+6))
      (backCarry d (L+3) (i+5)) (backCarry d (L+3) (i+6)) := by
    simpa only [hLDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+5) hd hDKR
  have hUcK : ScalarColumn (u (i+5)) 1 (carry u (i+6))
      (backCarry u (L+3) (i+5)) (backCarry u (L+3) (i+6)) := by
    simpa only [hLUK,Nat.add_assoc] using
      column_constraints u (L+3) (i+5) hu hDKR
  have hRcK : ScalarColumn (r (i+5)) 1 (carry r (i+6))
      (backCarry r (L+3) (i+5)) (backCarry r (L+3) (i+6)) := by
    simpa only [hLRK,Nat.add_assoc] using
      column_constraints r (L+3) (i+5) hr hDKR
  have hAMapK : e (i+5)+10*(carry a (i+6)+1)=
      a (i+5)+a (i+4)+1+backCarry a (L+1) (i+5) := by
    have h := growing_balance a (L+1) (i+5) ha hKPos hAKR hAG
    rw [hAE (i+5) hAKR] at h
    simpa only [hKPrev,hLAK,hBAH,Nat.add_assoc] using h
  have hEKUpper : e (i+5)≤13 :=
    small_e_k_upper (a (i+5)) (e (i+5)) (carry a (i+6))
      (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6)) hAcK (by
        rcases hAValues with h12 | h13
        · exact Or.inl (by simpa only [h12] using hAMapK)
        · exact Or.inr (by simpa only [h13] using hAMapK))
  have hEMapK : d (i+5)+10*(carry e (i+6)+1)=
      e (i+5)+e (i+4)+1+backCarry e (L+2) (i+5) := by
    have h := growing_balance e (L+2) (i+5) he hKPos hEKR hEG
    rw [hED (i+5) hEKR] at h
    simpa only [hKPrev,hLEK,hBEH,Nat.add_assoc] using h
  have hDKUpper : d (i+5)≤10 :=
    small_d_k_upper (e (i+5)) (d (i+5)) (carry e (i+6))
      (backCarry e (L+2) (i+5)) (backCarry e (L+2) (i+6)) hEcK hEKUpper (by
        rcases hEValues with h10 | h11
        · exact Or.inl (by simpa only [h10] using hEMapK)
        · exact Or.inr (by simpa only [h11] using hEMapK))
  have hDMapK : u (i+5)+10*(carry d (i+6)+backCarry d (L+3) (i+5))=
      2*d (i+5)+backCarry d (L+3) (i+6) := by
    have h := nongrowing_balance d (L+3) (i+5) hd hDKR hDNG
    rw [hDU (i+5) hDKR] at h
    simpa only [hLDK,Nat.add_zero,Nat.add_assoc] using h
  have hUMapK : r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
      2*u (i+5)+1+backCarry u (L+3) (i+6) := by
    have h := nongrowing_balance u (L+3) (i+5) hu hDKR hUNG
    rw [hUR (i+5) hDKR] at h
    simpa only [hLUK,Nat.add_assoc] using h
  have hNo111 : ¬ (backCarry d (L+3) (i+5)=1 ∧
      backCarry u (L+3) (i+5)=1 ∧ backCarry r (L+3) (i+5)=1) := by
    rintro ⟨hBDK,hBUK,hBRK⟩
    have hUKLower : 9≤u (i+5) :=
      small_reflected_one_lower (u (i+5)) (carry u (i+6))
        (backCarry u (L+3) (i+6)) (by simpa only [hBUK] using hUcK)
    have hUKNine : u (i+5)=9 :=
      small_d_k_to_u_nine (d (i+5)) (u (i+5)) (carry d (i+6))
        (backCarry d (L+3) (i+6))
        (by simpa only [hBDK] using hDcK) hDKUpper hUKLower
        (by simpa only [hBDK] using hDMapK)
    rcases small_nine_one_bits (carry u (i+6))
      (backCarry u (L+3) (i+6)) (by simpa only [hUKNine,hBUK] using hUcK)
      with ⟨hLUI,hBUI⟩
    have hRKLower : 9≤r (i+5) :=
      small_reflected_one_lower (r (i+5)) (carry r (i+6))
        (backCarry r (L+3) (i+6)) (by simpa only [hBRK] using hRcK)
    exact small_r_zero_contradiction (r (i+5)) hRKLower
      (by simpa only [hUKNine,hBUK,hLUI,hBUI] using hUMapK)
  have hBDKBound := back_bit d (L+3) (i+5) hd
  have hBUKBound := back_bit u (L+3) (i+5) hu
  have hBRKBound := back_bit r (L+3) (i+5) hr
  have hSMapH : v (i+4)+10*(carry s (i+5)+backCarry s (L+4) (i+4))=
      2*s (i+4)+1+backCarry s (L+4) (i+5) := by
    have h := nongrowing_balance s (L+4) (i+4) hs hSHR hSNG
    rw [hSV (i+4) hSHR] at h
    simpa only [hLSH,Nat.add_assoc] using h
  have hProfiles :
    (d (i+4)=7 ∧ e (i+4)=10 ∧ a (i+4)=12 ∧
      (f (i+4)=5 ∨ f (i+4)=14) ∧
      u (i+4)=15+backCarry d (L+3) (i+5) ∧
      r (i+4)=11+2*backCarry d (L+3) (i+5)+backCarry u (L+3) (i+5) ∧
      q (i+4)=2+4*backCarry d (L+3) (i+5)+
        2*backCarry u (L+3) (i+5)+backCarry r (L+3) (i+5) ∧
      2≤q (i+4) ∧ q (i+4)≤8 ∧
      carry q (i+5)=0 ∧ backCarry q (L+3) (i+4)=0 ∧
      s (i+4)=q (i+4)+2 ∧ 4≤s (i+4) ∧ s (i+4)≤10 ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
        q (i+4)=2 ∨ q (i+4)=3 ∨ q (i+4)=4 ∨ q (i+4)=7 ∨ q (i+4)=8)) ∨
    (d (i+4)=8 ∧ e (i+4)=11 ∧ a (i+4)=13 ∧
      (f (i+4)=6 ∨ f (i+4)=15) ∧
      u (i+4)=17+backCarry d (L+3) (i+5) ∧
      r (i+4)=15+2*backCarry d (L+3) (i+5)+backCarry u (L+3) (i+5) ∧
      q (i+4)=10+4*backCarry d (L+3) (i+5)+
        2*backCarry u (L+3) (i+5)+backCarry r (L+3) (i+5) ∧
      10≤q (i+4) ∧ q (i+4)≤16 ∧
      carry q (i+5)=1 ∧ backCarry q (L+3) (i+4)=1 ∧
      s (i+4)+7=q (i+4) ∧ 3≤s (i+4) ∧ s (i+4)≤9 ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
        q (i+4)=11 ∨ q (i+4)=12 ∨ q (i+4)=13 ∨ q (i+4)=16)) := by
    rcases hDE with h7 | h8
    · rcases h7 with ⟨hDH,hEH⟩
      have hAHValue : a (i+4)=12 := by
        simpa only [hEH] using hAH
      have hFValue : f (i+4)=5 ∨ f (i+4)=14 :=
        small_f_twelve (f (i+4)) (by
          rcases hFH with hLow | hHigh
          · exact Or.inl (by simpa only [hAHValue] using hLow.1)
          · exact Or.inr (by simpa only [hAHValue] using hHigh.1))
      have hUH : u (i+4)=15+backCarry d (L+3) (i+5) := by
        simpa only [hDH] using hDMapH
      have hRH : r (i+4)=11+2*backCarry d (L+3) (i+5)+
          backCarry u (L+3) (i+5) :=
        small_h7_r (u (i+4)) (r (i+4)) (backCarry d (L+3) (i+5))
          (backCarry u (L+3) (i+5)) hUH hUMapH
      have hQH : q (i+4)=2+4*backCarry d (L+3) (i+5)+
          2*backCarry u (L+3) (i+5)+backCarry r (L+3) (i+5) :=
        small_h7_q (r (i+4)) (q (i+4)) (backCarry d (L+3) (i+5))
          (backCarry u (L+3) (i+5)) (backCarry r (L+3) (i+5)) hRH hRMapH
      have hQRange : 2≤q (i+4) ∧ q (i+4)≤8 :=
        small_h7_q_range (q (i+4)) (backCarry d (L+3) (i+5))
          (backCarry u (L+3) (i+5)) (backCarry r (L+3) (i+5))
          hBDKBound hBUKBound hBRKBound hNo111 hQH
      rcases small_small_q_ports (q (i+4)) (carry q (i+5))
        (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) hQcH hQRange
        with ⟨hLQK,hBQH⟩
      have hSInfo : s (i+4)=q (i+4)+2 ∧ 4≤s (i+4) ∧ s (i+4)≤10 :=
        small_h7_s (s (i+4)) (q (i+4)) hQRange
          (by simpa only [hLQK,hQAtT,hBQH,Nat.add_zero,Nat.add_assoc] using hQMapH)
      have hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
          q (i+4)=2 ∨ q (i+4)=3 ∨ q (i+4)=4 ∨ q (i+4)=7 ∨ q (i+4)=8 := by
        intro hGuardH
        exact small_h7_guard_q (q (i+4)) (s (i+4))
          (backCarry s (L+4) (i+5)) (carry v (i+4)+backCarry v (L+4) (i+5))
          hQRange hSInfo.1 (by simpa only [hLSH] using hGuardH)
      exact Or.inl ⟨hDH,hEH,hAHValue,hFValue,hUH,hRH,hQH,
        hQRange.1,hQRange.2,hLQK,hBQH,hSInfo.1,hSInfo.2.1,hSInfo.2.2,hGuard⟩
    · rcases h8 with ⟨hDH,hEH⟩
      have hAHValue : a (i+4)=13 := by
        simpa only [hEH] using hAH
      have hFValue : f (i+4)=6 ∨ f (i+4)=15 :=
        small_f_thirteen (f (i+4)) (by
          rcases hFH with hLow | hHigh
          · exact Or.inl (by simpa only [hAHValue] using hLow.1)
          · exact Or.inr (by simpa only [hAHValue] using hHigh.1))
      have hUH : u (i+4)=17+backCarry d (L+3) (i+5) := by
        simpa only [hDH] using hDMapH
      have hRH : r (i+4)=15+2*backCarry d (L+3) (i+5)+
          backCarry u (L+3) (i+5) :=
        small_h8_r (u (i+4)) (r (i+4)) (backCarry d (L+3) (i+5))
          (backCarry u (L+3) (i+5)) hUH hUMapH
      have hQH : q (i+4)=10+4*backCarry d (L+3) (i+5)+
          2*backCarry u (L+3) (i+5)+backCarry r (L+3) (i+5) :=
        small_h8_q (r (i+4)) (q (i+4)) (backCarry d (L+3) (i+5))
          (backCarry u (L+3) (i+5)) (backCarry r (L+3) (i+5)) hRH hRMapH
      have hQRange : 10≤q (i+4) ∧ q (i+4)≤16 :=
        small_h8_q_range (q (i+4)) (backCarry d (L+3) (i+5))
          (backCarry u (L+3) (i+5)) (backCarry r (L+3) (i+5))
          hBDKBound hBUKBound hBRKBound hNo111 hQH
      rcases small_large_q_ports (q (i+4)) (carry q (i+5))
        (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) hQcH hQRange
        with ⟨hLQK,hBQH⟩
      have hSInfo : s (i+4)+7=q (i+4) ∧ 3≤s (i+4) ∧ s (i+4)≤9 :=
        small_h8_s (s (i+4)) (q (i+4)) hQRange
          (by simpa only [hLQK,hQAtT,hBQH,Nat.add_zero,Nat.add_assoc] using hQMapH)
      have hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
          q (i+4)=11 ∨ q (i+4)=12 ∨ q (i+4)=13 ∨ q (i+4)=16 := by
        intro hGuardH
        exact small_h8_guard_q (q (i+4)) (s (i+4))
          (backCarry s (L+4) (i+5)) (carry v (i+4)+backCarry v (L+4) (i+5))
          hQRange hSInfo.1 (by simpa only [hLSH] using hGuardH)
      exact Or.inr ⟨hDH,hEH,hAHValue,hFValue,hUH,hRH,hQH,
        hQRange.1,hQRange.2,hLQK,hBQH,hSInfo.1,hSInfo.2.1,hSInfo.2.2,hGuard⟩
  exact ⟨hWhole,⟨hUT,hRT,hST,hBDH,hBUH,hBRH⟩,
    ⟨hLDK,hLUK,hLRK,hLAK,hLEK⟩,⟨hBAH,hBEH⟩,hDKUpper,hNo111,hProfiles,hSMapH⟩

#print axioms three_growing_zero_following_b_sixteen_eleven_next

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenElevenNext
