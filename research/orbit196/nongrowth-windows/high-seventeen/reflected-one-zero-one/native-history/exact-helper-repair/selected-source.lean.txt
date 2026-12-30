import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Shared SAME future15 reflected101 classification. Full original30 interface, exact eight correlated rows and guard retained. Six primitive helpers reused literally; new narrow universal arithmetic proofs avoid a large global omega context. No DATA or orbit witness is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenReflectedOneZeroOneFuture

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)


private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he


private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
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
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega


private theorem narrow_zero_back_upper (x b bn : Nat)
    (hb : b=0) (h : x+bn≤10*b+9) : x+bn≤9 := by
  omega


private theorem narrow_sv_cases (s v n bn vn : Nat)
    (hn : n≤1) (hS : s+bn≤9) (hV : v+vn≤9)
    (hLo : 10*n≤s+1) (hHi : s+1≤10*n+9)
    (hMap : v+10*n=2*s+1+bn) : s≤4 ∨ s=9 := by
  have hnCases : n=0 ∨ n=1 := by omega
  rcases hnCases with hZero | hOne <;> omega


private theorem narrow_previous_three (b bn : Nat)
    (_hbn : bn≤1) (_hLo : 10*b≤3+bn) : b=0 := by
  omega

private theorem narrow_previous_twelve (b bn : Nat)
    (_hb : b≤1) (_hHi : 12+bn≤10*b+9) : b=1 := by
  omega

private theorem narrow_twelve_map (s q n b : Nat)
    (_hMap : s+10*(n+1)=q+12+1+b) : s+10*n=q+3+b := by
  omega

private theorem narrow_distinct_modes (x : Nat)
    (_hThree : x=3) (_hTwelve : x=12) : False := by
  omega

private theorem narrow_four_q_profiles (s q n b bn : Nat)
    (_hn : n≤1) (_hb : b≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤q+1) (_hBackLo : 10*b≤q+bn)
    (_hBackHi : q+bn≤10*b+9) (_hS : s≤4 ∨ s=9)
    (_hResidue : s%5≠2 ∧ s%5≠3)
    (_hMap : s+10*n=q+3+b) :
    (q=1 ∧ b=0 ∧ n=0 ∧ s=4) ∨
    (q=6 ∧ b=0 ∧ n=0 ∧ s=9) ∨
    (q=10 ∧ b=1 ∧ n=1 ∧ s=4) ∨
    (q=15 ∧ b=1 ∧ n=1 ∧ s=9) := by
  have hNCases : n=0 ∨ n=1 := by omega
  have hBCases : b=0 ∨ b=1 := by omega
  rcases _hS with hSmall | hNine
  · have hMod : s%5=s := Nat.mod_eq_of_lt (by omega)
    rw [hMod] at _hResidue
    rcases hNCases with hZero | hOne <;>
      rcases hBCases with hBZero | hBOne <;> omega
  · subst s
    rcases hNCases with hZero | hOne <;>
      rcases hBCases with hBZero | hBOne <;> omega

private theorem narrow_sv_4 (v sn vn sbn vbn : Nat)
    (_hSB : 4+sbn≤9) (_hVB : v+vbn≤9)
    (_hSLo : 10*sn≤5) (_hSHi : 5≤10*sn+9)
    (_hVLo : 10*vn≤v+1) (_hVHi : v+1≤10*vn+9)
    (_hMap : v+10*sn=2*4+1+sbn) :
    v=9 ∧ sbn=0 ∧ vbn=0 ∧ sn=0 ∧ vn=1 := by
  omega

private theorem narrow_sv_9 (v sn vn sbn vbn : Nat)
    (_hSB : 9+sbn≤9) (_hVB : v+vbn≤9)
    (_hSLo : 10*sn≤10) (_hSHi : 10≤10*sn+9)
    (_hVLo : 10*vn≤v+1) (_hVHi : v+1≤10*vn+9)
    (_hMap : v+10*sn=2*9+1+sbn) :
    v=9 ∧ sbn=0 ∧ vbn=0 ∧ sn=1 ∧ vn=1 := by
  omega

private theorem narrow_d_3_1 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 15+10*(n+0)=2*x+1+bn) :
    x=7 ∧ n=0 ∧ bn=0 := by
  omega

private theorem narrow_u_3_1 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 10+10*(n+1)=2*x+0+bn) :
    x=15 ∧ n=1 ∧ bn=0 := by
  omega

private theorem narrow_r_3_1 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 1+10*(n+1)=2*x+1+bn) :
    x=10 ∧ n=1 ∧ bn=0 := by
  omega

private theorem narrow_d_3_6 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 16+10*(n+0)=2*x+1+bn) :
    x=7 ∧ n=0 ∧ bn=1 := by
  omega

private theorem narrow_u_3_6 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 12+10*(n+1)=2*x+0+bn) :
    x=16 ∧ n=1 ∧ bn=0 := by
  omega

private theorem narrow_r_3_6 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 6+10*(n+1)=2*x+1+bn) :
    x=12 ∧ n=1 ∧ bn=1 := by
  omega

private theorem narrow_d_3_10 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 17+10*(n+0)=2*x+1+bn) :
    x=8 ∧ n=0 ∧ bn=0 := by
  omega

private theorem narrow_u_3_10 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 14+10*(n+1)=2*x+0+bn) :
    x=17 ∧ n=1 ∧ bn=0 := by
  omega

private theorem narrow_r_3_10 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 10+10*(n+1)=2*x+1+bn) :
    x=14 ∧ n=1 ∧ bn=1 := by
  omega

private theorem narrow_d_3_15 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 18+10*(n+0)=2*x+1+bn) :
    x=8 ∧ n=0 ∧ bn=1 := by
  omega

private theorem narrow_u_3_15 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 17+10*(n+1)=2*x+0+bn) :
    x=18 ∧ n=1 ∧ bn=1 := by
  omega

private theorem narrow_r_3_15 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 15+10*(n+1)=2*x+1+bn) :
    x=17 ∧ n=1 ∧ bn=0 := by
  omega

private theorem narrow_d_12_1 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 0+10*(n+1)=2*x+1+bn) :
    x=9 ∧ n=1 ∧ bn=1 := by
  omega

private theorem narrow_u_12_1 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 0+10*(n+0)=2*x+0+bn) :
    x=0 ∧ n=0 ∧ bn=0 := by
  omega

private theorem narrow_r_12_1 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 1+10*(n+0)=2*x+1+bn) :
    x=0 ∧ n=0 ∧ bn=0 := by
  omega

private theorem narrow_d_12_6 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 1+10*(n+1)=2*x+1+bn) :
    x=10 ∧ n=1 ∧ bn=0 := by
  omega

private theorem narrow_u_12_6 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 2+10*(n+0)=2*x+0+bn) :
    x=1 ∧ n=0 ∧ bn=0 := by
  omega

private theorem narrow_r_12_6 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 6+10*(n+0)=2*x+1+bn) :
    x=2 ∧ n=0 ∧ bn=1 := by
  omega

private theorem narrow_d_12_10 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 2+10*(n+1)=2*x+1+bn) :
    x=10 ∧ n=1 ∧ bn=1 := by
  omega

private theorem narrow_u_12_10 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 4+10*(n+0)=2*x+0+bn) :
    x=2 ∧ n=0 ∧ bn=0 := by
  omega

private theorem narrow_r_12_10 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 10+10*(n+0)=2*x+1+bn) :
    x=4 ∧ n=0 ∧ bn=1 := by
  omega

private theorem narrow_d_12_15 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*1≤x+bn) (_hBackHi : x+bn≤10*1+9)
    (_hMap : 3+10*(n+1)=2*x+1+bn) :
    x=11 ∧ n=1 ∧ bn=0 := by
  omega

private theorem narrow_u_12_15 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+0) (_hHi : x+0≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 7+10*(n+0)=2*x+0+bn) :
    x=3 ∧ n=0 ∧ bn=1 := by
  omega

private theorem narrow_r_12_15 (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+1) (_hHi : x+1≤10*n+9)
    (_hBackLo : 10*0≤x+bn) (_hBackHi : x+bn≤10*0+9)
    (_hMap : 15+10*(n+0)=2*x+1+bn) :
    x=7 ∧ n=0 ∧ bn=0 := by
  omega

theorem after_twelve_thirteen_guarded_profiles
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
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧
      carry s i=1 ∧ carry v i=1)
    (hBack : backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0)
    (hMode :
      (q (i-1)=3 ∧ carry q i=0 ∧ backCarry d N i=0 ∧
        backCarry u N i=1 ∧ backCarry r N i=1) ∨
      (q (i-1)=12 ∧ carry q i=1 ∧ backCarry d N i=1 ∧
        backCarry u N i=0 ∧ backCarry r N i=0))
    (hResidue : s i%5≠2 ∧ s i%5≠3)  :
    v i=9 ∧ (s i=4 ∨ s i=9) ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry v (i+1)=1 ∧
    (q (i-1)=3 → 7≤d i ∧ d i≤8 ∧
      ((d i=7 ∧ u i=15 ∧ r i=10 ∧ q i=1 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=0) ∨
       (d i=7 ∧ u i=16 ∧ r i=12 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=8 ∧ u i=17 ∧ r i=14 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=8 ∧ u i=18 ∧ r i=17 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) ∧
    (q (i-1)=12 → 9≤d i ∧ d i≤11 ∧
      ((d i=9 ∧ u i=0 ∧ r i=0 ∧ q i=1 ∧ s i=4 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=0 ∧ carry s (i+1)=0) ∨
       (d i=10 ∧ u i=1 ∧ r i=2 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=10 ∧ u i=2 ∧ r i=4 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=11 ∧ u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) := by
  have hiN : i<N := by omega
  have hiS : i<N+1 := by omega
  have hiPrev : i-1<N := by omega
  have hPred : i-1+1=i := by omega
  have hDI := column_constraints d N i hd hiN
  have hUI := column_constraints u N i hu hiN
  have hRI := column_constraints r N i hr hiN
  have hQI := column_constraints q N i hq hiN
  have hSI := column_constraints s (N+1) i hs hiS
  have hVI := column_constraints v (N+1) i hv hiS
  have hQPreviousBounds := column_constraints q N (i-1) hq hiPrev
  rw [hPred] at hQPreviousBounds
  have hDMap := nongrowing_balance d N i hd hiN hDNG
  rw [hDU i hiN] at hDMap
  have hUMap := nongrowing_balance u N i hu hiN hUNG
  rw [hUR i hiN] at hUMap
  have hRMap := nongrowing_balance r N i hr hiN hRNG
  rw [hRQ i hiN] at hRMap
  have hQMap := growing_balance q N i hq hi hiN hQG
  rw [hQS i hiN] at hQMap
  have hSMap := nongrowing_balance s (N+1) i hs hiS hSNG
  rw [hSV i hiS] at hSMap
  rcases hLow with ⟨hLD,hLU,hLR,hLS,hLV⟩
  rcases hBack with ⟨hBS,hBV⟩
  have hSBackUpper := narrow_zero_back_upper (s i) (backCarry s (N+1) i)
    (backCarry s (N+1) (i+1)) hBS hSI.2.2.2.2.2.2.2.2
  have hVBackUpper := narrow_zero_back_upper (v i) (backCarry v (N+1) i)
    (backCarry v (N+1) (i+1)) hBV hVI.2.2.2.2.2.2.2.2
  have hSLo : 10*carry s (i+1)≤s i+1 := by
    simpa only [hLS] using hSI.2.2.2.2.2.1
  have hSHi : s i+1≤10*carry s (i+1)+9 := by
    simpa only [hLS] using hSI.2.2.2.2.2.2.1
  have hVLo : 10*carry v (i+1)≤v i+1 := by
    simpa only [hLV] using hVI.2.2.2.2.2.1
  have hVHi : v i+1≤10*carry v (i+1)+9 := by
    simpa only [hLV] using hVI.2.2.2.2.2.2.1
  have hSMapSmall : v i+10*carry s (i+1)=2*s i+1+backCarry s (N+1) (i+1) := by
    simpa only [hBS,hLS,Nat.add_zero] using hSMap
  have hSLocal := narrow_sv_cases (s i) (v i) (carry s (i+1))
    (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
    hSI.2.2.1 hSBackUpper hVBackUpper hSLo hSHi hSMapSmall
  rcases hMode with hThree | hTwelve
  · rcases hThree with ⟨hQPrev,hLQ,hBD,hBU,hBR⟩
    have hQPreviousBack := narrow_previous_three (backCarry q N (i-1))
      (backCarry q N i) hQI.2.2.2.1
      (by simpa only [hQPrev] using hQPreviousBounds.2.2.2.2.2.2.2.1)
    have hQMapSmall : s i+10*carry q (i+1)=q i+3+backCarry q N i := by
      simpa only [hQPrev,hLQ,hQPreviousBack,Nat.add_zero] using hQMap
    have hQLo0 : 10*carry q (i+1)≤q i := by
      simpa only [hLQ,Nat.add_zero] using hQI.2.2.2.2.2.1
    have hQLo : 10*carry q (i+1)≤q i+1 :=
      Nat.le_trans hQLo0 (Nat.le_succ (q i))
    have hQCases := narrow_four_q_profiles (s i) (q i) (carry q (i+1))
      (backCarry q N i) (backCarry q N (i+1))
      hQI.2.2.1 hQI.2.2.2.1 hQI.2.2.2.2.1 hQLo
      hQI.2.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.2 hSLocal hResidue hQMapSmall
    rcases hQCases with hOne | hSix | hTen | hFifteen
    · rcases hOne with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_4 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_3_1 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_3_1 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_3_1 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inl hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun _ => ⟨(by simpa only [hD.1] using (show 7≤7 from by decide)),
          (by simpa only [hD.1] using (show 7≤8 from by decide)),
          Or.inl (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩)⟩),
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hQPrev hOther))⟩
    · rcases hSix with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_9 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_3_6 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_3_6 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_3_6 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inr hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun _ => ⟨(by simpa only [hD.1] using (show 7≤7 from by decide)),
          (by simpa only [hD.1] using (show 7≤8 from by decide)),
          Or.inr (Or.inl (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩))⟩),
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hQPrev hOther))⟩
    · rcases hTen with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_4 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_3_10 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_3_10 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_3_10 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inl hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun _ => ⟨(by simpa only [hD.1] using (show 7≤8 from by decide)),
          (by simpa only [hD.1] using (show 8≤8 from by decide)),
          Or.inr (Or.inr (Or.inl (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩)))⟩),
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hQPrev hOther))⟩
    · rcases hFifteen with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_9 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_3_15 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_3_15 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_3_15 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inr hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun _ => ⟨(by simpa only [hD.1] using (show 7≤8 from by decide)),
          (by simpa only [hD.1] using (show 8≤8 from by decide)),
          Or.inr (Or.inr (Or.inr (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩)))⟩),
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hQPrev hOther))⟩
  · rcases hTwelve with ⟨hQPrev,hLQ,hBD,hBU,hBR⟩
    have hQPreviousBack := narrow_previous_twelve (backCarry q N (i-1))
      (backCarry q N i) hQPreviousBounds.2.2.2.1
      (by simpa only [hQPrev] using hQPreviousBounds.2.2.2.2.2.2.2.2)
    have hQMapMode : s i+10*(carry q (i+1)+1)=q i+12+1+backCarry q N i := by
      simpa only [hQPrev,hLQ,hQPreviousBack] using hQMap
    have hQMapSmall := narrow_twelve_map (s i) (q i) (carry q (i+1))
      (backCarry q N i) hQMapMode
    have hQLo : 10*carry q (i+1)≤q i+1 := by
      simpa only [hLQ] using hQI.2.2.2.2.2.1
    have hQCases := narrow_four_q_profiles (s i) (q i) (carry q (i+1))
      (backCarry q N i) (backCarry q N (i+1))
      hQI.2.2.1 hQI.2.2.2.1 hQI.2.2.2.2.1 hQLo
      hQI.2.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.2 hSLocal hResidue hQMapSmall
    rcases hQCases with hOne | hSix | hTen | hFifteen
    · rcases hOne with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_4 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_12_1 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_12_1 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_12_1 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inl hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hOther hQPrev)),
        (fun _ => ⟨(by simpa only [hD.1] using (show 9≤9 from by decide)),
          (by simpa only [hD.1] using (show 9≤11 from by decide)),
          Or.inl (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩)⟩)⟩
    · rcases hSix with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_9 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_12_6 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_12_6 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_12_6 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inr hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hOther hQPrev)),
        (fun _ => ⟨(by simpa only [hD.1] using (show 9≤10 from by decide)),
          (by simpa only [hD.1] using (show 10≤11 from by decide)),
          Or.inr (Or.inl (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩))⟩)⟩
    · rcases hTen with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_4 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_12_10 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_12_10 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_12_10 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inl hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hOther hQPrev)),
        (fun _ => ⟨(by simpa only [hD.1] using (show 9≤10 from by decide)),
          (by simpa only [hD.1] using (show 10≤11 from by decide)),
          Or.inr (Or.inr (Or.inl (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩)))⟩)⟩
    · rcases hFifteen with ⟨hQVal,hQBack,hQLow,hSVal⟩
      have hSV := narrow_sv_9 (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
      have hR := narrow_r_12_15 (r i) (carry r (i+1))
        (backCarry r N (i+1)) hRI.2.2.1 hRI.2.2.2.2.1
        (by simpa only [hLR] using hRI.2.2.2.2.2.1)
        (by simpa only [hLR] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hBR] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQVal,hLR,hBR] using hRMap)
      have hU := narrow_u_12_15 (u i) (carry u (i+1))
        (backCarry u N (i+1)) hUI.2.2.1 hUI.2.2.2.2.1
        (by simpa only [hLU] using hUI.2.2.2.2.2.1)
        (by simpa only [hLU] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hBU] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR.1,hLU,hBU] using hUMap)
      have hD := narrow_d_12_15 (d i) (carry d (i+1))
        (backCarry d N (i+1)) hDI.2.2.1 hDI.2.2.2.2.1
        (by simpa only [hLD] using hDI.2.2.2.2.2.1)
        (by simpa only [hLD] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hBD] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU.1,hLD,hBD] using hDMap)
      exact ⟨hSV.1,Or.inr hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        (fun hOther => False.elim (narrow_distinct_modes (q (i-1)) hOther hQPrev)),
        (fun _ => ⟨(by simpa only [hD.1] using (show 9≤11 from by decide)),
          (by simpa only [hD.1] using (show 11≤11 from by decide)),
          Or.inr (Or.inr (Or.inr (⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩)))⟩)⟩


#print axioms after_twelve_thirteen_guarded_profiles
end P196.Direct196Nongrowth.HighSeventeenReflectedOneZeroOneFuture
