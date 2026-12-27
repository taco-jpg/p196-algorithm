import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. This Foundation-only symbolic supplier joins the SAME future rows with the actual preceding guard arithmetic and current residue exclusions. No new word, orbit or P196 realization is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts

/-!
SOURCE_ONLY_REPAIR222_UNCOMPILED. All seven public statements, imports, options,
queries and the complete imported audit are preserved. The accepted full61
scalar organization is reused for the shared carry/index bridges. Each public
arithmetic tail is moved without logical change into a private theorem over
scalar Nat values and the exact column/balance hypotheses. No public proof calls
omega or unfolds a carry function in an arithmetic solver. This source-only
repair has no native acceptance or measured performance claim. The original
failed1200-second scope remains charged separately.
-/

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

private theorem scalar_high_seventeen_third_future_ports
    (d_x0 d_l0 d_r0 d_l1 d_r1 u_x0 u_l0 u_r0 u_l1 u_r1 r_x0 r_l0 r_r0 r_l1 r_r1 q_xp q_lp q_rp q_x0 q_l0 q_r0 q_l1 q_r1 s_xp s_lp s_rp s_x0 s_l0 s_r0 s_l1 s_r1 v_xp v_lp v_rp v_x0 v_l0 v_r0 v_l1 v_r1 : Nat)
    (hDI : ScalarColumn (d_x0) (d_l0) (d_l1) (d_r0) (d_r1))
    (hUI : ScalarColumn (u_x0) (u_l0) (u_l1) (u_r0) (u_r1))
    (hRI : ScalarColumn (r_x0) (r_l0) (r_l1) (r_r0) (r_r1))
    (hQI : ScalarColumn (q_x0) (q_l0) (q_l1) (q_r0) (q_r1))
    (hSI : ScalarColumn (s_x0) (s_l0) (s_l1) (s_r0) (s_r1))
    (hVI : ScalarColumn (v_x0) (v_l0) (v_l1) (v_r0) (v_r1))
    (hQPrev : ScalarColumn (q_xp) (q_lp) (q_l0) (q_rp) (q_r0))
    (hSPrev : ScalarColumn (s_xp) (s_lp) (s_l0) (s_rp) (s_r0))
    (hVPrev : ScalarColumn (v_xp) (v_lp) (v_l0) (v_rp) (v_r0))
    (hDMap : u_x0+10*(d_l1+d_r0)=2*d_x0+d_l0+d_r1)
    (hUMap : r_x0+10*(u_l1+u_r0)=2*u_x0+u_l0+u_r1)
    (hRMap : q_x0+10*(r_l1+r_r0)=2*r_x0+r_l0+r_r1)
    (hQMap : s_x0+10*(q_l1+q_rp)=q_x0+q_xp+q_l0+q_r0)
    (hSMap : v_x0+10*(s_l1+s_r0)=2*s_x0+s_l0+s_r1)
    (hSPrevMap : v_xp+10*(s_l0+s_rp)=2*s_xp+s_lp+s_r0)
    (hPrev : q_xp=17 ∧ s_xp=16)
    (hDi : d_x0=1)
    (hLow : d_l0=1 ∧ u_l0=0 ∧ r_l0=1 ∧ q_l0=1 ∧
      s_l0=1 ∧ s_lp=1 ∧ v_lp=1)
    (hBack : u_r0=0 ∧ r_r0=0)
    (hGuardPrev : 2*(s_lp+s_r0)+
      (v_lp+v_r0)≤5)
    (hResidue : s_x0%5≠2 ∧ s_x0%5≠3) :
    u_x0=3 ∧ r_x0=7 ∧ q_x0=15 ∧ s_x0=14 ∧ v_x0=9 ∧
    d_r1=0 ∧ u_r1=1 ∧ r_r1=0 ∧
    s_r1=0 ∧ v_r1=0 ∧
    s_r0=1 ∧ v_r0=0 ∧
    d_l1=0 ∧ u_l1=0 ∧ r_l1=0 ∧
    q_l1=1 ∧ s_l1=1 ∧ v_l1=1 := by
  unfold ScalarColumn at hDI hUI hRI hQI hSI hVI hQPrev hSPrev hVPrev
  have hDLowAfter : d_l1=0 := by omega
  have hDBack : d_r0=0 := by omega
  have hUCases : u_x0=3 ∨ u_x0=4 := by omega
  have hULowAfter : u_l1=0 := by omega
  have hRCases : 6≤r_x0 ∧ r_x0≤9 := by omega
  have hQCases : q_x0=9 ∨ (13≤q_x0 ∧ q_x0≤18) := by omega
  have hQBackPrev : q_rp=1 := by omega
  have hQOut : q_l1=1 := by omega
  have hSCases : s_x0=7 ∨ s_x0=8 ∨ (12≤s_x0 ∧ s_x0≤17) := by omega
  have hSBackPrev : s_rp=1 := by omega
  have hVPrevValue : v_xp=13+s_r0 := by omega
  have hVLow : v_l0=1 := by omega
  have hSUpper : s_x0≤14 := by omega
  have hSExact : s_x0=14 := by omega
  have hSBack : s_r0=1 := by omega
  have hVBack : v_r0=0 := by omega
  have hSAfterBack : s_r1=0 := by omega
  have hVExact : v_x0=9 := by omega
  have hQExact : q_x0=15 := by omega
  have hRExact : r_x0=7 := by omega
  have hUExact : u_x0=3 := by omega
  omega

theorem high_seventeen_third_future_ports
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
    (hDi : d i=1)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1 ∧
      carry s i=1 ∧ carry s (i-1)=1 ∧ carry v (i-1)=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hGuardPrev : 2*(carry s (i-1)+backCarry s (N+1) i)+
      (carry v (i-1)+backCarry v (N+1) i)≤5)
    (hResidue : s i%5≠2 ∧ s i%5≠3) :
    u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=14 ∧ v i=9 ∧
    backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    backCarry s (N+1) i=1 ∧ backCarry v (N+1) i=0 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=1 ∧ carry v (i+1)=1 := by
  rcases scalar_future_indices N i hi hRoom with
    ⟨hPrevN, hIN, hIS, hPrevS, hPred⟩
  have hDI := column_constraints d N i hd hIN
  have hUI := column_constraints u N i hu hIN
  have hRI := column_constraints r N i hr hIN
  have hQI := column_constraints q N i hq hIN
  have hSI := column_constraints s (N+1) i hs hIS
  have hVI := column_constraints v (N+1) i hv hIS
  have hQPrev := column_constraints q N (i-1) hq hPrevN
  rw [hPred] at hQPrev
  have hSPrev := column_constraints s (N+1) (i-1) hs hPrevS
  rw [hPred] at hSPrev
  have hVPrev := column_constraints v (N+1) (i-1) hv hPrevS
  rw [hPred] at hVPrev
  have hDMap := nongrowing_balance d N i hd hIN hDNG
  rw [hDU i hIN] at hDMap
  have hUMap := nongrowing_balance u N i hu hIN hUNG
  rw [hUR i hIN] at hUMap
  have hRMap := nongrowing_balance r N i hr hIN hRNG
  rw [hRQ i hIN] at hRMap
  have hQMap := growing_balance q N i hq hi hIN hQG
  rw [hQS i hIN] at hQMap
  have hSMap := nongrowing_balance s (N+1) i hs hIS hSNG
  rw [hSV i hIS] at hSMap
  have hSPrevMap := nongrowing_balance s (N+1) (i-1) hs hPrevS hSNG
  rw [hSV (i-1) hPrevS,hPred] at hSPrevMap
  exact scalar_high_seventeen_third_future_ports
    (d i) (carry d i) (backCarry d N i) (carry d (i+1)) (backCarry d N (i+1)) (u i) (carry u i) (backCarry u N i) (carry u (i+1)) (backCarry u N (i+1)) (r i) (carry r i) (backCarry r N i) (carry r (i+1)) (backCarry r N (i+1)) (q (i-1)) (carry q (i-1)) (backCarry q N (i-1)) (q i) (carry q i) (backCarry q N i) (carry q (i+1)) (backCarry q N (i+1)) (s (i-1)) (carry s (i-1)) (backCarry s (N+1) (i-1)) (s i) (carry s i) (backCarry s (N+1) i) (carry s (i+1)) (backCarry s (N+1) (i+1)) (v (i-1)) (carry v (i-1)) (backCarry v (N+1) (i-1)) (v i) (carry v i) (backCarry v (N+1) i) (carry v (i+1)) (backCarry v (N+1) (i+1))
    hDI hUI hRI hQI hSI hVI hQPrev hSPrev hVPrev hDMap hUMap hRMap hQMap hSMap hSPrevMap hPrev hDi hLow hBack hGuardPrev hResidue

#print axioms high_seventeen_third_future_ports
private theorem scalar_two_nongrowing_zero_high_zero_bounds
    (d_x0 d_l0 d_r0 d_l1 d_r1 u_x0 u_l0 u_r0 u_l1 u_r1 r_x0 r_l0 r_r0 r_l1 r_r1 : Nat)
    (hDI : ScalarColumn (d_x0) (d_l0) (d_l1) (d_r0) (d_r1))
    (hUI : ScalarColumn (u_x0) (u_l0) (u_l1) (u_r0) (u_r1))
    (hRI : ScalarColumn (r_x0) (r_l0) (r_l1) (r_r0) (r_r1))
    (hDMap : u_x0+10*(d_l1+d_r0)=2*d_x0+d_l0+d_r1)
    (hUMap : r_x0+10*(u_l1+u_r0)=2*u_x0+u_l0+u_r1)
    (hLow : d_l0=0 ∧ u_l0=0)
    (hBack : d_r0=0 ∧ u_r0=1 ∧ r_r0=0) :
    4≤d_x0 ∧ d_x0≤7 ∧ 9≤u_x0 ∧ u_x0≤14 ∧
    (d_x0=4 → u_x0=9 ∧ r_x0=9 ∧
      d_r1=1 ∧ u_r1=1 ∧ r_r1=0) ∧
    (d_x0=7 → u_x0=14 ∧ d_r1=0) := by
  unfold ScalarColumn at hDI hUI hRI
  have hDSmall : d_x0≤9 := by omega
  have hDLowAfter : d_l1=0 := by omega
  have hUHigh : 9≤u_x0 := by omega
  have hRSmall : r_x0≤9 := by omega
  have hUBound : u_x0≤14 := by omega
  have hDBounds : 4≤d_x0 ∧ d_x0≤7 := by omega
  omega

theorem two_nongrowing_zero_high_zero_bounds
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=0 ∧ carry u i=0)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0) :
    4≤d i ∧ d i≤7 ∧ 9≤u i ∧ u i≤14 ∧
    (d i=4 → u i=9 ∧ r i=9 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∧
    (d i=7 → u i=14 ∧ backCarry d N (i+1)=0) := by
  have hDI := column_constraints d N i hd hi
  have hUI := column_constraints u N i hu hi
  have hRI := column_constraints r N i hr hi
  have hDMap := nongrowing_balance d N i hd hi hDNG
  rw [hDU] at hDMap
  have hUMap := nongrowing_balance u N i hu hi hUNG
  rw [hUR] at hUMap
  exact scalar_two_nongrowing_zero_high_zero_bounds
    (d i) (carry d i) (backCarry d N i) (carry d (i+1)) (backCarry d N (i+1)) (u i) (carry u i) (backCarry u N i) (carry u (i+1)) (backCarry u N (i+1)) (r i) (carry r i) (backCarry r N i) (carry r (i+1)) (backCarry r N (i+1))
    hDI hUI hRI hDMap hUMap hLow hBack

#print axioms two_nongrowing_zero_high_zero_bounds

private theorem scalar_three_growing_one_nine_next_corridor
    (d_x1 f_x0 f_l0 f_r0 f_x1 f_l1 f_r1 f_l2 f_r2 a_x0 a_l0 a_r0 a_x1 a_l1 a_r1 a_l2 a_r2 e_x0 e_l0 e_r0 e_x1 e_l1 e_r1 e_l2 e_r2 : Nat)
    (hFI : ScalarColumn (f_x0) (f_l0) (f_l1) (f_r0) (f_r1))
    (hFNext : ScalarColumn (f_x1) (f_l1) (f_l2) (f_r1) (f_r2))
    (hAI : ScalarColumn (a_x0) (a_l0) (a_l1) (a_r0) (a_r1))
    (hANext : ScalarColumn (a_x1) (a_l1) (a_l2) (a_r1) (a_r2))
    (hEI : ScalarColumn (e_x0) (e_l0) (e_l1) (e_r0) (e_r1))
    (hENext : ScalarColumn (e_x1) (e_l1) (e_l2) (e_r1) (e_r2))
    (hFMap : a_x1+10*(f_l2+f_r0)=f_x1+f_x0+f_l1+f_r1)
    (hAMap : e_x1+10*(a_l2+a_r0)=a_x1+a_x0+a_l1+a_r1)
    (hEMap : d_x1+10*(e_l2+e_r0)=e_x1+e_x0+e_l1+e_r1)
    (hCurrent : (f_x0=1 ∧ a_x0=10 ∧ e_x0=0 ∧ f_r0=0 ∧ a_r0=1) ∨
      (f_x0=9 ∧ a_x0=9 ∧ e_x0=0 ∧ f_r0=1 ∧ a_r0=0))
    (hNextLow : f_l1=0 ∧ a_l1=1 ∧ e_l1=0)
    (hDBounds : 4≤d_x1 ∧ d_x1≤7) :
    3≤a_x1 ∧ a_x1≤6 ∧ a_x1+1=d_x1 ∧
    a_r1=0 ∧ a_l2=0 ∧
    f_l2=f_r1 ∧
    (f_x0=1 →
      ((2≤f_x1 ∧ f_x1≤5) ∨ (11≤f_x1 ∧ f_x1≤14)) ∧
      f_x1+2=d_x1+9*f_r1 ∧
      e_x1=d_x1 ∧ e_r1=0 ∧ e_l2=0) ∧
    (f_x0=9 →
      13≤f_x1 ∧ f_x1≤16 ∧ f_x1=d_x1+9 ∧
      e_x1=d_x1+9 ∧ f_r1=1 ∧
      e_r1=1 ∧ e_l2=1) := by
  unfold ScalarColumn at hFI hFNext hAI hANext hEI hENext
  have hEZero : e_x0=0 := by omega
  have hEBack : e_r0=0 := by omega
  have hABounds : 3≤a_x1 ∧ a_x1≤6 := by
    rcases hCurrent with hOne | hNine <;> omega
  have hAAfterLow : a_l2=0 := by omega
  have hABack : a_r1=0 := by omega
  have hAD : a_x1+1=d_x1 := by
    rcases hCurrent with hOne | hNine <;> omega
  rcases hCurrent with hOne | hNine <;> omega

theorem three_growing_one_nine_next_corridor
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=1 ∧ a i=10 ∧ e i=0 ∧ backCarry f L i=0 ∧ backCarry a (L+1) i=1) ∨
      (f i=9 ∧ a i=9 ∧ e i=0 ∧ backCarry f L i=1 ∧ backCarry a (L+1) i=0))
    (hNextLow : carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=0)
    (hDBounds : 4≤d (i+1) ∧ d (i+1)≤7) :
    3≤a (i+1) ∧ a (i+1)≤6 ∧ a (i+1)+1=d (i+1) ∧
    backCarry a (L+1) (i+1)=0 ∧ carry a (i+2)=0 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    (f i=1 →
      ((2≤f (i+1) ∧ f (i+1)≤5) ∨ (11≤f (i+1) ∧ f (i+1)≤14)) ∧
      f (i+1)+2=d (i+1)+9*backCarry f L (i+1) ∧
      e (i+1)=d (i+1) ∧ backCarry e (L+2) (i+1)=0 ∧ carry e (i+2)=0) ∧
    (f i=9 →
      13≤f (i+1) ∧ f (i+1)≤16 ∧ f (i+1)=d (i+1)+9 ∧
      e (i+1)=d (i+1)+9 ∧ backCarry f L (i+1)=1 ∧
      backCarry e (L+2) (i+1)=1 ∧ carry e (i+2)=1) := by
  rcases scalar_corridor_indices L i hRoom with
    ⟨hIL, hNextL, hIA, hNextA, hIE, hNextE, hNextPos, hPred⟩
  have hFI := column_constraints f L i hf hIL
  have hFNext := column_constraints f L (i+1) hf hNextL
  change f (i+1)≤18 ∧ carry f (i+1)≤1 ∧ carry f (i+2)≤1 ∧
    backCarry f L (i+1)≤1 ∧ backCarry f L (i+2)≤1 ∧
    10*carry f (i+2)≤f (i+1)+carry f (i+1) ∧
    f (i+1)+carry f (i+1)≤10*carry f (i+2)+9 ∧
    10*backCarry f L (i+1)≤f (i+1)+backCarry f L (i+2) ∧
    f (i+1)+backCarry f L (i+2)≤10*backCarry f L (i+1)+9 at hFNext
  have hAI := column_constraints a (L+1) i ha hIA
  have hANext := column_constraints a (L+1) (i+1) ha hNextA
  change a (i+1)≤18 ∧ carry a (i+1)≤1 ∧ carry a (i+2)≤1 ∧
    backCarry a (L+1) (i+1)≤1 ∧ backCarry a (L+1) (i+2)≤1 ∧
    10*carry a (i+2)≤a (i+1)+carry a (i+1) ∧
    a (i+1)+carry a (i+1)≤10*carry a (i+2)+9 ∧
    10*backCarry a (L+1) (i+1)≤a (i+1)+backCarry a (L+1) (i+2) ∧
    a (i+1)+backCarry a (L+1) (i+2)≤10*backCarry a (L+1) (i+1)+9 at hANext
  have hEI := column_constraints e (L+2) i he hIE
  have hENext := column_constraints e (L+2) (i+1) he hNextE
  change e (i+1)≤18 ∧ carry e (i+1)≤1 ∧ carry e (i+2)≤1 ∧
    backCarry e (L+2) (i+1)≤1 ∧ backCarry e (L+2) (i+2)≤1 ∧
    10*carry e (i+2)≤e (i+1)+carry e (i+1) ∧
    e (i+1)+carry e (i+1)≤10*carry e (i+2)+9 ∧
    10*backCarry e (L+2) (i+1)≤e (i+1)+backCarry e (L+2) (i+2) ∧
    e (i+1)+backCarry e (L+2) (i+2)≤10*backCarry e (L+2) (i+1)+9 at hENext
  have hFMap := growing_balance f L (i+1) hf hNextPos hNextL hFG
  rw [hFA,hPred] at hFMap
  change a (i+1)+10*(carry f (i+2)+backCarry f L i)=
    f (i+1)+f i+carry f (i+1)+backCarry f L (i+1) at hFMap
  have hAMap := growing_balance a (L+1) (i+1) ha hNextPos hNextA hAG
  rw [hAE,hPred] at hAMap
  change e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=
    a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1) at hAMap
  have hEMap := growing_balance e (L+2) (i+1) he hNextPos hNextE hEG
  rw [hED,hPred] at hEMap
  change d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=
    e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1) at hEMap
  exact scalar_three_growing_one_nine_next_corridor
    (d (i+1)) (f i) (carry f i) (backCarry f L i) (f (i+1)) (carry f (i+1)) (backCarry f L (i+1)) (carry f (i+2)) (backCarry f L (i+2)) (a i) (carry a i) (backCarry a (L+1) i) (a (i+1)) (carry a (i+1)) (backCarry a (L+1) (i+1)) (carry a (i+2)) (backCarry a (L+1) (i+2)) (e i) (carry e i) (backCarry e (L+2) i) (e (i+1)) (carry e (i+1)) (backCarry e (L+2) (i+1)) (carry e (i+2)) (backCarry e (L+2) (i+2))
    hFI hFNext hAI hANext hEI hENext hFMap hAMap hEMap hCurrent hNextLow hDBounds

#print axioms three_growing_one_nine_next_corridor

private theorem scalar_third_future_nine_return
    (d_x0 d_l0 d_r0 d_l1 d_r1 u_x0 u_l0 u_r0 u_l1 u_r1 r_x0 r_l0 r_r0 r_l1 r_r1 q_xp q_lp q_rp q_x0 q_l0 q_r0 q_l1 q_r1 s_x0 s_l0 s_r0 s_l1 s_r1 v_x0 v_l0 v_r0 v_l1 v_r1 : Nat)
    (hDI : ScalarColumn (d_x0) (d_l0) (d_l1) (d_r0) (d_r1))
    (hUI : ScalarColumn (u_x0) (u_l0) (u_l1) (u_r0) (u_r1))
    (hRI : ScalarColumn (r_x0) (r_l0) (r_l1) (r_r0) (r_r1))
    (hQI : ScalarColumn (q_x0) (q_l0) (q_l1) (q_r0) (q_r1))
    (hSI : ScalarColumn (s_x0) (s_l0) (s_l1) (s_r0) (s_r1))
    (hVI : ScalarColumn (v_x0) (v_l0) (v_l1) (v_r0) (v_r1))
    (hQPreviousBounds : ScalarColumn (q_xp) (q_lp) (q_l0) (q_rp) (q_r0))
    (hDMap : u_x0+10*(d_l1+d_r0)=2*d_x0+d_l0+d_r1)
    (hUMap : r_x0+10*(u_l1+u_r0)=2*u_x0+u_l0+u_r1)
    (hRMap : q_x0+10*(r_l1+r_r0)=2*r_x0+r_l0+r_r1)
    (hQMap : s_x0+10*(q_l1+q_rp)=q_x0+q_xp+q_l0+q_r0)
    (hSMap : v_x0+10*(s_l1+s_r0)=2*s_x0+s_l0+s_r1)
    (hQPrev : q_xp=15)
    (hLow : d_l0=0 ∧ u_l0=0 ∧ r_l0=0 ∧
      q_l0=1 ∧ s_l0=1 ∧ v_l0=1)
    (hBack : d_r0=0 ∧ u_r0=1 ∧ r_r0=0 ∧
      s_r0=0 ∧ v_r0=0)
    (hBounds : 4≤d_x0 ∧ d_x0≤7 ∧ 9≤u_x0 ∧ u_x0≤14 ∧
    (d_x0=4 → u_x0=9 ∧ r_x0=9 ∧
      d_r1=1 ∧ u_r1=1 ∧ r_r1=0) ∧
    (d_x0=7 → u_x0=14 ∧ d_r1=0)) :
    s_x0=9 ∧ v_x0=9 ∧
    s_r1=0 ∧ v_r1=0 ∧
    d_l1=0 ∧ u_l1=1 ∧ r_l1=0 ∧
    s_l1=1 ∧ v_l1=1 ∧
    ((d_x0=5 ∧ u_x0=10 ∧ r_x0=1 ∧ q_x0=3 ∧
      d_r1=0 ∧ u_r1=1 ∧ r_r1=1 ∧
      q_r0=0 ∧ q_l1=0) ∨
     (d_x0=6 ∧ u_x0=13 ∧ r_x0=6 ∧ q_x0=12 ∧
      d_r1=1 ∧ u_r1=0 ∧ r_r1=0 ∧
      q_r0=1 ∧ q_l1=1)) := by
  unfold ScalarColumn at hDI hUI hRI hQI hSI hVI hQPreviousBounds
  have hSLocal : s_x0≤4 ∨ s_x0=9 := by omega
  have hQPreviousBack : q_rp=1 := by omega
  have hSLower : 5≤s_x0 := by omega
  have hSExact : s_x0=9 := by omega
  have hSAfterBack : s_r1=0 := by omega
  have hVExact : v_x0=9 := by omega
  have hVAfterBack : v_r1=0 := by omega
  have hQCases : q_x0=3 ∨ q_x0=12 := by omega
  rcases hQCases with hThree | hTwelve <;> omega

theorem third_future_nine_return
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
    (hQPrev : q (i-1)=15)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=0 ∧
      carry q i=1 ∧ carry s i=1 ∧ carry v i=1)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0) :
    s i=9 ∧ v i=9 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    carry s (i+1)=1 ∧ carry v (i+1)=1 ∧
    ((d i=5 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧
      backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧
      backCarry q N i=0 ∧ carry q (i+1)=0) ∨
     (d i=6 ∧ u i=13 ∧ r i=6 ∧ q i=12 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧
      backCarry q N i=1 ∧ carry q (i+1)=1)) := by
  rcases scalar_future_indices N i hi hRoom with
    ⟨hPrevN, hIN, hIS, hPrevS, hPred⟩
  have hBounds := two_nongrowing_zero_high_zero_bounds
    d u r N i hd hu hr hIN hDNG hUNG
    (hDU i hIN) (hUR i hIN) ⟨hLow.1, hLow.2.1⟩ ⟨hBack.1, hBack.2.1, hBack.2.2.1⟩
  have hDI := column_constraints d N i hd hIN
  have hUI := column_constraints u N i hu hIN
  have hRI := column_constraints r N i hr hIN
  have hQI := column_constraints q N i hq hIN
  have hSI := column_constraints s (N+1) i hs hIS
  have hVI := column_constraints v (N+1) i hv hIS
  have hQPreviousBounds := column_constraints q N (i-1) hq hPrevN
  rw [hPred] at hQPreviousBounds
  have hDMap := nongrowing_balance d N i hd hIN hDNG
  rw [hDU i hIN] at hDMap
  have hUMap := nongrowing_balance u N i hu hIN hUNG
  rw [hUR i hIN] at hUMap
  have hRMap := nongrowing_balance r N i hr hIN hRNG
  rw [hRQ i hIN] at hRMap
  have hQMap := growing_balance q N i hq hi hIN hQG
  rw [hQS i hIN] at hQMap
  have hSMap := nongrowing_balance s (N+1) i hs hIS hSNG
  rw [hSV i hIS] at hSMap
  exact scalar_third_future_nine_return
    (d i) (carry d i) (backCarry d N i) (carry d (i+1)) (backCarry d N (i+1)) (u i) (carry u i) (backCarry u N i) (carry u (i+1)) (backCarry u N (i+1)) (r i) (carry r i) (backCarry r N i) (carry r (i+1)) (backCarry r N (i+1)) (q (i-1)) (carry q (i-1)) (backCarry q N (i-1)) (q i) (carry q i) (backCarry q N i) (carry q (i+1)) (backCarry q N (i+1)) (s i) (carry s i) (backCarry s (N+1) i) (carry s (i+1)) (backCarry s (N+1) (i+1)) (v i) (carry v i) (backCarry v (N+1) i) (carry v (i+1)) (backCarry v (N+1) (i+1))
    hDI hUI hRI hQI hSI hVI hQPreviousBounds hDMap hUMap hRMap hQMap hSMap hQPrev hLow hBack hBounds

#print axioms third_future_nine_return

private theorem scalar_third_future_after_nine_profiles
    (d_x0 d_l0 d_r0 d_l1 d_r1 u_x0 u_l0 u_r0 u_l1 u_r1 r_x0 r_l0 r_r0 r_l1 r_r1 q_xp q_lp q_rp q_x0 q_l0 q_r0 q_l1 q_r1 s_x0 s_l0 s_r0 s_l1 s_r1 v_x0 v_l0 v_r0 v_l1 v_r1 : Nat)
    (hDI : ScalarColumn (d_x0) (d_l0) (d_l1) (d_r0) (d_r1))
    (hUI : ScalarColumn (u_x0) (u_l0) (u_l1) (u_r0) (u_r1))
    (hRI : ScalarColumn (r_x0) (r_l0) (r_l1) (r_r0) (r_r1))
    (hQI : ScalarColumn (q_x0) (q_l0) (q_l1) (q_r0) (q_r1))
    (hSI : ScalarColumn (s_x0) (s_l0) (s_l1) (s_r0) (s_r1))
    (hVI : ScalarColumn (v_x0) (v_l0) (v_l1) (v_r0) (v_r1))
    (hQPreviousBounds : ScalarColumn (q_xp) (q_lp) (q_l0) (q_rp) (q_r0))
    (hDMap : u_x0+10*(d_l1+d_r0)=2*d_x0+d_l0+d_r1)
    (hUMap : r_x0+10*(u_l1+u_r0)=2*u_x0+u_l0+u_r1)
    (hRMap : q_x0+10*(r_l1+r_r0)=2*r_x0+r_l0+r_r1)
    (hQMap : s_x0+10*(q_l1+q_rp)=q_x0+q_xp+q_l0+q_r0)
    (hSMap : v_x0+10*(s_l1+s_r0)=2*s_x0+s_l0+s_r1)
    (hLow : d_l0=0 ∧ u_l0=1 ∧ r_l0=0 ∧
      s_l0=1 ∧ v_l0=1)
    (hBack : s_r0=0 ∧ v_r0=0)
    (hMode : (q_xp=3 ∧ q_l0=0 ∧ d_r0=0 ∧
        u_r0=1 ∧ r_r0=1) ∨
      (q_xp=12 ∧ q_l0=1 ∧ d_r0=1 ∧
        u_r0=0 ∧ r_r0=0))
    (hResidue : s_x0%5≠2 ∧ s_x0%5≠3) :
    v_x0=9 ∧ (s_x0=4 ∨ s_x0=9) ∧
    s_r1=0 ∧ v_r1=0 ∧
    v_l1=1 ∧
    (q_xp=3 → 7≤d_x0 ∧ d_x0≤9 ∧
      ((d_x0=7 ∧ u_x0=14 ∧ r_x0=10 ∧ q_x0=1 ∧ s_x0=4 ∧ d_r1=0 ∧ u_r1=1 ∧ r_r1=1 ∧ q_r0=0 ∧ d_l1=0 ∧ u_l1=1 ∧ r_l1=1 ∧ q_l1=0 ∧ s_l1=0) ∨
       (d_x0=8 ∧ u_x0=16 ∧ r_x0=13 ∧ q_x0=6 ∧ s_x0=9 ∧ d_r1=0 ∧ u_r1=0 ∧ r_r1=0 ∧ q_r0=0 ∧ d_l1=0 ∧ u_l1=1 ∧ r_l1=1 ∧ q_l1=0 ∧ s_l1=1) ∨
       (d_x0=8 ∧ u_x0=17 ∧ r_x0=15 ∧ q_x0=10 ∧ s_x0=4 ∧ d_r1=1 ∧ u_r1=0 ∧ r_r1=0 ∧ q_r0=1 ∧ d_l1=0 ∧ u_l1=1 ∧ r_l1=1 ∧ q_l1=1 ∧ s_l1=0) ∨
       (d_x0=9 ∧ u_x0=18 ∧ r_x0=17 ∧ q_x0=15 ∧ s_x0=9 ∧ d_r1=0 ∧ u_r1=0 ∧ r_r1=1 ∧ q_r0=1 ∧ d_l1=0 ∧ u_l1=1 ∧ r_l1=1 ∧ q_l1=1 ∧ s_l1=1))) ∧
    (q_xp=12 → 10≤d_x0 ∧ d_x0≤11 ∧
      ((d_x0=10 ∧ u_x0=1 ∧ r_x0=3 ∧ q_x0=6 ∧ s_x0=9 ∧ d_r1=1 ∧ u_r1=0 ∧ r_r1=0 ∧ q_r0=0 ∧ d_l1=1 ∧ u_l1=0 ∧ r_l1=0 ∧ q_l1=0 ∧ s_l1=1) ∨
       (d_x0=11 ∧ u_x0=2 ∧ r_x0=5 ∧ q_x0=10 ∧ s_x0=4 ∧ d_r1=0 ∧ u_r1=0 ∧ r_r1=0 ∧ q_r0=1 ∧ d_l1=1 ∧ u_l1=0 ∧ r_l1=0 ∧ q_l1=1 ∧ s_l1=0) ∨
       (d_x0=11 ∧ u_x0=3 ∧ r_x0=7 ∧ q_x0=15 ∧ s_x0=9 ∧ d_r1=1 ∧ u_r1=0 ∧ r_r1=1 ∧ q_r0=1 ∧ d_l1=1 ∧ u_l1=0 ∧ r_l1=0 ∧ q_l1=1 ∧ s_l1=1))) := by
  unfold ScalarColumn at hDI hUI hRI hQI hSI hVI hQPreviousBounds
  have hSLocal : s_x0≤4 ∨ s_x0=9 := by omega
  rcases hMode with hThree | hTwelve
  · have hQPreviousBack : q_rp=0 := by omega
    have hSCases : s_x0=4 ∨ s_x0=9 := by omega
    have hQCases : q_x0=1 ∨ q_x0=6 ∨ q_x0=10 ∨ q_x0=15 := by omega
    rcases hQCases with hOne | hSix | hTen | hFifteen <;> omega
  · have hQPreviousBack : q_rp=1 := by omega
    have hSCases : s_x0=4 ∨ s_x0=9 := by omega
    have hQCases : q_x0=6 ∨ q_x0=10 ∨ q_x0=15 := by omega
    rcases hQCases with hSix | hTen | hFifteen <;> omega

theorem third_future_after_nine_profiles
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
    (hLow : carry d i=0 ∧ carry u i=1 ∧ carry r i=0 ∧
      carry s i=1 ∧ carry v i=1)
    (hBack : backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0)
    (hMode :
      (q (i-1)=3 ∧ carry q i=0 ∧ backCarry d N i=0 ∧
        backCarry u N i=1 ∧ backCarry r N i=1) ∨
      (q (i-1)=12 ∧ carry q i=1 ∧ backCarry d N i=1 ∧
        backCarry u N i=0 ∧ backCarry r N i=0))
    (hResidue : s i%5≠2 ∧ s i%5≠3) :
    v i=9 ∧ (s i=4 ∨ s i=9) ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry v (i+1)=1 ∧
    (q (i-1)=3 → 7≤d i ∧ d i≤9 ∧
      ((d i=7 ∧ u i=14 ∧ r i=10 ∧ q i=1 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=0) ∨
       (d i=8 ∧ u i=16 ∧ r i=13 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=8 ∧ u i=17 ∧ r i=15 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=9 ∧ u i=18 ∧ r i=17 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) ∧
    (q (i-1)=12 → 10≤d i ∧ d i≤11 ∧
      ((d i=10 ∧ u i=1 ∧ r i=3 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=11 ∧ u i=2 ∧ r i=5 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=11 ∧ u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) := by
  rcases scalar_future_indices N i hi hRoom with
    ⟨hPrevN, hIN, hIS, hPrevS, hPred⟩
  have hDI := column_constraints d N i hd hIN
  have hUI := column_constraints u N i hu hIN
  have hRI := column_constraints r N i hr hIN
  have hQI := column_constraints q N i hq hIN
  have hSI := column_constraints s (N+1) i hs hIS
  have hVI := column_constraints v (N+1) i hv hIS
  have hQPreviousBounds := column_constraints q N (i-1) hq hPrevN
  rw [hPred] at hQPreviousBounds
  have hDMap := nongrowing_balance d N i hd hIN hDNG
  rw [hDU i hIN] at hDMap
  have hUMap := nongrowing_balance u N i hu hIN hUNG
  rw [hUR i hIN] at hUMap
  have hRMap := nongrowing_balance r N i hr hIN hRNG
  rw [hRQ i hIN] at hRMap
  have hQMap := growing_balance q N i hq hi hIN hQG
  rw [hQS i hIN] at hQMap
  have hSMap := nongrowing_balance s (N+1) i hs hIS hSNG
  rw [hSV i hIS] at hSMap
  exact scalar_third_future_after_nine_profiles
    (d i) (carry d i) (backCarry d N i) (carry d (i+1)) (backCarry d N (i+1)) (u i) (carry u i) (backCarry u N i) (carry u (i+1)) (backCarry u N (i+1)) (r i) (carry r i) (backCarry r N i) (carry r (i+1)) (backCarry r N (i+1)) (q (i-1)) (carry q (i-1)) (backCarry q N (i-1)) (q i) (carry q i) (backCarry q N i) (carry q (i+1)) (backCarry q N (i+1)) (s i) (carry s i) (backCarry s (N+1) i) (carry s (i+1)) (backCarry s (N+1) (i+1)) (v i) (carry v i) (backCarry v (N+1) i) (carry v (i+1)) (backCarry v (N+1) (i+1))
    hDI hUI hRI hQI hSI hVI hQPreviousBounds hDMap hUMap hRMap hQMap hSMap hLow hBack hMode hResidue

#print axioms third_future_after_nine_profiles

private theorem scalar_three_growing_fourteen_fifteen_next_corridor
    (d_x1 f_x0 f_l0 f_r0 f_x1 f_l1 f_r1 f_l2 f_r2 a_x0 a_l0 a_r0 a_x1 a_l1 a_r1 a_l2 a_r2 e_x0 e_l0 e_r0 e_x1 e_l1 e_r1 e_l2 e_r2 : Nat)
    (hFI : ScalarColumn (f_x0) (f_l0) (f_l1) (f_r0) (f_r1))
    (hFNext : ScalarColumn (f_x1) (f_l1) (f_l2) (f_r1) (f_r2))
    (hAI : ScalarColumn (a_x0) (a_l0) (a_l1) (a_r0) (a_r1))
    (hANext : ScalarColumn (a_x1) (a_l1) (a_l2) (a_r1) (a_r2))
    (hEI : ScalarColumn (e_x0) (e_l0) (e_l1) (e_r0) (e_r1))
    (hENext : ScalarColumn (e_x1) (e_l1) (e_l2) (e_r1) (e_r2))
    (hFMap : a_x1+10*(f_l2+f_r0)=f_x1+f_x0+f_l1+f_r1)
    (hAMap : e_x1+10*(a_l2+a_r0)=a_x1+a_x0+a_l1+a_r1)
    (hEMap : d_x1+10*(e_l2+e_r0)=e_x1+e_x0+e_l1+e_r1)
    (hCurrent : (f_x0=14 ∧ a_x0=4 ∧ e_x0=14) ∨
      (f_x0=15 ∧ a_x0=5 ∧ e_x0=15))
    (hNextLow : f_l1=1 ∧ a_l1=0 ∧ e_l1=1)
    (hBack : f_r0=1 ∧ a_r0=0 ∧
      e_r0=1)
    (hDBounds : (f_x0=14 → 7≤d_x1 ∧ d_x1≤9) ∧
      (f_x0=15 → 10≤d_x1 ∧ d_x1≤11)) :
    7≤a_x1 ∧ a_x1≤9 ∧ 11≤e_x1 ∧ e_x1≤14 ∧
    a_r1=0 ∧ e_r1=1 ∧
    a_l2=0 ∧ e_l2=1 ∧
    f_l2=f_r1 ∧
    (f_x0=14 →
      (f_x1=2 ∨ f_x1=3 ∨ f_x1=4 ∨
       f_x1=11 ∨ f_x1=12 ∨ f_x1=13) ∧
      a_x1=d_x1 ∧ e_x1=d_x1+4 ∧
      f_x1+5=d_x1+9*f_r1) ∧
    (f_x0=15 →
      (f_x1=2 ∨ f_x1=3 ∨ f_x1=11 ∨ f_x1=12) ∧
      a_x1+2=d_x1 ∧ e_x1=d_x1+3 ∧
      f_x1+8=d_x1+9*f_r1) := by
  unfold ScalarColumn at hFI hFNext hAI hANext hEI hENext
  rcases hCurrent with hFourteen | hFifteen
  · have hBounds := hDBounds.1 hFourteen.1
    have hEBackNext : e_r1=1 := by omega
    have hANextBounds : 7≤a_x1 ∧ a_x1≤9 := by omega
    have hABackNext : a_r1=0 := by omega
    omega
  · have hBounds := hDBounds.2 hFifteen.1
    have hEBackNext : e_r1=1 := by omega
    have hANextBounds : 8≤a_x1 ∧ a_x1≤9 := by omega
    have hABackNext : a_r1=0 := by omega
    omega

theorem three_growing_fourteen_fifteen_next_corridor
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent : (f i=14 ∧ a i=4 ∧ e i=14) ∨
      (f i=15 ∧ a i=5 ∧ e i=15))
    (hNextLow : carry f (i+1)=1 ∧ carry a (i+1)=0 ∧ carry e (i+1)=1)
    (hBack : backCarry f L i=1 ∧ backCarry a (L+1) i=0 ∧
      backCarry e (L+2) i=1)
    (hDBounds : (f i=14 → 7≤d (i+1) ∧ d (i+1)≤9) ∧
      (f i=15 → 10≤d (i+1) ∧ d (i+1)≤11)) :
    7≤a (i+1) ∧ a (i+1)≤9 ∧ 11≤e (i+1) ∧ e (i+1)≤14 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    (f i=14 →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=4 ∨
       f (i+1)=11 ∨ f (i+1)=12 ∨ f (i+1)=13) ∧
      a (i+1)=d (i+1) ∧ e (i+1)=d (i+1)+4 ∧
      f (i+1)+5=d (i+1)+9*backCarry f L (i+1)) ∧
    (f i=15 →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=11 ∨ f (i+1)=12) ∧
      a (i+1)+2=d (i+1) ∧ e (i+1)=d (i+1)+3 ∧
      f (i+1)+8=d (i+1)+9*backCarry f L (i+1)) := by
  rcases scalar_corridor_indices L i hRoom with
    ⟨hIL, hNextL, hIA, hNextA, hIE, hNextE, hNextPos, hPred⟩
  have hFI := column_constraints f L i hf hIL
  have hFNext := column_constraints f L (i+1) hf hNextL
  change f (i+1)≤18 ∧ carry f (i+1)≤1 ∧ carry f (i+2)≤1 ∧
    backCarry f L (i+1)≤1 ∧ backCarry f L (i+2)≤1 ∧
    10*carry f (i+2)≤f (i+1)+carry f (i+1) ∧
    f (i+1)+carry f (i+1)≤10*carry f (i+2)+9 ∧
    10*backCarry f L (i+1)≤f (i+1)+backCarry f L (i+2) ∧
    f (i+1)+backCarry f L (i+2)≤10*backCarry f L (i+1)+9 at hFNext
  have hAI := column_constraints a (L+1) i ha hIA
  have hANext := column_constraints a (L+1) (i+1) ha hNextA
  change a (i+1)≤18 ∧ carry a (i+1)≤1 ∧ carry a (i+2)≤1 ∧
    backCarry a (L+1) (i+1)≤1 ∧ backCarry a (L+1) (i+2)≤1 ∧
    10*carry a (i+2)≤a (i+1)+carry a (i+1) ∧
    a (i+1)+carry a (i+1)≤10*carry a (i+2)+9 ∧
    10*backCarry a (L+1) (i+1)≤a (i+1)+backCarry a (L+1) (i+2) ∧
    a (i+1)+backCarry a (L+1) (i+2)≤10*backCarry a (L+1) (i+1)+9 at hANext
  have hEI := column_constraints e (L+2) i he hIE
  have hENext := column_constraints e (L+2) (i+1) he hNextE
  change e (i+1)≤18 ∧ carry e (i+1)≤1 ∧ carry e (i+2)≤1 ∧
    backCarry e (L+2) (i+1)≤1 ∧ backCarry e (L+2) (i+2)≤1 ∧
    10*carry e (i+2)≤e (i+1)+carry e (i+1) ∧
    e (i+1)+carry e (i+1)≤10*carry e (i+2)+9 ∧
    10*backCarry e (L+2) (i+1)≤e (i+1)+backCarry e (L+2) (i+2) ∧
    e (i+1)+backCarry e (L+2) (i+2)≤10*backCarry e (L+2) (i+1)+9 at hENext
  have hFMap := growing_balance f L (i+1) hf hNextPos hNextL hFG
  rw [hFA,hPred] at hFMap
  change a (i+1)+10*(carry f (i+2)+backCarry f L i)=
    f (i+1)+f i+carry f (i+1)+backCarry f L (i+1) at hFMap
  have hAMap := growing_balance a (L+1) (i+1) ha hNextPos hNextA hAG
  rw [hAE,hPred] at hAMap
  change e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=
    a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1) at hAMap
  have hEMap := growing_balance e (L+2) (i+1) he hNextPos hNextE hEG
  rw [hED,hPred] at hEMap
  change d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=
    e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1) at hEMap
  exact scalar_three_growing_fourteen_fifteen_next_corridor
    (d (i+1)) (f i) (carry f i) (backCarry f L i) (f (i+1)) (carry f (i+1)) (backCarry f L (i+1)) (carry f (i+2)) (backCarry f L (i+2)) (a i) (carry a i) (backCarry a (L+1) i) (a (i+1)) (carry a (i+1)) (backCarry a (L+1) (i+1)) (carry a (i+2)) (backCarry a (L+1) (i+2)) (e i) (carry e i) (backCarry e (L+2) i) (e (i+1)) (carry e (i+1)) (backCarry e (L+2) (i+1)) (carry e (i+2)) (backCarry e (L+2) (i+2))
    hFI hFNext hAI hANext hEI hENext hFMap hAMap hEMap hCurrent hNextLow hBack hDBounds

#print axioms three_growing_fourteen_fifteen_next_corridor

private theorem scalar_three_growing_one_branch_next_corridor
    (d_x1 f_x0 f_l0 f_r0 f_x1 f_l1 f_r1 f_l2 f_r2 a_x0 a_l0 a_r0 a_x1 a_l1 a_r1 a_l2 a_r2 e_x0 e_l0 e_r0 e_x1 e_l1 e_r1 e_l2 e_r2 : Nat)
    (hFI : ScalarColumn (f_x0) (f_l0) (f_l1) (f_r0) (f_r1))
    (hFNext : ScalarColumn (f_x1) (f_l1) (f_l2) (f_r1) (f_r2))
    (hAI : ScalarColumn (a_x0) (a_l0) (a_l1) (a_r0) (a_r1))
    (hANext : ScalarColumn (a_x1) (a_l1) (a_l2) (a_r1) (a_r2))
    (hEI : ScalarColumn (e_x0) (e_l0) (e_l1) (e_r0) (e_r1))
    (hENext : ScalarColumn (e_x1) (e_l1) (e_l2) (e_r1) (e_r2))
    (hFMap : a_x1+10*(f_l2+f_r0)=f_x1+f_x0+f_l1+f_r1)
    (hAMap : e_x1+10*(a_l2+a_r0)=a_x1+a_x0+a_l1+a_r1)
    (hEMap : d_x1+10*(e_l2+e_r0)=e_x1+e_x0+e_l1+e_r1)
    (hCurrent : (f_x0=3 ∧ a_x0=4 ∧ e_x0=5 ∧ f_r0=0) ∨
      (f_x0=4 ∧ a_x0=5 ∧ e_x0=6 ∧ f_r0=0) ∨
      (f_x0=12 ∧ a_x0=4 ∧ e_x0=5 ∧ f_r0=1) ∨
      (f_x0=13 ∧ a_x0=5 ∧ e_x0=6 ∧ f_r0=1))
    (hNextLow : f_l1=f_r0 ∧
      a_l1=0 ∧ e_l1=0)
    (hBack : a_r0=0 ∧ e_r0=0)
    (hDBounds : ((f_x0=3 ∨ f_x0=12) → 7≤d_x1 ∧ d_x1≤9) ∧
      ((f_x0=4 ∨ f_x0=13) → 10≤d_x1 ∧ d_x1≤11)) :
    7≤a_x1 ∧ a_x1≤9 ∧ 11≤e_x1 ∧ e_x1≤14 ∧
    a_r1=0 ∧ e_r1=1 ∧
    a_l2=0 ∧ e_l2=1 ∧
    f_l2=f_r1 ∧
    ((f_x0=3 ∨ f_x0=12) →
      (f_x1=4 ∨ f_x1=5 ∨ f_x1=6 ∨
       f_x1=13 ∨ f_x1=14 ∨ f_x1=15) ∧
      a_x1=d_x1 ∧ e_x1=d_x1+4 ∧
      f_x1+3=d_x1+9*f_r1) ∧
    ((f_x0=4 ∨ f_x0=13) →
      (f_x1=4 ∨ f_x1=5 ∨ f_x1=13 ∨ f_x1=14) ∧
      a_x1+2=d_x1 ∧ e_x1=d_x1+3 ∧
      f_x1+6=d_x1+9*f_r1) := by
  unfold ScalarColumn at hFI hFNext hAI hANext hEI hENext
  rcases hCurrent with hThree | hFour | hTwelve | hThirteen
  · have hBounds := hDBounds.1 (Or.inl hThree.1)
    have hEBackNext : e_r1=1 := by omega
    have hANextBounds : 7≤a_x1 ∧ a_x1≤9 := by omega
    have hABackNext : a_r1=0 := by omega
    omega
  · have hBounds := hDBounds.2 (Or.inl hFour.1)
    have hEBackNext : e_r1=1 := by omega
    have hANextBounds : 8≤a_x1 ∧ a_x1≤9 := by omega
    have hABackNext : a_r1=0 := by omega
    omega
  · have hBounds := hDBounds.1 (Or.inr hTwelve.1)
    have hEBackNext : e_r1=1 := by omega
    have hANextBounds : 7≤a_x1 ∧ a_x1≤9 := by omega
    have hABackNext : a_r1=0 := by omega
    omega
  · have hBounds := hDBounds.2 (Or.inr hThirteen.1)
    have hEBackNext : e_r1=1 := by omega
    have hANextBounds : 8≤a_x1 ∧ a_x1≤9 := by omega
    have hABackNext : a_r1=0 := by omega
    omega

theorem three_growing_one_branch_next_corridor
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=3 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=0) ∨
      (f i=4 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=0) ∨
      (f i=12 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=1) ∨
      (f i=13 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=1))
    (hNextLow : carry f (i+1)=backCarry f L i ∧
      carry a (i+1)=0 ∧ carry e (i+1)=0)
    (hBack : backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=0)
    (hDBounds : ((f i=3 ∨ f i=12) → 7≤d (i+1) ∧ d (i+1)≤9) ∧
      ((f i=4 ∨ f i=13) → 10≤d (i+1) ∧ d (i+1)≤11)) :
    7≤a (i+1) ∧ a (i+1)≤9 ∧ 11≤e (i+1) ∧ e (i+1)≤14 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    ((f i=3 ∨ f i=12) →
      (f (i+1)=4 ∨ f (i+1)=5 ∨ f (i+1)=6 ∨
       f (i+1)=13 ∨ f (i+1)=14 ∨ f (i+1)=15) ∧
      a (i+1)=d (i+1) ∧ e (i+1)=d (i+1)+4 ∧
      f (i+1)+3=d (i+1)+9*backCarry f L (i+1)) ∧
    ((f i=4 ∨ f i=13) →
      (f (i+1)=4 ∨ f (i+1)=5 ∨ f (i+1)=13 ∨ f (i+1)=14) ∧
      a (i+1)+2=d (i+1) ∧ e (i+1)=d (i+1)+3 ∧
      f (i+1)+6=d (i+1)+9*backCarry f L (i+1)) := by
  rcases scalar_corridor_indices L i hRoom with
    ⟨hIL, hNextL, hIA, hNextA, hIE, hNextE, hNextPos, hPred⟩
  have hFI := column_constraints f L i hf hIL
  have hFNext := column_constraints f L (i+1) hf hNextL
  change f (i+1)≤18 ∧ carry f (i+1)≤1 ∧ carry f (i+2)≤1 ∧
    backCarry f L (i+1)≤1 ∧ backCarry f L (i+2)≤1 ∧
    10*carry f (i+2)≤f (i+1)+carry f (i+1) ∧
    f (i+1)+carry f (i+1)≤10*carry f (i+2)+9 ∧
    10*backCarry f L (i+1)≤f (i+1)+backCarry f L (i+2) ∧
    f (i+1)+backCarry f L (i+2)≤10*backCarry f L (i+1)+9 at hFNext
  have hAI := column_constraints a (L+1) i ha hIA
  have hANext := column_constraints a (L+1) (i+1) ha hNextA
  change a (i+1)≤18 ∧ carry a (i+1)≤1 ∧ carry a (i+2)≤1 ∧
    backCarry a (L+1) (i+1)≤1 ∧ backCarry a (L+1) (i+2)≤1 ∧
    10*carry a (i+2)≤a (i+1)+carry a (i+1) ∧
    a (i+1)+carry a (i+1)≤10*carry a (i+2)+9 ∧
    10*backCarry a (L+1) (i+1)≤a (i+1)+backCarry a (L+1) (i+2) ∧
    a (i+1)+backCarry a (L+1) (i+2)≤10*backCarry a (L+1) (i+1)+9 at hANext
  have hEI := column_constraints e (L+2) i he hIE
  have hENext := column_constraints e (L+2) (i+1) he hNextE
  change e (i+1)≤18 ∧ carry e (i+1)≤1 ∧ carry e (i+2)≤1 ∧
    backCarry e (L+2) (i+1)≤1 ∧ backCarry e (L+2) (i+2)≤1 ∧
    10*carry e (i+2)≤e (i+1)+carry e (i+1) ∧
    e (i+1)+carry e (i+1)≤10*carry e (i+2)+9 ∧
    10*backCarry e (L+2) (i+1)≤e (i+1)+backCarry e (L+2) (i+2) ∧
    e (i+1)+backCarry e (L+2) (i+2)≤10*backCarry e (L+2) (i+1)+9 at hENext
  have hFMap := growing_balance f L (i+1) hf hNextPos hNextL hFG
  rw [hFA,hPred] at hFMap
  change a (i+1)+10*(carry f (i+2)+backCarry f L i)=
    f (i+1)+f i+carry f (i+1)+backCarry f L (i+1) at hFMap
  have hAMap := growing_balance a (L+1) (i+1) ha hNextPos hNextA hAG
  rw [hAE,hPred] at hAMap
  change e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=
    a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1) at hAMap
  have hEMap := growing_balance e (L+2) (i+1) he hNextPos hNextE hEG
  rw [hED,hPred] at hEMap
  change d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=
    e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1) at hEMap
  exact scalar_three_growing_one_branch_next_corridor
    (d (i+1)) (f i) (carry f i) (backCarry f L i) (f (i+1)) (carry f (i+1)) (backCarry f L (i+1)) (carry f (i+2)) (backCarry f L (i+2)) (a i) (carry a i) (backCarry a (L+1) i) (a (i+1)) (carry a (i+1)) (backCarry a (L+1) (i+1)) (carry a (i+2)) (backCarry a (L+1) (i+2)) (e i) (carry e i) (backCarry e (L+2) i) (e (i+1)) (carry e (i+1)) (backCarry e (L+2) (i+1)) (carry e (i+2)) (backCarry e (L+2) (i+2))
    hFI hFNext hAI hANext hEI hENext hFMap hAMap hEMap hCurrent hNextLow hBack hDBounds

#print axioms three_growing_one_branch_next_corridor

end P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts
