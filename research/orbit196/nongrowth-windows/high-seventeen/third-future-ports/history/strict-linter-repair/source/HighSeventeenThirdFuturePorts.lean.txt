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

/- SOURCE_ONLY_SMALL_OPAQUE_SCALAR_SUCCESSOR_UNCOMPILED.
All seven wide scalar cores now assemble their conclusions from local opaque
Nat lemmas. Public wrappers, full statements, options and the full165 audit
remain literal. Both earlier failed attempts remain charged; the stalled
declaration is unknown. This construction has no native performance claim. -/

private theorem small_zero_from_bound (c n : Nat)
    (hn : n≤9) (h : 10*c≤n) : c=0 := by
  omega

private theorem small_zero_from_one_bit (c b : Nat)
    (hb : b≤1) (h : 10*c≤1+b) : c=0 := by
  omega

private theorem small_back_one_from_high (x c b : Nat)
    (hx : 10≤x) (hc : c≤1) (h : x+b≤10*c+9) : c=1 := by
  omega

private theorem small_low_one_from_nine (x c : Nat)
    (hx : 9≤x) (hc : c≤1) (h : x+1≤10*c+9) : c=1 := by
  omega

private theorem small_future_u_bounds (u b : Nat)
    (hb : b≤1) (h : u+10*(0+0)=2*1+1+b) :
    3≤u ∧ u≤4 := by
  omega

private theorem small_future_r_bounds (u r b : Nat)
    (hu : 3≤u ∧ u≤4) (hb : b≤1)
    (h : r+10*(0+0)=2*u+0+b) : 6≤r ∧ r≤9 := by
  omega

private theorem small_future_q_cases (r q c b : Nat)
    (hr : 6≤r ∧ r≤9) (hb : b≤1)
    (hLo : 10*c≤r+1) (hHi : r+1≤10*c+9)
    (hBack : r+b≤9)
    (hMap : q+10*(c+0)=2*r+1+b) :
    9≤q ∧ (q=9 ∨ (13≤q ∧ q≤18)) := by
  have hCases : c=0 ∨ c=1 := by omega
  rcases hCases with hZero | hOne
  · have hRUpper : r≤8 := by omega
    exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
  · have hR : r=9 := by omega
    have hB : b=0 := by omega
    have hQ : q=9 := by omega
    exact ⟨by omega, Or.inl hQ⟩

private theorem small_future_s_cases (q s b n : Nat)
    (hq : q=9 ∨ (13≤q ∧ q≤18)) (hb : b≤1)
    (hBack : q+n≤10*b+9)
    (hMap : s+10*(1+1)=q+17+1+b) :
    s=7 ∨ s=8 ∨ (12≤s ∧ s≤17) := by
  rcases hq with hNine | hHigh
  · omega
  · have hB : b=1 := by omega
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private theorem small_future_previous_v (v b : Nat)
    (hb : b≤1) (h : v+10*(1+1)=2*16+1+b) :
    13≤v ∧ v≤14 := by
  omega

private theorem small_future_s_upper (s v sl sb sn vb vn : Nat)
    (hSl : sl≤1) (hSb : sb≤1)
    (hSBack : s+sn≤10*sb+9) (hVBack : v+vn≤10*vb+9)
    (hGuard : 2*(1+sb)+(1+vb)≤5)
    (hMap : v+10*(sl+sb)=2*s+1+sn) : s≤14 := by
  have hCases : sb=0 ∨ sb=1 := by omega
  rcases hCases with hZero | hOne
  · omega
  · have hVB : vb=0 := by omega
    have hV : v≤9 := by omega
    omega

private theorem small_future_s_exact (s : Nat)
    (hCases : s=7 ∨ s=8 ∨ (12≤s ∧ s≤17))
    (hUpper : s≤14) (hResidue : s%5≠2 ∧ s%5≠3) : s=14 := by
  omega

private theorem small_future_v_back_zero (b : Nat)
    (hGuard : 2*(1+1)+(1+b)≤5) : b=0 := by
  omega

private theorem small_future_v_exact (v sBack vBack : Nat)
    (hBack : v+vBack≤10*0+9)
    (hMap : v+10*(1+1)=2*14+1+sBack) :
    v=9 ∧ sBack=0 ∧ vBack=0 := by
  omega

private theorem small_future_q_exact (q b n : Nat)
    (hb : b≤1) (hBack : q+n≤10*b+9)
    (hMap : 14+10*(1+1)=q+17+1+b) : q=15 := by
  omega

private theorem small_future_r_exact (r c b : Nat)
    (hr : r≤9) (hb : b≤1)
    (hMap : 15+10*(c+0)=2*r+1+b) :
    r=7 ∧ c=0 ∧ b=0 := by
  omega

private theorem small_future_u_exact (u b : Nat)
    (hb : b≤1) (hMap : 7+10*(0+0)=2*u+0+b) :
    u=3 ∧ b=1 := by
  omega

private theorem small_future_d_back_zero (b : Nat)
    (hMap : 3+10*(0+0)=2*1+1+b) : b=0 := by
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
  rcases hPrev with ⟨hQPrevExact,hSPrevExact⟩
  rcases hLow with ⟨hDLow,hULow,hRLow,hQLow,hSLow,hSLowPrev,hVLowPrev⟩
  rcases hBack with ⟨hUBack,hRBack⟩
  have hDLowAfter : d_l1=0 :=
    small_zero_from_bound d_l1 2 (by decide)
      (by simpa only [hDi,hDLow] using hDI.2.2.2.2.2.1)
  have hDBack : d_r0=0 :=
    small_zero_from_one_bit d_r0 d_r1 hDI.2.2.2.2.1
      (by simpa only [hDi] using hDI.2.2.2.2.2.2.2.1)
  have hUBounds : 3≤u_x0 ∧ u_x0≤4 :=
    small_future_u_bounds u_x0 d_r1 hDI.2.2.2.2.1
      (by simpa only [hDLowAfter,hDBack,hDi,hDLow] using hDMap)
  have hULowAfter : u_l1=0 :=
    small_zero_from_bound u_l1 u_x0
      (Nat.le_trans hUBounds.2 (by decide : 4≤9))
      (by simpa only [hULow,Nat.add_zero] using hUI.2.2.2.2.2.1)
  have hRBounds : 6≤r_x0 ∧ r_x0≤9 :=
    small_future_r_bounds u_x0 r_x0 u_r1 hUBounds hUI.2.2.2.2.1
      (by simpa only [hULowAfter,hUBack,hULow] using hUMap)
  have hQCases : 9≤q_x0 ∧ (q_x0=9 ∨ (13≤q_x0 ∧ q_x0≤18)) :=
    small_future_q_cases r_x0 q_x0 r_l1 r_r1 hRBounds hRI.2.2.2.2.1
      (by simpa only [hRLow] using hRI.2.2.2.2.2.1)
      (by simpa only [hRLow] using hRI.2.2.2.2.2.2.1)
      (by simpa only [hRBack,Nat.mul_zero,Nat.zero_add] using hRI.2.2.2.2.2.2.2.2)
      (by simpa only [hRBack,hRLow] using hRMap)
  have hQOut : q_l1=1 :=
    small_low_one_from_nine q_x0 q_l1 hQCases.1 hQI.2.2.1
      (by simpa only [hQLow] using hQI.2.2.2.2.2.2.1)
  have hQBackPrev : q_rp=1 :=
    small_back_one_from_high 17 q_rp q_r0 (by decide) hQPrev.2.2.2.1
      (by simpa only [hQPrevExact] using hQPrev.2.2.2.2.2.2.2.2)
  have hSCases : s_x0=7 ∨ s_x0=8 ∨ (12≤s_x0 ∧ s_x0≤17) :=
    small_future_s_cases q_x0 s_x0 q_r0 q_r1 hQCases.2 hQI.2.2.2.1
      hQI.2.2.2.2.2.2.2.2
      (by simpa only [hQOut,hQBackPrev,hQPrevExact,hQLow] using hQMap)
  have hSBackPrev : s_rp=1 :=
    small_back_one_from_high 16 s_rp s_r0 (by decide) hSPrev.2.2.2.1
      (by simpa only [hSPrevExact] using hSPrev.2.2.2.2.2.2.2.2)
  have hVPrevBounds : 13≤v_xp ∧ v_xp≤14 :=
    small_future_previous_v v_xp s_r0 hSI.2.2.2.1
      (by simpa only [hSLow,hSBackPrev,hSPrevExact,hSLowPrev] using hSPrevMap)
  have hVLow : v_l0=1 :=
    small_low_one_from_nine v_xp v_l0
      (Nat.le_trans (by decide : 9≤13) hVPrevBounds.1) hVI.2.1
      (by simpa only [hVLowPrev] using hVPrev.2.2.2.2.2.2.1)
  have hSUpper : s_x0≤14 :=
    small_future_s_upper s_x0 v_x0 s_l1 s_r0 s_r1 v_r0 v_r1
      hSI.2.2.1 hSI.2.2.2.1 hSI.2.2.2.2.2.2.2.2 hVI.2.2.2.2.2.2.2.2
      (by simpa only [hSLowPrev,hVLowPrev] using hGuardPrev)
      (by simpa only [hSLow] using hSMap)
  have hSExact : s_x0=14 :=
    small_future_s_exact s_x0 hSCases hSUpper hResidue
  have hSBack : s_r0=1 :=
    small_back_one_from_high 14 s_r0 s_r1 (by decide) hSI.2.2.2.1
      (by simpa only [hSExact] using hSI.2.2.2.2.2.2.2.2)
  have hVBack : v_r0=0 :=
    small_future_v_back_zero v_r0
      (by simpa only [hSLowPrev,hVLowPrev,hSBack] using hGuardPrev)
  have hSLowAfter : s_l1=1 :=
    small_low_one_from_nine 14 s_l1 (by decide) hSI.2.2.1
      (by simpa only [hSExact,hSLow] using hSI.2.2.2.2.2.2.1)
  rcases small_future_v_exact v_x0 s_r1 v_r1
      (by simpa only [hVBack] using hVI.2.2.2.2.2.2.2.2)
      (by simpa only [hSLowAfter,hSBack,hSExact,hSLow] using hSMap) with
    ⟨hVExact,hSAfterBack,hVAfterBack⟩
  have hQExact : q_x0=15 :=
    small_future_q_exact q_x0 q_r0 q_r1 hQI.2.2.2.1 hQI.2.2.2.2.2.2.2.2
      (by simpa only [hSExact,hQOut,hQBackPrev,hQPrevExact,hQLow] using hQMap)
  rcases small_future_r_exact r_x0 r_l1 r_r1 hRBounds.2 hRI.2.2.2.2.1
      (by simpa only [hQExact,hRBack,hRLow] using hRMap) with
    ⟨hRExact,hRLowAfter,hRAfterBack⟩
  rcases small_future_u_exact u_x0 u_r1 hUI.2.2.2.2.1
      (by simpa only [hRExact,hULowAfter,hUBack,hULow] using hUMap) with
    ⟨hUExact,hUAfterBack⟩
  have hDAfterBack : d_r1=0 :=
    small_future_d_back_zero d_r1
      (by simpa only [hUExact,hDLowAfter,hDBack,hDi,hDLow] using hDMap)
  have hVLowAfter : v_l1=1 :=
    small_low_one_from_nine 9 v_l1 (Nat.le_refl 9) hVI.2.2.1
      (by simpa only [hVExact,hVLow] using hVI.2.2.2.2.2.2.1)
  exact ⟨hUExact,hRExact,hQExact,hSExact,hVExact,
    hDAfterBack,hUAfterBack,hRAfterBack,hSAfterBack,hVAfterBack,
    hSBack,hVBack,hDLowAfter,hULowAfter,hRLowAfter,hQOut,hSLowAfter,hVLowAfter⟩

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
private theorem small_bound_of_back_zero (x b : Nat)
    (h : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_lower_of_back_one (x b : Nat)
    (hb : b≤1) (h : 10*1≤x+b) : 9≤x := by
  omega

private theorem small_zero_high_u_upper (u r c b : Nat)
    (hc : c≤1) (hr : r≤9)
    (h : r+10*(c+1)=2*u+0+b) : u≤14 := by
  omega

private theorem small_zero_high_d_bounds (d u b : Nat)
    (hb : b≤1) (hu : 9≤u ∧ u≤14)
    (h : u+10*(0+0)=2*d+0+b) : 4≤d ∧ d≤7 := by
  omega

private theorem small_zero_high_four (u b : Nat)
    (hb : b≤1) (hu : 9≤u)
    (h : u+10*(0+0)=2*4+0+b) : u=9 ∧ b=1 := by
  omega

private theorem small_zero_high_nine (r b n : Nat)
    (hLow : 10*1≤9+b)
    (hMap : r+10*(0+1)=2*9+0+b)
    (hBack : r+n≤10*0+9) : r=9 ∧ b=1 ∧ n=0 := by
  omega

private theorem small_zero_high_seven (u b : Nat)
    (hu : u≤14) (h : u+10*(0+0)=2*7+0+b) :
    u=14 ∧ b=0 := by
  omega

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
  rcases hLow with ⟨hDL0, hUL0⟩
  rcases hBack with ⟨hDR0, hUR0, hRR0⟩
  have hDSmall : d_x0≤9 := small_bound_of_back_zero d_x0 d_r1
    (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
  have hDL1 : d_l1=0 := small_zero_from_bound d_l1 d_x0 hDSmall
    (by simpa only [hDL0, Nat.add_zero] using hDI.2.2.2.2.2.1)
  have hUHigh : 9≤u_x0 := small_lower_of_back_one u_x0 u_r1 hUI.2.2.2.2.1
    (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
  have hRSmall : r_x0≤9 := small_bound_of_back_zero r_x0 r_r1
    (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
  have hUUpper : u_x0≤14 := small_zero_high_u_upper u_x0 r_x0 u_l1 u_r1
    hUI.2.2.1 hRSmall (by simpa only [hUR0, hUL0] using hUMap)
  have hDBounds : 4≤d_x0 ∧ d_x0≤7 := small_zero_high_d_bounds d_x0 u_x0 d_r1
    hDI.2.2.2.2.1 ⟨hUHigh, hUUpper⟩
    (by simpa only [hDL1, hDR0, hDL0] using hDMap)
  have hFour : d_x0=4 → u_x0=9 ∧ r_x0=9 ∧
      d_r1=1 ∧ u_r1=1 ∧ r_r1=0 := by
    intro hD
    rcases small_zero_high_four u_x0 d_r1 hDI.2.2.2.2.1 hUHigh
        (by simpa only [hD, hDL1, hDR0, hDL0] using hDMap) with ⟨hU, hDBack⟩
    have hUL1 : u_l1=0 := small_zero_from_bound u_l1 9 (by decide)
      (by simpa only [hU, hUL0, Nat.add_zero] using hUI.2.2.2.2.2.1)
    rcases small_zero_high_nine r_x0 u_r1 r_r1
        (by simpa only [hU, hUR0] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hUL1, hUR0, hU, hUL0] using hUMap)
        (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2) with ⟨hR, hUBack, hRBack⟩
    exact ⟨hU, hR, hDBack, hUBack, hRBack⟩
  have hSeven : d_x0=7 → u_x0=14 ∧ d_r1=0 := by
    intro hD
    exact small_zero_high_seven u_x0 d_r1 hUUpper
      (by simpa only [hD, hDL1, hDR0, hDL0] using hDMap)
  exact ⟨hDBounds.1, hDBounds.2, hUHigh, hUUpper, hFour, hSeven⟩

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

private theorem small_zero_from_zero_bit (c b : Nat)
    (hb : b≤1) (h : 10*c≤0+b) : c=0 := by omega

private theorem small_back_zero_from_seven (x b n : Nat)
    (hx : x≤7) (hn : n≤1) (h : 10*b≤x+n) : b=0 := by omega

private theorem small_tail_zero_at_nine (b : Nat)
    (h : 9+b≤10*0+9) : b=0 := by omega

private theorem small_one_from_nine (b : Nat)
    (hb : b≤1) (h : 10*1≤9+b) : b=1 := by omega

private theorem small_low_one_from_high (x c : Nat)
    (hx : 10≤x) (hc : c≤1) (h : x≤10*c+9) : c=1 := by omega

private theorem small_one_f_upper (f a c b : Nat)
    (hb : b≤1) (hLow : f≤10*c+9)
    (hMap : a+10*(c+0)=f+1+0+b) : a≤11 := by omega

private theorem small_nine_f_upper (f a c b : Nat)
    (hb : b≤1) (hLow : f≤10*c+9)
    (hMap : a+10*(c+1)=f+9+0+b) : a≤10 := by omega

private theorem small_one_e_prefix (a e d ac ab ec eb : Nat)
    (hAB : ab≤1) (hEB : eb≤1) (hD : 4≤d ∧ d≤7)
    (hALow : a+1≤10*ac+9)
    (hAMap : e+10*(ac+1)=a+10+1+ab)
    (hEMap : d+10*(ec+0)=e+0+0+eb) :
    ec=0 ∧ e≤7 := by
  have hE : e≤10 := by omega
  have hEC : ec=0 := by omega
  exact ⟨hEC, by omega⟩

private theorem small_one_e_eq (e d b : Nat)
    (hMap : d+10*(0+0)=e+0+0+b) (hB : b=0) : e=d := by omega

private theorem small_one_a_prefix (a e ac ab : Nat)
    (hA : a≤11) (hE : 4≤e ∧ e≤7) (hAB : ab≤1)
    (hMap : e+10*(ac+1)=a+10+1+ab) :
    ac=0 ∧ a≤6 := by
  have hAC : ac=0 := by omega
  exact ⟨hAC, by omega⟩

private theorem small_one_a_final (a d : Nat)
    (hD : 4≤d ∧ d≤7)
    (hMap : d+10*(0+1)=a+10+1+0) :
    3≤a ∧ a≤6 ∧ a+1=d := by omega

private theorem small_nine_a_low_zero (a e d ac ec eb : Nat)
    (hA : a≤10) (hEB : eb≤1) (hD : 4≤d ∧ d≤7)
    (hALo : 10*ac≤a+1) (hAHi : a+1≤10*ac+9)
    (_hELo : 10*ec≤e) (_hEHi : e≤10*ec+9)
    (hAMap : e+10*(ac+0)=a+9+1+0)
    (hEMap : d+10*(ec+0)=e+0+0+eb) : ac=0 := by
  have hCases : ac=0 ∨ ac=1 := by omega
  rcases hCases with hZero | hOne
  · exact hZero
  · omega

private theorem small_nine_e_high (a e : Nat)
    (hMap : e+10*(0+0)=a+9+1+0) : 10≤e := by omega

private theorem small_nine_a_final (a e d : Nat)
    (hD : 4≤d ∧ d≤7)
    (hAMap : e+10*(0+0)=a+9+1+0)
    (hEMap : d+10*(1+0)=e+0+0+1) :
    3≤a ∧ a≤6 ∧ a+1=d ∧ e=d+9 := by omega

private theorem small_one_f_ports (f a d c b n : Nat)
    (hA : 3≤a ∧ a≤6) (hAD : a+1=d)
    (hB : b≤1) (hN : n≤1)
    (_hLo : 10*c≤f) (_hHi : f≤10*c+9)
    (hBLo : 10*b≤f+n) (hBHi : f+n≤10*b+9)
    (hMap : a+10*(c+0)=f+1+0+b) :
    c=b ∧ ((2≤f ∧ f≤5) ∨ (11≤f ∧ f≤14)) ∧
      f+2=d+9*b := by
  have hCases : b=0 ∨ b=1 := by omega
  rcases hCases with hZero | hOne
  · have hC : c=0 := by omega
    exact ⟨by omega, Or.inl ⟨by omega, by omega⟩, by omega⟩
  · have hC : c=1 := by omega
    exact ⟨by omega, Or.inr ⟨by omega, by omega⟩, by omega⟩

private theorem small_nine_f_ports (f a d c n : Nat)
    (hA : 3≤a ∧ a≤6) (hAD : a+1=d) (hCBound : c≤1) (hN : n≤1)
    (_hLo : 10*c≤f) (_hHi : f≤10*c+9)
    (hBack : 10*1≤f+n)
    (hMap : a+10*(c+1)=f+9+0+1) :
    c=1 ∧ 13≤f ∧ f≤16 ∧ f=d+9 := by
  have hC : c=1 := by omega
  exact ⟨hC, by omega, by omega, by omega⟩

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
  rcases hNextLow with ⟨hFL1, hAL1, hEL1⟩
  rcases hCurrent with hOne | hNine
  · rcases hOne with ⟨hF0, hA0, hE0, hFR0, hAR0⟩
    have hER0 : e_r0=0 := small_zero_from_zero_bit e_r0 e_r1 hEI.2.2.2.2.1
      (by simpa only [hE0] using hEI.2.2.2.2.2.2.2.1)
    have hAUpper : a_x1≤11 := small_one_f_upper f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
      (by simpa only [hFL1, Nat.add_zero] using hFNext.2.2.2.2.2.2.1)
      (by simpa only [hFR0, hF0, hFL1] using hFMap)
    rcases small_one_e_prefix a_x1 e_x1 d_x1 a_l2 a_r1 e_l2 e_r1
        hANext.2.2.2.1 hENext.2.2.2.1 hDBounds
        (by simpa only [hAL1] using hANext.2.2.2.2.2.2.1)
        (by simpa only [hAR0, hA0, hAL1] using hAMap)
        (by simpa only [hER0, hE0, hEL1] using hEMap) with ⟨hEL2, hEUpper⟩
    have hER1 : e_r1=0 := small_back_zero_from_seven e_x1 e_r1 e_r2 hEUpper
      hENext.2.2.2.2.1 hENext.2.2.2.2.2.2.2.1
    have hED : e_x1=d_x1 := small_one_e_eq e_x1 d_x1 e_r1
      (by simpa only [hEL2, hER0, hE0, hEL1] using hEMap) hER1
    rcases small_one_a_prefix a_x1 e_x1 a_l2 a_r1 hAUpper
        (by simpa only [hED] using hDBounds) hANext.2.2.2.1
        (by simpa only [hAR0, hA0, hAL1] using hAMap) with ⟨hAL2, hASmall⟩
    have hAR1 : a_r1=0 := small_back_zero_from_seven a_x1 a_r1 a_r2
      (Nat.le_trans hASmall (by decide)) hANext.2.2.2.2.1 hANext.2.2.2.2.2.2.2.1
    rcases small_one_a_final a_x1 d_x1 hDBounds
        (by simpa only [hED, hAL2, hAR0, hA0, hAL1, hAR1] using hAMap)
      with ⟨hALower, hAUpperFinal, hAD⟩
    rcases small_one_f_ports f_x1 a_x1 d_x1 f_l2 f_r1 f_r2
        ⟨hALower,hAUpperFinal⟩ hAD hFNext.2.2.2.1 hFNext.2.2.2.2.1
        (by simpa only [hFL1, Nat.add_zero] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1, Nat.add_zero] using hFNext.2.2.2.2.2.2.1)
        hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2
        (by simpa only [hFR0, hF0, hFL1] using hFMap)
      with ⟨hFC, hFRange, hFMapFinal⟩
    refine ⟨hALower,hAUpperFinal,hAD,hAR1,hAL2,hFC,?_,?_⟩
    · intro _
      exact ⟨hFRange,hFMapFinal,hED,hER1,hEL2⟩
    · intro hNine
      have hImpossible : (1:Nat)=9 := hF0.symm.trans hNine
      cases hImpossible
  · rcases hNine with ⟨hF0, hA0, hE0, hFR0, hAR0⟩
    have hER0 : e_r0=0 := small_zero_from_zero_bit e_r0 e_r1 hEI.2.2.2.2.1
      (by simpa only [hE0] using hEI.2.2.2.2.2.2.2.1)
    have hAR1 : a_r1=0 := small_tail_zero_at_nine a_r1
      (by simpa only [hA0, hAR0] using hAI.2.2.2.2.2.2.2.2)
    have hFR1 : f_r1=1 := small_one_from_nine f_r1 hFI.2.2.2.2.1
      (by simpa only [hF0, hFR0] using hFI.2.2.2.2.2.2.2.1)
    have hAUpper : a_x1≤10 := small_nine_f_upper f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
      (by simpa only [hFL1, Nat.add_zero] using hFNext.2.2.2.2.2.2.1)
      (by simpa only [hFR0, hF0, hFL1] using hFMap)
    have hAL2 : a_l2=0 := small_nine_a_low_zero a_x1 e_x1 d_x1 a_l2 e_l2 e_r1
      hAUpper hENext.2.2.2.1 hDBounds
      (by simpa only [hAL1] using hANext.2.2.2.2.2.1)
      (by simpa only [hAL1] using hANext.2.2.2.2.2.2.1)
      (by simpa only [hEL1, Nat.add_zero] using hENext.2.2.2.2.2.1)
      (by simpa only [hEL1, Nat.add_zero] using hENext.2.2.2.2.2.2.1)
      (by simpa only [hAR0, hA0, hAL1, hAR1] using hAMap)
      (by simpa only [hER0, hE0, hEL1] using hEMap)
    have hEHigh : 10≤e_x1 := small_nine_e_high a_x1 e_x1
      (by simpa only [hAL2, hAR0, hA0, hAL1, hAR1] using hAMap)
    have hEL2 : e_l2=1 := small_low_one_from_high e_x1 e_l2 hEHigh hENext.2.2.1
      (by simpa only [hEL1, Nat.add_zero] using hENext.2.2.2.2.2.2.1)
    have hER1 : e_r1=1 := small_back_one_from_high e_x1 e_r1 e_r2 hEHigh
      hENext.2.2.2.1 hENext.2.2.2.2.2.2.2.2
    rcases small_nine_a_final a_x1 e_x1 d_x1 hDBounds
        (by simpa only [hAL2, hAR0, hA0, hAL1, hAR1] using hAMap)
        (by simpa only [hEL2, hER0, hE0, hEL1, hER1] using hEMap)
      with ⟨hALower,hAUpperFinal,hAD,hED⟩
    rcases small_nine_f_ports f_x1 a_x1 d_x1 f_l2 f_r2
        ⟨hALower,hAUpperFinal⟩ hAD hFNext.2.2.1 hFNext.2.2.2.2.1
        (by simpa only [hFL1, Nat.add_zero] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1, Nat.add_zero] using hFNext.2.2.2.2.2.2.1)
        (by simpa only [hFR1] using hFNext.2.2.2.2.2.2.2.1)
        (by simpa only [hFR0, hF0, hFL1, hFR1] using hFMap)
      with ⟨hFL2,hFLower,hFUpper,hFD⟩
    refine ⟨hALower,hAUpperFinal,hAD,hAR1,hAL2,hFL2.trans hFR1.symm,?_,?_⟩
    · intro hOne
      have hImpossible : (9:Nat)=1 := hF0.symm.trans hOne
      cases hImpossible
    · intro _
      exact ⟨hFLower,hFUpper,hFD,hED,hFR1,hER1,hEL2⟩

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

private theorem small_zero_back_local (s v c b : Nat)
    (hS : s≤9) (hV : v≤9)
    (hLo : 10*c≤s+1) (hHi : s+1≤10*c+9)
    (hMap : v+10*(c+0)=2*s+1+b) : s≤4 ∨ s=9 := by
  have hCases : c=0 ∨ 1≤c := by omega
  rcases hCases with hZero | hPositive
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem small_return_s_lower (s q c b : Nat)
    (hLo : 10*c≤q+1)
    (hMap : s+10*(c+1)=q+15+1+b) : 5≤s := by omega

private theorem small_return_s_exact (s : Nat)
    (hLocal : s≤4 ∨ s=9) (hLower : 5≤s) : s=9 := by omega

private theorem small_zero_back_v_nine (v : Nat)
    (hMap : v+10*(1+0)=2*9+1+0) : v=9 := by omega

private theorem small_return_q_profiles (q c b n : Nat)
    (hC : c≤1) (hB : b≤1) (hN : n≤1)
    (_hLo : 10*c≤q+1) (_hHi : q+1≤10*c+9)
    (hBLo : 10*b≤q+n) (hBHi : q+n≤10*b+9)
    (hMap : 9+10*(c+1)=q+15+1+b) :
    (q=3 ∧ c=0 ∧ b=0) ∨ (q=12 ∧ c=1 ∧ b=1) := by
  have hCases : c=0 ∨ c=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · exact Or.inr ⟨by omega,hOne,by omega⟩

private theorem small_fixed_column_0_0_3 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 3+10*(c+0)=2*x+0+b) :
    x=1 ∧ c=0 ∧ b=1 := by omega

private theorem small_fixed_column_0_1_1 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 1+10*(c+1)=2*x+0+b) :
    x=10 ∧ c=1 ∧ b=1 := by omega

private theorem small_fixed_column_0_0_10 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 10+10*(c+0)=2*x+0+b) :
    x=5 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_0_0_12 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 12+10*(c+0)=2*x+0+b) :
    x=6 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_0_1_6 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 6+10*(c+1)=2*x+0+b) :
    x=13 ∧ c=1 ∧ b=0 := by omega

private theorem small_fixed_column_0_0_13 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 13+10*(c+0)=2*x+0+b) :
    x=6 ∧ c=0 ∧ b=1 := by omega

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
    (_hBounds : 4≤d_x0 ∧ d_x0≤7 ∧ 9≤u_x0 ∧ u_x0≤14 ∧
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
  rcases hLow with ⟨hDL0,hUL0,hRL0,hQL0,hSL0,hVL0⟩
  rcases hBack with ⟨hDR0,hUR0,hRR0,hSR0,hVR0⟩
  have hSSmall : s_x0≤9 := small_bound_of_back_zero s_x0 s_r1
    (by simpa only [hSR0] using hSI.2.2.2.2.2.2.2.2)
  have hVSmall : v_x0≤9 := small_bound_of_back_zero v_x0 v_r1
    (by simpa only [hVR0] using hVI.2.2.2.2.2.2.2.2)
  have hSLocal : s_x0≤4 ∨ s_x0=9 := small_zero_back_local s_x0 v_x0 s_l1 s_r1
    hSSmall hVSmall (by simpa only [hSL0] using hSI.2.2.2.2.2.1)
    (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
    (by simpa only [hSR0,hSL0] using hSMap)
  have hQRP : q_rp=1 := small_back_one_from_high q_xp q_rp q_r0
    (by simpa only [hQPrev] using (show (10:Nat)≤15 from by decide))
    hQPreviousBounds.2.2.2.1 hQPreviousBounds.2.2.2.2.2.2.2.2
  have hSLower : 5≤s_x0 := small_return_s_lower s_x0 q_x0 q_l1 q_r0
    (by simpa only [hQL0] using hQI.2.2.2.2.2.1)
    (by simpa only [hQRP,hQPrev,hQL0] using hQMap)
  have hS : s_x0=9 := small_return_s_exact s_x0 hSLocal hSLower
  have hSR1 : s_r1=0 := small_tail_zero_at_nine s_r1
    (by simpa only [hS,hSR0] using hSI.2.2.2.2.2.2.2.2)
  have hSL1 : s_l1=1 := small_low_one_from_nine s_x0 s_l1
    (by simpa only [hS] using (show (9:Nat)≤9 from by decide))
    hSI.2.2.1 (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
  have hV : v_x0=9 := small_zero_back_v_nine v_x0
    (by simpa only [hSL1,hSR0,hS,hSL0,hSR1] using hSMap)
  have hVR1 : v_r1=0 := small_tail_zero_at_nine v_r1
    (by simpa only [hV,hVR0] using hVI.2.2.2.2.2.2.2.2)
  have hVL1 : v_l1=1 := small_low_one_from_nine v_x0 v_l1
    (by simpa only [hV] using (show (9:Nat)≤9 from by decide))
    hVI.2.2.1 (by simpa only [hVL0] using hVI.2.2.2.2.2.2.1)
  have hQCases := small_return_q_profiles q_x0 q_l1 q_r0 q_r1
    hQI.2.2.1 hQI.2.2.2.1 hQI.2.2.2.2.1
    (by simpa only [hQL0] using hQI.2.2.2.2.2.1)
    (by simpa only [hQL0] using hQI.2.2.2.2.2.2.1)
    hQI.2.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.2
    (by simpa only [hS,hQRP,hQPrev,hQL0] using hQMap)
  rcases hQCases with ⟨hQ,hQL1,hQR0⟩ | ⟨hQ,hQL1,hQR0⟩
  ·
    rcases small_fixed_column_0_0_3 r_x0 r_l1 r_r1
        hRI.2.2.2.2.1
        (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
        (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
    rcases small_fixed_column_0_1_1 u_x0 u_l1 u_r1
        hUI.2.2.2.2.1
        (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
        (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
    rcases small_fixed_column_0_0_10 d_x0 d_l1 d_r1
        hDI.2.2.2.2.1
        (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
        (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
    exact ⟨hS,hV,hSR1,hVR1,hDL1,hUL1,hRL1,hSL1,hVL1,
      Or.inl ⟨hD,hU,hR,hQ,hDR1,hUR1,hRR1,hQR0,hQL1⟩⟩
  ·
    rcases small_fixed_column_0_0_12 r_x0 r_l1 r_r1
        hRI.2.2.2.2.1
        (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
        (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
        (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
        (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
        (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
    rcases small_fixed_column_0_1_6 u_x0 u_l1 u_r1
        hUI.2.2.2.2.1
        (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
        (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
    rcases small_fixed_column_0_0_13 d_x0 d_l1 d_r1
        hDI.2.2.2.2.1
        (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
        (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
        (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
        (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
        (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
    exact ⟨hS,hV,hSR1,hVR1,hDL1,hUL1,hRL1,hSL1,hVL1,
      Or.inr ⟨hD,hU,hR,hQ,hDR1,hUR1,hRR1,hQR0,hQL1⟩⟩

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

private theorem small_after_three_lower (s q c b : Nat)
    (hLo : 10*c≤q+0)
    (hMap : s+10*(c+0)=q+3+0+b) : 2≤s := by omega

private theorem small_after_twelve_lower (s q c b : Nat)
    (hLo : 10*c≤q+1)
    (hMap : s+10*(c+1)=q+12+1+b) : 2≤s := by omega

private theorem small_after_residue (s : Nat)
    (hLocal : s≤4 ∨ s=9) (hLower : 2≤s)
    (hResidue : s%5≠2 ∧ s%5≠3) : s=4 ∨ s=9 := by omega

private theorem small_after_v_nine (s v c b n : Nat)
    (hS : s=4 ∨ s=9) (hLo : 10*c≤s+1) (hHi : s+1≤10*c+9)
    (hVBack : v+n≤10*0+9)
    (hMap : v+10*(c+0)=2*s+1+b) :
    v=9 ∧ b=0 ∧ n=0 := by
  rcases hS with hFour | hNine
  · have hC : c=0 := by omega
    exact ⟨by omega,by omega,by omega⟩
  · have hC : c=1 := by omega
    exact ⟨by omega,by omega,by omega⟩

private theorem small_after_q_map_three (s q c b : Nat)
    (h : s+10*(c+0)=q+3+0+b) : s+10*c=q+3+b := by omega

private theorem small_after_q_map_twelve (s q c b : Nat)
    (h : s+10*(c+1)=q+12+1+b) : s+10*c=q+3+b := by omega

private theorem small_after_q_profiles (s q c b n l : Nat)
    (hS : s=4 ∨ s=9) (hC : c≤1) (hB : b≤1) (hN : n≤1) (_hL : l≤1)
    (_hLo : 10*c≤q+l) (_hHi : q+l≤10*c+9)
    (hBLo : 10*b≤q+n) (hBHi : q+n≤10*b+9)
    (hMap : s+10*c=q+3+b) :
    (q=1 ∧ s=4 ∧ c=0 ∧ b=0) ∨
    (q=6 ∧ s=9 ∧ c=0 ∧ b=0) ∨
    (q=10 ∧ s=4 ∧ c=1 ∧ b=1) ∨
    (q=15 ∧ s=9 ∧ c=1 ∧ b=1) := by
  have hCases : c=0 ∨ c=1 := by omega
  rcases hS with hFour | hNine
  · rcases hCases with hZero | hOne
    · exact Or.inl ⟨by omega,hFour,hZero,by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,hFour,hOne,by omega⟩))
  · rcases hCases with hZero | hOne
    · exact Or.inr (Or.inl ⟨by omega,hNine,hZero,by omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,hNine,hOne,by omega⟩))

private theorem small_fixed_column_1_0_0_absurd (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 0+10*(c+0)=2*x+1+b) : False := by omega

private theorem small_fixed_column_1_1_10 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 10+10*(c+1)=2*x+1+b) :
    x=14 ∧ c=1 ∧ b=1 := by omega

private theorem small_fixed_column_0_0_14 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 14+10*(c+0)=2*x+0+b) :
    x=7 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_1_1_13 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 13+10*(c+1)=2*x+1+b) :
    x=16 ∧ c=1 ∧ b=0 := by omega

private theorem small_fixed_column_0_0_16 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 16+10*(c+0)=2*x+0+b) :
    x=8 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_0_1_10 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 10+10*(c+1)=2*x+0+b) :
    x=15 ∧ c=1 ∧ b=0 := by omega

private theorem small_fixed_column_1_1_15 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 15+10*(c+1)=2*x+1+b) :
    x=17 ∧ c=1 ∧ b=0 := by omega

private theorem small_fixed_column_0_0_17 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 17+10*(c+0)=2*x+0+b) :
    x=8 ∧ c=0 ∧ b=1 := by omega

private theorem small_fixed_column_0_1_15 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 15+10*(c+1)=2*x+0+b) :
    x=17 ∧ c=1 ∧ b=1 := by omega

private theorem small_fixed_column_1_1_17 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 17+10*(c+1)=2*x+1+b) :
    x=18 ∧ c=1 ∧ b=0 := by omega

private theorem small_fixed_column_0_0_18 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 18+10*(c+0)=2*x+0+b) :
    x=9 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_0_0_1 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 1+10*(c+0)=2*x+0+b) :
    x=0 ∧ c=0 ∧ b=1 := by omega

private theorem small_fixed_column_0_0_6 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 6+10*(c+0)=2*x+0+b) :
    x=3 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_1_0_3 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 3+10*(c+0)=2*x+1+b) :
    x=1 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_1_0_5 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 5+10*(c+0)=2*x+1+b) :
    x=2 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_0_1_2 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 2+10*(c+1)=2*x+0+b) :
    x=11 ∧ c=1 ∧ b=0 := by omega

private theorem small_fixed_column_0_0_15 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 15+10*(c+0)=2*x+0+b) :
    x=7 ∧ c=0 ∧ b=1 := by omega

private theorem small_fixed_column_1_0_7 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+1) (hHi : x+1≤10*c+9)
    (hBLo : 10*0≤x+b) (hBHi : x+b≤10*0+9)
    (hMap : 7+10*(c+0)=2*x+1+b) :
    x=3 ∧ c=0 ∧ b=0 := by omega

private theorem small_fixed_column_0_1_3 (x c b : Nat)
    (hB : b≤1) (hLo : 10*c≤x+0) (hHi : x+0≤10*c+9)
    (hBLo : 10*1≤x+b) (hBHi : x+b≤10*1+9)
    (hMap : 3+10*(c+1)=2*x+0+b) :
    x=11 ∧ c=1 ∧ b=1 := by omega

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
  rcases hLow with ⟨hDL0,hUL0,hRL0,hSL0,hVL0⟩
  rcases hBack with ⟨hSR0,hVR0⟩
  have hSSmall : s_x0≤9 := small_bound_of_back_zero s_x0 s_r1
    (by simpa only [hSR0] using hSI.2.2.2.2.2.2.2.2)
  have hVSmall : v_x0≤9 := small_bound_of_back_zero v_x0 v_r1
    (by simpa only [hVR0] using hVI.2.2.2.2.2.2.2.2)
  have hSLocal : s_x0≤4 ∨ s_x0=9 := small_zero_back_local s_x0 v_x0 s_l1 s_r1
    hSSmall hVSmall (by simpa only [hSL0] using hSI.2.2.2.2.2.1)
    (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
    (by simpa only [hSR0,hSL0] using hSMap)
  rcases hMode with hThree | hTwelve
  · rcases hThree with ⟨hQP,hQL0,hDR0,hUR0,hRR0⟩
    have hQRP : q_rp=0 := small_zero_from_bound q_rp (3+q_r0)
      (Nat.le_trans (Nat.add_le_add_left hQPreviousBounds.2.2.2.2.1 3) (by decide))
      (by simpa only [hQP] using hQPreviousBounds.2.2.2.2.2.2.2.1)
    have hSLower : 2≤s_x0 := small_after_three_lower s_x0 q_x0 q_l1 q_r0
      (by simpa only [hQL0] using hQI.2.2.2.2.2.1)
      (by simpa only [hQRP,hQP,hQL0] using hQMap)
    have hSCases : s_x0=4 ∨ s_x0=9 := small_after_residue s_x0 hSLocal hSLower hResidue
    rcases small_after_v_nine s_x0 v_x0 s_l1 s_r1 v_r1 hSCases
        (by simpa only [hSL0] using hSI.2.2.2.2.2.1)
        (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
        (by simpa only [hVR0] using hVI.2.2.2.2.2.2.2.2)
        (by simpa only [hSR0,hSL0] using hSMap) with ⟨hV,hSR1,hVR1⟩
    have hVL1 : v_l1=1 := small_low_one_from_nine v_x0 v_l1
      (by simpa only [hV] using (show (9:Nat)≤9 from by decide))
      hVI.2.2.1 (by simpa only [hVL0] using hVI.2.2.2.2.2.2.1)
    have hQMapReduced := small_after_q_map_three s_x0 q_x0 q_l1 q_r0
      (by simpa only [hQRP,hQP,hQL0] using hQMap)
    have hProfiles := small_after_q_profiles s_x0 q_x0 q_l1 q_r0 q_r1 q_l0 hSCases
      hQI.2.2.1 hQI.2.2.2.1 hQI.2.2.2.2.1 hQI.2.1
      hQI.2.2.2.2.2.1 hQI.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.2 hQMapReduced
    rcases hProfiles with ⟨hQ,hS,hQL1,hQR0⟩ | ⟨hQ,hS,hQL1,hQR0⟩ |
      ⟨hQ,hS,hQL1,hQR0⟩ | ⟨hQ,hS,hQL1,hQR0⟩
    ·
      rcases small_fixed_column_0_1_1 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      rcases small_fixed_column_1_1_10 u_x0 u_l1 u_r1
          hUI.2.2.2.2.1
          (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
          (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
          (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
      rcases small_fixed_column_0_0_14 d_x0 d_l1 d_r1
          hDI.2.2.2.2.1
          (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
          (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
          (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
      have hSL1 : s_l1=0 := small_zero_from_bound s_l1 (4+1) (by decide)
        (by simpa only [hS,hSL0] using hSI.2.2.2.2.2.1)
      refine ⟨hV,hSCases,hSR1,hVR1,hVL1,?_,?_⟩
      · intro _
        exact ⟨by simpa only [hD] using (show (7:Nat)≤7 from by decide),
          by simpa only [hD] using (show (7:Nat)≤9 from by decide),Or.inl (⟨hD,hU,hR,hQ,hS,hDR1,hUR1,hRR1,hQR0,hDL1,hUL1,hRL1,hQL1,hSL1⟩)⟩
      · intro hOther
        have hImpossible : (3:Nat)=12 := hQP.symm.trans hOther
        cases hImpossible
    ·
      rcases small_fixed_column_0_1_6 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      rcases small_fixed_column_1_1_13 u_x0 u_l1 u_r1
          hUI.2.2.2.2.1
          (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
          (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
          (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
      rcases small_fixed_column_0_0_16 d_x0 d_l1 d_r1
          hDI.2.2.2.2.1
          (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
          (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
          (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
      have hSL1 : s_l1=1 := small_low_one_from_nine s_x0 s_l1
        (by simpa only [hS] using (show (9:Nat)≤9 from by decide))
        hSI.2.2.1 (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
      refine ⟨hV,hSCases,hSR1,hVR1,hVL1,?_,?_⟩
      · intro _
        exact ⟨by simpa only [hD] using (show (7:Nat)≤8 from by decide),
          by simpa only [hD] using (show (8:Nat)≤9 from by decide),Or.inr (Or.inl (⟨hD,hU,hR,hQ,hS,hDR1,hUR1,hRR1,hQR0,hDL1,hUL1,hRL1,hQL1,hSL1⟩))⟩
      · intro hOther
        have hImpossible : (3:Nat)=12 := hQP.symm.trans hOther
        cases hImpossible
    ·
      rcases small_fixed_column_0_1_10 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      rcases small_fixed_column_1_1_15 u_x0 u_l1 u_r1
          hUI.2.2.2.2.1
          (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
          (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
          (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
      rcases small_fixed_column_0_0_17 d_x0 d_l1 d_r1
          hDI.2.2.2.2.1
          (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
          (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
          (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
      have hSL1 : s_l1=0 := small_zero_from_bound s_l1 (4+1) (by decide)
        (by simpa only [hS,hSL0] using hSI.2.2.2.2.2.1)
      refine ⟨hV,hSCases,hSR1,hVR1,hVL1,?_,?_⟩
      · intro _
        exact ⟨by simpa only [hD] using (show (7:Nat)≤8 from by decide),
          by simpa only [hD] using (show (8:Nat)≤9 from by decide),Or.inr (Or.inr (Or.inl (⟨hD,hU,hR,hQ,hS,hDR1,hUR1,hRR1,hQR0,hDL1,hUL1,hRL1,hQL1,hSL1⟩)))⟩
      · intro hOther
        have hImpossible : (3:Nat)=12 := hQP.symm.trans hOther
        cases hImpossible
    ·
      rcases small_fixed_column_0_1_15 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      rcases small_fixed_column_1_1_17 u_x0 u_l1 u_r1
          hUI.2.2.2.2.1
          (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
          (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
          (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
      rcases small_fixed_column_0_0_18 d_x0 d_l1 d_r1
          hDI.2.2.2.2.1
          (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
          (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
          (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
      have hSL1 : s_l1=1 := small_low_one_from_nine s_x0 s_l1
        (by simpa only [hS] using (show (9:Nat)≤9 from by decide))
        hSI.2.2.1 (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
      refine ⟨hV,hSCases,hSR1,hVR1,hVL1,?_,?_⟩
      · intro _
        exact ⟨by simpa only [hD] using (show (7:Nat)≤9 from by decide),
          by simpa only [hD] using (show (9:Nat)≤9 from by decide),Or.inr (Or.inr (Or.inr (⟨hD,hU,hR,hQ,hS,hDR1,hUR1,hRR1,hQR0,hDL1,hUL1,hRL1,hQL1,hSL1⟩)))⟩
      · intro hOther
        have hImpossible : (3:Nat)=12 := hQP.symm.trans hOther
        cases hImpossible
  · rcases hTwelve with ⟨hQP,hQL0,hDR0,hUR0,hRR0⟩
    have hQRP : q_rp=1 := small_back_one_from_high q_xp q_rp q_r0
      (by simpa only [hQP] using (show (10:Nat)≤12 from by decide))
      hQPreviousBounds.2.2.2.1 hQPreviousBounds.2.2.2.2.2.2.2.2
    have hSLower : 2≤s_x0 := small_after_twelve_lower s_x0 q_x0 q_l1 q_r0
      (by simpa only [hQL0] using hQI.2.2.2.2.2.1)
      (by simpa only [hQRP,hQP,hQL0] using hQMap)
    have hSCases : s_x0=4 ∨ s_x0=9 := small_after_residue s_x0 hSLocal hSLower hResidue
    rcases small_after_v_nine s_x0 v_x0 s_l1 s_r1 v_r1 hSCases
        (by simpa only [hSL0] using hSI.2.2.2.2.2.1)
        (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
        (by simpa only [hVR0] using hVI.2.2.2.2.2.2.2.2)
        (by simpa only [hSR0,hSL0] using hSMap) with ⟨hV,hSR1,hVR1⟩
    have hVL1 : v_l1=1 := small_low_one_from_nine v_x0 v_l1
      (by simpa only [hV] using (show (9:Nat)≤9 from by decide))
      hVI.2.2.1 (by simpa only [hVL0] using hVI.2.2.2.2.2.2.1)
    have hQMapReduced := small_after_q_map_twelve s_x0 q_x0 q_l1 q_r0
      (by simpa only [hQRP,hQP,hQL0] using hQMap)
    have hProfiles := small_after_q_profiles s_x0 q_x0 q_l1 q_r0 q_r1 q_l0 hSCases
      hQI.2.2.1 hQI.2.2.2.1 hQI.2.2.2.2.1 hQI.2.1
      hQI.2.2.2.2.2.1 hQI.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.2 hQMapReduced
    rcases hProfiles with ⟨hQ,hS,hQL1,hQR0⟩ | ⟨hQ,hS,hQL1,hQR0⟩ |
      ⟨hQ,hS,hQL1,hQR0⟩ | ⟨hQ,hS,hQL1,hQR0⟩
    ·
      rcases small_fixed_column_0_0_1 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      exact False.elim (small_fixed_column_1_0_0_absurd u_x0 u_l1 u_r1
        hUI.2.2.2.2.1
        (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
        (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
        (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
        (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
        (by simpa only [hR,hUR0,hUL0] using hUMap))
    ·
      rcases small_fixed_column_0_0_6 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      rcases small_fixed_column_1_0_3 u_x0 u_l1 u_r1
          hUI.2.2.2.2.1
          (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
          (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
          (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
      rcases small_fixed_column_0_1_1 d_x0 d_l1 d_r1
          hDI.2.2.2.2.1
          (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
          (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
          (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
      have hSL1 : s_l1=1 := small_low_one_from_nine s_x0 s_l1
        (by simpa only [hS] using (show (9:Nat)≤9 from by decide))
        hSI.2.2.1 (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
      refine ⟨hV,hSCases,hSR1,hVR1,hVL1,?_,?_⟩
      · intro hOther
        have hImpossible : (12:Nat)=3 := hQP.symm.trans hOther
        cases hImpossible
      · intro _
        exact ⟨by simpa only [hD] using (show (10:Nat)≤10 from by decide),
          by simpa only [hD] using (show (10:Nat)≤11 from by decide),Or.inl (⟨hD,hU,hR,hQ,hS,hDR1,hUR1,hRR1,hQR0,hDL1,hUL1,hRL1,hQL1,hSL1⟩)⟩
    ·
      rcases small_fixed_column_0_0_10 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      rcases small_fixed_column_1_0_5 u_x0 u_l1 u_r1
          hUI.2.2.2.2.1
          (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
          (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
          (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
      rcases small_fixed_column_0_1_2 d_x0 d_l1 d_r1
          hDI.2.2.2.2.1
          (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
          (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
          (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
      have hSL1 : s_l1=0 := small_zero_from_bound s_l1 (4+1) (by decide)
        (by simpa only [hS,hSL0] using hSI.2.2.2.2.2.1)
      refine ⟨hV,hSCases,hSR1,hVR1,hVL1,?_,?_⟩
      · intro hOther
        have hImpossible : (12:Nat)=3 := hQP.symm.trans hOther
        cases hImpossible
      · intro _
        exact ⟨by simpa only [hD] using (show (10:Nat)≤11 from by decide),
          by simpa only [hD] using (show (11:Nat)≤11 from by decide),Or.inr (Or.inl (⟨hD,hU,hR,hQ,hS,hDR1,hUR1,hRR1,hQR0,hDL1,hUL1,hRL1,hQL1,hSL1⟩))⟩
    ·
      rcases small_fixed_column_0_0_15 r_x0 r_l1 r_r1
          hRI.2.2.2.2.1
          (by simpa only [hRL0] using hRI.2.2.2.2.2.1)
          (by simpa only [hRL0] using hRI.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.1)
          (by simpa only [hRR0] using hRI.2.2.2.2.2.2.2.2)
          (by simpa only [hQ,hRR0,hRL0] using hRMap) with ⟨hR,hRL1,hRR1⟩
      rcases small_fixed_column_1_0_7 u_x0 u_l1 u_r1
          hUI.2.2.2.2.1
          (by simpa only [hUL0] using hUI.2.2.2.2.2.1)
          (by simpa only [hUL0] using hUI.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.1)
          (by simpa only [hUR0] using hUI.2.2.2.2.2.2.2.2)
          (by simpa only [hR,hUR0,hUL0] using hUMap) with ⟨hU,hUL1,hUR1⟩
      rcases small_fixed_column_0_1_3 d_x0 d_l1 d_r1
          hDI.2.2.2.2.1
          (by simpa only [hDL0] using hDI.2.2.2.2.2.1)
          (by simpa only [hDL0] using hDI.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.1)
          (by simpa only [hDR0] using hDI.2.2.2.2.2.2.2.2)
          (by simpa only [hU,hDR0,hDL0] using hDMap) with ⟨hD,hDL1,hDR1⟩
      have hSL1 : s_l1=1 := small_low_one_from_nine s_x0 s_l1
        (by simpa only [hS] using (show (9:Nat)≤9 from by decide))
        hSI.2.2.1 (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)
      refine ⟨hV,hSCases,hSR1,hVR1,hVL1,?_,?_⟩
      · intro hOther
        have hImpossible : (12:Nat)=3 := hQP.symm.trans hOther
        cases hImpossible
      · intro _
        exact ⟨by simpa only [hD] using (show (10:Nat)≤11 from by decide),
          by simpa only [hD] using (show (11:Nat)≤11 from by decide),Or.inr (Or.inr (⟨hD,hU,hR,hQ,hS,hDR1,hUR1,hRR1,hQR0,hDL1,hUL1,hRL1,hQL1,hSL1⟩))⟩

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

private theorem small_corridor_a_back_zero (a b n : Nat)
    (hB : b≤1) (hN : n≤1) (hUpper : a+b≤9) (hBack : 10*b≤a+n) :
    b=0 := by omega

private theorem small_corridor_f_same_bits (f a c b n t l : Nat)
    (hA : 7≤a ∧ a≤9) (hB : b≤1) (hN : n≤1) (_hL : l≤1)
    (hT : 3≤t ∧ t≤6)
    (_hLo : 10*c≤f+l) (_hHi : f+l≤10*c+9)
    (hBLo : 10*b≤f+n) (hBHi : f+n≤10*b+9)
    (hMap : a+10*c=f+t+b) : c=b := by
  have hCases : b=0 ∨ b=1 := by omega
  rcases hCases with hZero | hOne
  · have hC : c=0 := by omega
    exact hC.trans hZero.symm
  · have hC : c=1 := by omega
    exact hC.trans hOne.symm

private theorem small_corridor_f_relation (f a c b t : Nat)
    (hC : c=b) (hMap : a+10*c=f+t+b) : f+t=a+9*b := by omega

private theorem small_ae_4_e_upper (a e c b : Nat)
    (hB : b≤1) (hHi : a≤10*c+9)
    (hMap : e+10*c=a+4+b) : e≤14 := by omega

private theorem small_ae_4_e_lower (a e c b n : Nat)
    (hA : 0<a) (hLo : 10*c≤a) (hBack : a+n≤10*b+9)
    (hMap : e+10*c=a+4+b) : 5≤e := by omega

private theorem small_ae_4_e_carry (e d c b : Nat)
    (hELo : 5≤e) (hEHi : e≤14) (hD : 7≤d ∧ d≤9)
    (hB : b≤1) (hMap : d+10*c=e+5+b) : c=1 := by omega

private theorem small_ae_4_e_high (e d b : Nat)
    (hD : 7≤d ∧ d≤9) (hB : b≤1)
    (hMap : d+10*1=e+5+b) : 10≤e := by omega

private theorem small_ae_4_e_exact (e d : Nat)
    (hD : 7≤d ∧ d≤9)
    (hMap : d+10*1=e+5+1) :
    e=d+4 ∧ 11≤e ∧ e≤13 := by omega

private theorem small_ae_4_a_carry (a e c b : Nat)
    (hA : a≤14) (hE : 11≤e) (hB : b≤1)
    (hMap : e+10*c=a+4+b) : c=0 := by omega

private theorem small_ae_4_a_back_bound (a e b : Nat)
    (hE : e≤13) (hMap : e+10*0=a+4+b) : a+b≤9 := by omega

private theorem small_ae_4_a_exact (a d : Nat)
    (hD : 7≤d ∧ d≤9)
    (hMap : d+4+10*0=a+4+0) :
    7≤a ∧ a≤9 ∧ a=d := by omega

private theorem small_ae_4_ports (a e d ac ab an ec eb en : Nat)
    (hAPos : 0<a) (hAUpper : a≤14) (hAB : ab≤1) (hAN : an≤1) (hEB : eb≤1)
    (hALo : 10*ac≤a) (hAHi : a≤10*ac+9)
    (hABLo : 10*ab≤a+an) (hABHi : a+an≤10*ab+9)
    (hEBHi : e+en≤10*eb+9)
    (hAMap : e+10*ac=a+4+ab) (hEMap : d+10*ec=e+5+eb)
    (hD : 7≤d ∧ d≤9) :
    7≤a ∧ a≤9 ∧ 11≤e ∧ e≤14 ∧ ab=0 ∧ eb=1 ∧ ac=0 ∧ ec=1 ∧
    a=d ∧ e=d+4 := by
  have hEUpper := small_ae_4_e_upper a e ac ab hAB hAHi hAMap
  have hELower := small_ae_4_e_lower a e ac ab an hAPos hALo hABHi hAMap
  have hEC := small_ae_4_e_carry e d ec eb hELower hEUpper hD hEB hEMap
  have hEHigh := small_ae_4_e_high e d eb hD hEB
    (by simpa only [hEC] using hEMap)
  have hEBOne := small_back_one_from_high e eb en hEHigh hEB hEBHi
  rcases small_ae_4_e_exact e d hD
      (by simpa only [hEC,hEBOne] using hEMap) with ⟨hED,hELo,hEHi⟩
  have hAC := small_ae_4_a_carry a e ac ab hAUpper hELo hAB hAMap
  have hABBound := small_ae_4_a_back_bound a e ab hEHi
    (by simpa only [hAC] using hAMap)
  have hABZero := small_corridor_a_back_zero a ab an hAB hAN hABBound hABLo
  rcases small_ae_4_a_exact a d hD
      (by simpa only [hED,hAC,hABZero] using hAMap) with ⟨hALo,hAHi,hAD⟩
  exact ⟨hALo,hAHi,Nat.le_trans (by decide) hELo,
    Nat.le_trans hEHi (by decide),hABZero,hEBOne,hAC,hEC,hAD,hED⟩

private theorem small_ae_5_e_upper (a e c b : Nat)
    (hB : b≤1) (hHi : a≤10*c+9)
    (hMap : e+10*c=a+5+b) : e≤15 := by omega

private theorem small_ae_5_e_lower (a e c b n : Nat)
    (hA : 0<a) (hLo : 10*c≤a) (hBack : a+n≤10*b+9)
    (hMap : e+10*c=a+5+b) : 6≤e := by omega

private theorem small_ae_5_e_carry (e d c b : Nat)
    (hELo : 6≤e) (hEHi : e≤15) (hD : 10≤d ∧ d≤11)
    (hB : b≤1) (hMap : d+10*c=e+6+b) : c=1 := by omega

private theorem small_ae_5_e_high (e d b : Nat)
    (hD : 10≤d ∧ d≤11) (hB : b≤1)
    (hMap : d+10*1=e+6+b) : 10≤e := by omega

private theorem small_ae_5_e_exact (e d : Nat)
    (hD : 10≤d ∧ d≤11)
    (hMap : d+10*1=e+6+1) :
    e=d+3 ∧ 13≤e ∧ e≤14 := by omega

private theorem small_ae_5_a_carry (a e c b : Nat)
    (hA : a≤15) (hE : 13≤e) (hB : b≤1)
    (hMap : e+10*c=a+5+b) : c=0 := by omega

private theorem small_ae_5_a_back_bound (a e b : Nat)
    (hE : e≤14) (hMap : e+10*0=a+5+b) : a+b≤9 := by omega

private theorem small_ae_5_a_exact (a d : Nat)
    (hD : 10≤d ∧ d≤11)
    (hMap : d+3+10*0=a+5+0) :
    7≤a ∧ a≤9 ∧ a+2=d := by omega

private theorem small_ae_5_ports (a e d ac ab an ec eb en : Nat)
    (hAPos : 0<a) (hAUpper : a≤15) (hAB : ab≤1) (hAN : an≤1) (hEB : eb≤1)
    (hALo : 10*ac≤a) (hAHi : a≤10*ac+9)
    (hABLo : 10*ab≤a+an) (hABHi : a+an≤10*ab+9)
    (hEBHi : e+en≤10*eb+9)
    (hAMap : e+10*ac=a+5+ab) (hEMap : d+10*ec=e+6+eb)
    (hD : 10≤d ∧ d≤11) :
    7≤a ∧ a≤9 ∧ 11≤e ∧ e≤14 ∧ ab=0 ∧ eb=1 ∧ ac=0 ∧ ec=1 ∧
    a+2=d ∧ e=d+3 := by
  have hEUpper := small_ae_5_e_upper a e ac ab hAB hAHi hAMap
  have hELower := small_ae_5_e_lower a e ac ab an hAPos hALo hABHi hAMap
  have hEC := small_ae_5_e_carry e d ec eb hELower hEUpper hD hEB hEMap
  have hEHigh := small_ae_5_e_high e d eb hD hEB
    (by simpa only [hEC] using hEMap)
  have hEBOne := small_back_one_from_high e eb en hEHigh hEB hEBHi
  rcases small_ae_5_e_exact e d hD
      (by simpa only [hEC,hEBOne] using hEMap) with ⟨hED,hELo,hEHi⟩
  have hAC := small_ae_5_a_carry a e ac ab hAUpper hELo hAB hAMap
  have hABBound := small_ae_5_a_back_bound a e ab hEHi
    (by simpa only [hAC] using hAMap)
  have hABZero := small_corridor_a_back_zero a ab an hAB hAN hABBound hABLo
  rcases small_ae_5_a_exact a d hD
      (by simpa only [hED,hAC,hABZero] using hAMap) with ⟨hALo,hAHi,hAD⟩
  exact ⟨hALo,hAHi,Nat.le_trans (by decide) hELo,
    Nat.le_trans hEHi (by decide),hABZero,hEBOne,hAC,hEC,hAD,hED⟩

private theorem small_f_map_14 (f a c b : Nat)
    (h : a+10*(c+1)=f+14+1+b) : a+10*c=f+5+b := by omega

private theorem small_e_map_14 (e d c b : Nat)
    (h : d+10*(c+1)=e+14+1+b) : d+10*c=e+5+b := by omega

private theorem small_f_map_15 (f a c b : Nat)
    (h : a+10*(c+1)=f+15+1+b) : a+10*c=f+6+b := by omega

private theorem small_e_map_15 (e d c b : Nat)
    (h : d+10*(c+1)=e+15+1+b) : d+10*c=e+6+b := by omega

private theorem small_f_map_12 (f a c b : Nat)
    (h : a+10*(c+1)=f+12+1+b) : a+10*c=f+3+b := by omega

private theorem small_f_map_13 (f a c b : Nat)
    (h : a+10*(c+1)=f+13+1+b) : a+10*c=f+4+b := by omega

private theorem small_f_a_bounds_5_1 (f a c b : Nat)
    (hB : b≤1) (hLo : 10*c≤f+1) (hHi : f+1≤10*c+9)
    (hMap : a+10*c=f+5+b) : 0<a ∧ a≤14 := by omega

private theorem small_f_a_bounds_6_1 (f a c b : Nat)
    (hB : b≤1) (hLo : 10*c≤f+1) (hHi : f+1≤10*c+9)
    (hMap : a+10*c=f+6+b) : 0<a ∧ a≤15 := by omega

private theorem small_f_a_bounds_3_0 (f a c b : Nat)
    (hB : b≤1) (hLo : 10*c≤f+0) (hHi : f+0≤10*c+9)
    (hMap : a+10*c=f+3+b) : 0<a ∧ a≤14 := by omega

private theorem small_f_a_bounds_4_0 (f a c b : Nat)
    (hB : b≤1) (hLo : 10*c≤f+0) (hHi : f+0≤10*c+9)
    (hMap : a+10*c=f+4+b) : 0<a ∧ a≤15 := by omega

private theorem small_f_a_bounds_3_1 (f a c b : Nat)
    (hB : b≤1) (hLo : 10*c≤f+1) (hHi : f+1≤10*c+9)
    (hMap : a+10*c=f+3+b) : 0<a ∧ a≤14 := by omega

private theorem small_f_a_bounds_4_1 (f a c b : Nat)
    (hB : b≤1) (hLo : 10*c≤f+1) (hHi : f+1≤10*c+9)
    (hMap : a+10*c=f+4+b) : 0<a ∧ a≤15 := by omega

private theorem small_f_finish_fourteen (f a d b : Nat)
    (hD : 7≤d ∧ d≤9) (hB : b≤1)
    (hAD : a=d) (hMap : f+5=a+9*b) :
    (f=2 ∨ f=3 ∨ f=4 ∨ f=11 ∨ f=12 ∨ f=13) ∧ f+5=d+9*b := by
  have hRelation : f+5=d+9*b := by omega
  exact ⟨by omega,hRelation⟩

private theorem small_f_finish_fifteen (f a d b : Nat)
    (hD : 10≤d ∧ d≤11) (hB : b≤1)
    (hAD : a+2=d) (hMap : f+6=a+9*b) :
    (f=2 ∨ f=3 ∨ f=11 ∨ f=12) ∧ f+8=d+9*b := by
  have hRelation : f+8=d+9*b := by omega
  exact ⟨by omega,hRelation⟩

private theorem small_f_finish_one_low (f a d b : Nat)
    (hD : 7≤d ∧ d≤9) (hB : b≤1)
    (hAD : a=d) (hMap : f+3=a+9*b) :
    (f=4 ∨ f=5 ∨ f=6 ∨ f=13 ∨ f=14 ∨ f=15) ∧ f+3=d+9*b := by
  have hRelation : f+3=d+9*b := by omega
  exact ⟨by omega,hRelation⟩

private theorem small_f_finish_one_high (f a d b : Nat)
    (hD : 10≤d ∧ d≤11) (hB : b≤1)
    (hAD : a+2=d) (hMap : f+4=a+9*b) :
    (f=4 ∨ f=5 ∨ f=13 ∨ f=14) ∧ f+6=d+9*b := by
  have hRelation : f+6=d+9*b := by omega
  exact ⟨by omega,hRelation⟩

private theorem scalar_three_growing_fourteen_fifteen_next_corridor
    (d_x1 f_x0 f_l0 f_r0 f_x1 f_l1 f_r1 f_l2 f_r2 a_x0 a_l0 a_r0 a_x1 a_l1 a_r1 a_l2 a_r2 e_x0 e_l0 e_r0 e_x1 e_l1 e_r1 e_l2 e_r2 : Nat)
    (_hFI : ScalarColumn (f_x0) (f_l0) (f_l1) (f_r0) (f_r1))
    (hFNext : ScalarColumn (f_x1) (f_l1) (f_l2) (f_r1) (f_r2))
    (_hAI : ScalarColumn (a_x0) (a_l0) (a_l1) (a_r0) (a_r1))
    (hANext : ScalarColumn (a_x1) (a_l1) (a_l2) (a_r1) (a_r2))
    (_hEI : ScalarColumn (e_x0) (e_l0) (e_l1) (e_r0) (e_r1))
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
  rcases hNextLow with ⟨hFL1,hAL1,hEL1⟩
  rcases hBack with ⟨hFR0,hAR0,hER0⟩
  rcases hCurrent with hFourteen | hFifteen
  · rcases hFourteen with ⟨hF0,hA0,hE0⟩
    have hBounds := hDBounds.1 hF0
    have hFMapReduced := small_f_map_14 f_x1 a_x1 f_l2 f_r1
      (by simpa only [hFR0,hF0,hFL1] using hFMap)
    rcases small_f_a_bounds_5_1 f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
        (by simpa only [hFL1] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1] using hFNext.2.2.2.2.2.2.1) hFMapReduced with ⟨hAPos,hAUpper⟩
    have hAMapReduced : e_x1+10*a_l2=a_x1+4+a_r1 := by
      simpa only [hAR0,hA0,hAL1,Nat.add_zero] using hAMap
    have hEMapReduced := small_e_map_14 e_x1 d_x1 e_l2 e_r1
      (by simpa only [hER0,hE0,hEL1] using hEMap)
    rcases small_ae_4_ports a_x1 e_x1 d_x1 a_l2 a_r1 a_r2 e_l2 e_r1 e_r2
        hAPos hAUpper hANext.2.2.2.1 hANext.2.2.2.2.1 hENext.2.2.2.1
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.1)
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.2.1)
        hANext.2.2.2.2.2.2.2.1 hANext.2.2.2.2.2.2.2.2 hENext.2.2.2.2.2.2.2.2
        hAMapReduced hEMapReduced hBounds
      with ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hAD,hED⟩
    have hFC := small_corridor_f_same_bits f_x1 a_x1 f_l2 f_r1 f_r2 5 1
      ⟨hALower,hAUpperFinal⟩ hFNext.2.2.2.1 hFNext.2.2.2.2.1 (by decide) (by decide)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1)
      hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2 hFMapReduced
    have hFRelation := small_corridor_f_relation f_x1 a_x1 f_l2 f_r1 5 hFC hFMapReduced
    rcases small_f_finish_fourteen f_x1 a_x1 d_x1 f_r1 hBounds hFNext.2.2.2.1
        hAD hFRelation with ⟨hFValues,hFD⟩
    refine ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hFC,?_,?_⟩
    · intro _
      exact ⟨hFValues,hAD,hED,hFD⟩
    · intro hOther
      have hImpossible : (14:Nat)=15 := hF0.symm.trans hOther
      cases hImpossible
  · rcases hFifteen with ⟨hF0,hA0,hE0⟩
    have hBounds := hDBounds.2 hF0
    have hFMapReduced := small_f_map_15 f_x1 a_x1 f_l2 f_r1
      (by simpa only [hFR0,hF0,hFL1] using hFMap)
    rcases small_f_a_bounds_6_1 f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
        (by simpa only [hFL1] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1] using hFNext.2.2.2.2.2.2.1) hFMapReduced with ⟨hAPos,hAUpper⟩
    have hAMapReduced : e_x1+10*a_l2=a_x1+5+a_r1 := by
      simpa only [hAR0,hA0,hAL1,Nat.add_zero] using hAMap
    have hEMapReduced := small_e_map_15 e_x1 d_x1 e_l2 e_r1
      (by simpa only [hER0,hE0,hEL1] using hEMap)
    rcases small_ae_5_ports a_x1 e_x1 d_x1 a_l2 a_r1 a_r2 e_l2 e_r1 e_r2
        hAPos hAUpper hANext.2.2.2.1 hANext.2.2.2.2.1 hENext.2.2.2.1
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.1)
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.2.1)
        hANext.2.2.2.2.2.2.2.1 hANext.2.2.2.2.2.2.2.2 hENext.2.2.2.2.2.2.2.2
        hAMapReduced hEMapReduced hBounds
      with ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hAD,hED⟩
    have hFC := small_corridor_f_same_bits f_x1 a_x1 f_l2 f_r1 f_r2 6 1
      ⟨hALower,hAUpperFinal⟩ hFNext.2.2.2.1 hFNext.2.2.2.2.1 (by decide) (by decide)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1)
      hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2 hFMapReduced
    have hFRelation := small_corridor_f_relation f_x1 a_x1 f_l2 f_r1 6 hFC hFMapReduced
    rcases small_f_finish_fifteen f_x1 a_x1 d_x1 f_r1 hBounds hFNext.2.2.2.1
        hAD hFRelation with ⟨hFValues,hFD⟩
    refine ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hFC,?_,?_⟩
    · intro hOther
      have hImpossible : (15:Nat)=14 := hF0.symm.trans hOther
      cases hImpossible
    · intro _
      exact ⟨hFValues,hAD,hED,hFD⟩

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
    (_hFI : ScalarColumn (f_x0) (f_l0) (f_l1) (f_r0) (f_r1))
    (hFNext : ScalarColumn (f_x1) (f_l1) (f_l2) (f_r1) (f_r2))
    (_hAI : ScalarColumn (a_x0) (a_l0) (a_l1) (a_r0) (a_r1))
    (hANext : ScalarColumn (a_x1) (a_l1) (a_l2) (a_r1) (a_r2))
    (_hEI : ScalarColumn (e_x0) (e_l0) (e_l1) (e_r0) (e_r1))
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
  rcases hNextLow with ⟨hFL1,hAL1,hEL1⟩
  rcases hBack with ⟨hAR0,hER0⟩
  rcases hCurrent with hThree | hFour | hTwelve | hThirteen
  · rcases hThree with ⟨hF0,hA0,hE0,hFR0⟩
    have hBounds := hDBounds.1 (Or.inl hF0)
    have hFMapReduced : a_x1+10*f_l2=f_x1+3+f_r1 := by
      simpa only [hFR0,hF0,hFL1,Nat.add_zero] using hFMap
    rcases small_f_a_bounds_3_0 f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1) hFMapReduced with ⟨hAPos,hAUpper⟩
    have hAMapReduced : e_x1+10*a_l2=a_x1+4+a_r1 := by
      simpa only [hAR0,hA0,hAL1,Nat.add_zero] using hAMap
    have hEMapReduced : d_x1+10*e_l2=e_x1+5+e_r1 := by
      simpa only [hER0,hE0,hEL1,Nat.add_zero] using hEMap
    rcases small_ae_4_ports a_x1 e_x1 d_x1 a_l2 a_r1 a_r2 e_l2 e_r1 e_r2
        hAPos hAUpper hANext.2.2.2.1 hANext.2.2.2.2.1 hENext.2.2.2.1
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.1)
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.2.1)
        hANext.2.2.2.2.2.2.2.1 hANext.2.2.2.2.2.2.2.2 hENext.2.2.2.2.2.2.2.2
        hAMapReduced hEMapReduced hBounds
      with ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hAD,hED⟩
    have hFC := small_corridor_f_same_bits f_x1 a_x1 f_l2 f_r1 f_r2 3 0
      ⟨hALower,hAUpperFinal⟩ hFNext.2.2.2.1 hFNext.2.2.2.2.1 (by decide) (by decide)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1)
      hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2 hFMapReduced
    have hFRelation := small_corridor_f_relation f_x1 a_x1 f_l2 f_r1 3 hFC hFMapReduced
    rcases small_f_finish_one_low f_x1 a_x1 d_x1 f_r1 hBounds hFNext.2.2.2.1
        hAD hFRelation with ⟨hFValues,hFD⟩
    refine ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hFC,?_,?_⟩
    · intro _
      exact ⟨hFValues,hAD,hED,hFD⟩
    · intro hOther
      rcases hOther with hSmall | hLarge
      · have hImpossible : (3:Nat)=4 := hF0.symm.trans hSmall
        cases hImpossible
      · have hImpossible : (3:Nat)=13 := hF0.symm.trans hLarge
        cases hImpossible
  · rcases hFour with ⟨hF0,hA0,hE0,hFR0⟩
    have hBounds := hDBounds.2 (Or.inl hF0)
    have hFMapReduced : a_x1+10*f_l2=f_x1+4+f_r1 := by
      simpa only [hFR0,hF0,hFL1,Nat.add_zero] using hFMap
    rcases small_f_a_bounds_4_0 f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1) hFMapReduced with ⟨hAPos,hAUpper⟩
    have hAMapReduced : e_x1+10*a_l2=a_x1+5+a_r1 := by
      simpa only [hAR0,hA0,hAL1,Nat.add_zero] using hAMap
    have hEMapReduced : d_x1+10*e_l2=e_x1+6+e_r1 := by
      simpa only [hER0,hE0,hEL1,Nat.add_zero] using hEMap
    rcases small_ae_5_ports a_x1 e_x1 d_x1 a_l2 a_r1 a_r2 e_l2 e_r1 e_r2
        hAPos hAUpper hANext.2.2.2.1 hANext.2.2.2.2.1 hENext.2.2.2.1
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.1)
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.2.1)
        hANext.2.2.2.2.2.2.2.1 hANext.2.2.2.2.2.2.2.2 hENext.2.2.2.2.2.2.2.2
        hAMapReduced hEMapReduced hBounds
      with ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hAD,hED⟩
    have hFC := small_corridor_f_same_bits f_x1 a_x1 f_l2 f_r1 f_r2 4 0
      ⟨hALower,hAUpperFinal⟩ hFNext.2.2.2.1 hFNext.2.2.2.2.1 (by decide) (by decide)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1)
      hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2 hFMapReduced
    have hFRelation := small_corridor_f_relation f_x1 a_x1 f_l2 f_r1 4 hFC hFMapReduced
    rcases small_f_finish_one_high f_x1 a_x1 d_x1 f_r1 hBounds hFNext.2.2.2.1
        hAD hFRelation with ⟨hFValues,hFD⟩
    refine ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hFC,?_,?_⟩
    · intro hOther
      rcases hOther with hSmall | hLarge
      · have hImpossible : (4:Nat)=3 := hF0.symm.trans hSmall
        cases hImpossible
      · have hImpossible : (4:Nat)=12 := hF0.symm.trans hLarge
        cases hImpossible
    · intro _
      exact ⟨hFValues,hAD,hED,hFD⟩
  · rcases hTwelve with ⟨hF0,hA0,hE0,hFR0⟩
    have hBounds := hDBounds.1 (Or.inr hF0)
    have hFMapReduced := small_f_map_12 f_x1 a_x1 f_l2 f_r1
      (by simpa only [hFR0,hF0,hFL1] using hFMap)
    rcases small_f_a_bounds_3_1 f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1) hFMapReduced with ⟨hAPos,hAUpper⟩
    have hAMapReduced : e_x1+10*a_l2=a_x1+4+a_r1 := by
      simpa only [hAR0,hA0,hAL1,Nat.add_zero] using hAMap
    have hEMapReduced : d_x1+10*e_l2=e_x1+5+e_r1 := by
      simpa only [hER0,hE0,hEL1,Nat.add_zero] using hEMap
    rcases small_ae_4_ports a_x1 e_x1 d_x1 a_l2 a_r1 a_r2 e_l2 e_r1 e_r2
        hAPos hAUpper hANext.2.2.2.1 hANext.2.2.2.2.1 hENext.2.2.2.1
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.1)
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.2.1)
        hANext.2.2.2.2.2.2.2.1 hANext.2.2.2.2.2.2.2.2 hENext.2.2.2.2.2.2.2.2
        hAMapReduced hEMapReduced hBounds
      with ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hAD,hED⟩
    have hFC := small_corridor_f_same_bits f_x1 a_x1 f_l2 f_r1 f_r2 3 1
      ⟨hALower,hAUpperFinal⟩ hFNext.2.2.2.1 hFNext.2.2.2.2.1 (by decide) (by decide)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1)
      hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2 hFMapReduced
    have hFRelation := small_corridor_f_relation f_x1 a_x1 f_l2 f_r1 3 hFC hFMapReduced
    rcases small_f_finish_one_low f_x1 a_x1 d_x1 f_r1 hBounds hFNext.2.2.2.1
        hAD hFRelation with ⟨hFValues,hFD⟩
    refine ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hFC,?_,?_⟩
    · intro _
      exact ⟨hFValues,hAD,hED,hFD⟩
    · intro hOther
      rcases hOther with hSmall | hLarge
      · have hImpossible : (12:Nat)=4 := hF0.symm.trans hSmall
        cases hImpossible
      · have hImpossible : (12:Nat)=13 := hF0.symm.trans hLarge
        cases hImpossible
  · rcases hThirteen with ⟨hF0,hA0,hE0,hFR0⟩
    have hBounds := hDBounds.2 (Or.inr hF0)
    have hFMapReduced := small_f_map_13 f_x1 a_x1 f_l2 f_r1
      (by simpa only [hFR0,hF0,hFL1] using hFMap)
    rcases small_f_a_bounds_4_1 f_x1 a_x1 f_l2 f_r1 hFNext.2.2.2.1
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
        (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1) hFMapReduced with ⟨hAPos,hAUpper⟩
    have hAMapReduced : e_x1+10*a_l2=a_x1+5+a_r1 := by
      simpa only [hAR0,hA0,hAL1,Nat.add_zero] using hAMap
    have hEMapReduced : d_x1+10*e_l2=e_x1+6+e_r1 := by
      simpa only [hER0,hE0,hEL1,Nat.add_zero] using hEMap
    rcases small_ae_5_ports a_x1 e_x1 d_x1 a_l2 a_r1 a_r2 e_l2 e_r1 e_r2
        hAPos hAUpper hANext.2.2.2.1 hANext.2.2.2.2.1 hENext.2.2.2.1
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.1)
        (by simpa only [hAL1,Nat.add_zero] using hANext.2.2.2.2.2.2.1)
        hANext.2.2.2.2.2.2.2.1 hANext.2.2.2.2.2.2.2.2 hENext.2.2.2.2.2.2.2.2
        hAMapReduced hEMapReduced hBounds
      with ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hAD,hED⟩
    have hFC := small_corridor_f_same_bits f_x1 a_x1 f_l2 f_r1 f_r2 4 1
      ⟨hALower,hAUpperFinal⟩ hFNext.2.2.2.1 hFNext.2.2.2.2.1 (by decide) (by decide)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFL1,hFR0] using hFNext.2.2.2.2.2.2.1)
      hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2 hFMapReduced
    have hFRelation := small_corridor_f_relation f_x1 a_x1 f_l2 f_r1 4 hFC hFMapReduced
    rcases small_f_finish_one_high f_x1 a_x1 d_x1 f_r1 hBounds hFNext.2.2.2.1
        hAD hFRelation with ⟨hFValues,hFD⟩
    refine ⟨hALower,hAUpperFinal,hELower,hEUpper,hAR1,hER1,hAL2,hEL2,hFC,?_,?_⟩
    · intro hOther
      rcases hOther with hSmall | hLarge
      · have hImpossible : (13:Nat)=3 := hF0.symm.trans hSmall
        cases hImpossible
      · have hImpossible : (13:Nat)=12 := hF0.symm.trans hLarge
        cases hImpossible
    · intro _
      exact ⟨hFValues,hAD,hED,hFD⟩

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
