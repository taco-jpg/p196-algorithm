import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. SAME one-four F13five/fourteen future continuation. New forward29 gives D14twelve/thirteen; growing19 gives D14>=9 and conditional next F choices. The separate existing NongrowingThreeZeroBacksSmall/full18 will exclude the competing D14<=1 frame in consumers; it is not duplicated here.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen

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


private theorem narrow_fifteen_back (b bn : Nat)
    (hb : b≤1) (h : 15+bn≤10*b+9) : b=1 := by
  omega


private theorem narrow_fifteen_lower (s q n b : Nat)
    (hLo : 10*n≤q+1)
    (hMap : s+10*(n+1)=q+15+1+b) : 5≤s := by
  omega


private theorem narrow_sv_exact (s : Nat)
    (hCases : s≤4 ∨ s=9) (hLower : 5≤s) : s=9 := by
  omega


private theorem narrow_sv_finish (v sn vn sbn vbn : Nat)
    (hSB : 9+sbn≤9) (hVB : v+vbn≤9) (hSN : sn≤1)
    (hVLo : 10*vn≤v+1) (hVHi : v+1≤10*vn+9)
    (hMap : v+10*sn=2*9+1+sbn) :
    v=9 ∧ sbn=0 ∧ vbn=0 ∧ sn=1 ∧ vn=1 := by
  omega


private theorem narrow_q_cases (q n b bn : Nat)
    (hn : n≤1) (hb : b≤1) (hbn : bn≤1)
    (hBackLo : 10*b≤q+bn) (hBackHi : q+bn≤10*b+9)
    (hMap : 9+10*(n+1)=q+15+1+b) :
    (q=3 ∧ b=0 ∧ n=0) ∨ (q=12 ∧ b=1 ∧ n=1) := by
  have hnCases : n=0 ∨ n=1 := by omega
  rcases hnCases with hZero | hOne <;> omega


private theorem narrow_previous_nine (b : Nat)
    (h : 9+b≤9) : b=0 := by
  omega


private theorem narrow_column_upper (x b : Nat)
    (h : x+b≤9) : x≤9 := by
  omega


private theorem narrow_small_low (x n : Nat)
    (hUpper : x≤9) (hLo : 10*n≤x) : n=0 := by
  omega


private theorem narrow_a_map (x y n b p l bn : Nat)
    (hMap : y+10*(n+b)=x+p+l+bn)
    (hn : n=0) (hb : b=0) (hp : p=9) (hl : l=0) (hbn : bn=0) :
    y=x+9 := by
  omega


private theorem narrow_r_3 (r n b : Nat)
    (hn : n≤1) (hb : b≤1) (hBack : 10≤r+b)
    (_hHi : r≤10*n+9) (hMap : 3+10*(n+1)=2*r+b) :
    r=11 ∧ n=1 ∧ b=1 := by
  omega

private theorem narrow_r_12 (r n b : Nat)
    (hn : n≤1) (hb : b≤1) (_hBack : 10≤r+b)
    (hHi : r≤10*n+9) (hMap : 12+10*(n+1)=2*r+b) :
    r=16 ∧ n=1 ∧ b=0 := by
  omega

private theorem narrow_u_11 (u n b : Nat)
    (hb : b≤1) (hBack : u+b≤9) (hMap : 11+10*n=2*u+b) :
    u=5 ∧ n=0 ∧ b=1 := by
  omega

private theorem narrow_u_16 (u n b : Nat)
    (hb : b≤1) (hBack : u+b≤9) (hMap : 16+10*n=2*u+b) :
    u=8 ∧ n=0 ∧ b=0 := by
  omega

private theorem narrow_d_5_high (d n b : Nat)
    (hn : n≤1) (hb : b≤1) (hBack : 10≤d+b)
    (_hHi : d+1≤10*n+9) (hMap : 5+10*(n+1)=2*d+1+b) :
    d=12 ∧ n=1 ∧ b=0 := by
  omega

private theorem narrow_d_8_high (d n b : Nat)
    (hn : n≤1) (hb : b≤1) (hBack : 10≤d+b)
    (_hHi : d+1≤10*n+9) (hMap : 8+10*(n+1)=2*d+1+b) :
    d=13 ∧ n=1 ∧ b=1 := by
  omega

private theorem narrow_five_fourteen_lower (x a n b p l pb : Nat)
    (hMap : a+10*(n+pb)=x+p+l+b) (hLo : 10*n≤x+l)
    (hPrev : (p=5 ∧ pb=0 ∧ l=0) ∨ (p=14 ∧ pb=1 ∧ l=1)) :
    4≤a := by
  rcases hPrev with hFive | hFourteen <;> omega

private theorem narrow_e_five_finish (a e d n b bn : Nat)
    (hA : 4≤a) (hE : e=a+9) (hn : n≤1) (hb : b≤1)
    (hHi : e+1≤10*n+9) (hBackHi : e+bn≤10*b+9)
    (hMap : d+10*(n+1)=e+14+1+b) :
    9≤d ∧ a+5=d ∧ b=1 ∧ n=1 := by
  omega

private theorem narrow_a_seven_eight (a d : Nat)
    (hA : a+5=d) (hD : d=12 ∨ d=13) : a=7 ∨ a=8 := by
  omega

private theorem narrow_five_fourteen_next (a x n b bn p l pb : Nat)
    (hA : a=7 ∨ a=8) (_hn : n≤1) (hb : b≤1) (hbn : bn≤1)
    (hLo : 10*n≤x+l) (hHi : x+l≤10*n+9)
    (hBackLo : 10*b≤x+bn) (hBackHi : x+bn≤10*b+9)
    (hMap : a+10*(n+pb)=x+p+l+b)
    (hPrev : (p=5 ∧ pb=0 ∧ l=0) ∨ (p=14 ∧ pb=1 ∧ l=1)) :
    (x=2 ∨ x=3 ∨ x=11 ∨ x=12) ∧ n=b := by
  rcases hPrev with hFive | hFourteen <;>
    rcases hA with hSeven | hEight <;> omega

theorem after_fifteen_nine_twelve_thirteen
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
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=0 ∧
      carry q i=1 ∧ carry s i=1 ∧ carry v i=1)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=1 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0) :
    s i=9 ∧ v i=9 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=1 ∧
    carry s (i+1)=1 ∧ carry v (i+1)=1 ∧
    ((d i=12 ∧ u i=5 ∧ r i=11 ∧ q i=3 ∧
      backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧
      backCarry q N i=0 ∧ carry q (i+1)=0) ∨
     (d i=13 ∧ u i=8 ∧ r i=16 ∧ q i=12 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧
      backCarry q N i=1 ∧ carry q (i+1)=1)) := by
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
  rcases hLow with ⟨hLD,hLU,hLR,hLQ,hLS,hLV⟩
  rcases hBack with ⟨hBD,hBU,hBR,hBS,hBV⟩
  have hDBackLower : 10≤d i+backCarry d N (i+1) := by
    simpa only [hBD,Nat.mul_one] using hDI.2.2.2.2.2.2.2.1
  have hDHi : d i+1≤10*carry d (i+1)+9 := by
    simpa only [hLD] using hDI.2.2.2.2.2.2.1
  have hUBackUpper := narrow_zero_back_upper (u i) (backCarry u N i)
    (backCarry u N (i+1)) hBU hUI.2.2.2.2.2.2.2.2
  have hSBackUpper := narrow_zero_back_upper (s i) (backCarry s (N+1) i)
    (backCarry s (N+1) (i+1)) hBS hSI.2.2.2.2.2.2.2.2
  have hVBackUpper := narrow_zero_back_upper (v i) (backCarry v (N+1) i)
    (backCarry v (N+1) (i+1)) hBV hVI.2.2.2.2.2.2.2.2
  have hSLo : 10*carry s (i+1)≤s i+1 := by
    simpa only [hLS] using hSI.2.2.2.2.2.1
  have hSHi : s i+1≤10*carry s (i+1)+9 := by
    simpa only [hLS] using hSI.2.2.2.2.2.2.1
  have hSMapSmall : v i+10*carry s (i+1)=2*s i+1+backCarry s (N+1) (i+1) := by
    simpa only [hBS,hLS,Nat.add_zero] using hSMap
  have hSLocal := narrow_sv_cases (s i) (v i) (carry s (i+1))
    (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
    hSI.2.2.1 hSBackUpper hVBackUpper hSLo hSHi hSMapSmall
  have hQPreviousBack := narrow_fifteen_back (backCarry q N (i-1))
    (backCarry q N i) hQPreviousBounds.2.2.2.1
    (by simpa only [hQPrev] using hQPreviousBounds.2.2.2.2.2.2.2.2)
  have hQMapSmall : s i+10*(carry q (i+1)+1)=q i+15+1+backCarry q N i := by
    simpa only [hQPrev,hLQ,hQPreviousBack] using hQMap
  have hQLo : 10*carry q (i+1)≤q i+1 := by
    simpa only [hLQ] using hQI.2.2.2.2.2.1
  have hSLower := narrow_fifteen_lower (s i) (q i) (carry q (i+1))
    (backCarry q N i) hQLo hQMapSmall
  have hSExact := narrow_sv_exact (s i) hSLocal hSLower
  have hVLo : 10*carry v (i+1)≤v i+1 := by
    simpa only [hLV] using hVI.2.2.2.2.2.1
  have hVHi : v i+1≤10*carry v (i+1)+9 := by
    simpa only [hLV] using hVI.2.2.2.2.2.2.1
  have hSV := narrow_sv_finish (v i) (carry s (i+1)) (carry v (i+1))
    (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
    (by simpa only [hSExact] using hSBackUpper)
    hVBackUpper hSI.2.2.1 hVLo hVHi
    (by simpa only [hSExact] using hSMapSmall)
  have hQCases := narrow_q_cases (q i) (carry q (i+1)) (backCarry q N i)
    (backCarry q N (i+1)) hQI.2.2.1 hQI.2.2.2.1 hQI.2.2.2.2.1
    hQI.2.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.2
    (by simpa only [hSExact] using hQMapSmall)
  have hRBackLower : 10≤r i+backCarry r N (i+1) := by
    simpa only [hBR,Nat.mul_one] using hRI.2.2.2.2.2.2.2.1
  have hRHi : r i≤10*carry r (i+1)+9 := by
    simpa only [hLR,Nat.add_zero] using hRI.2.2.2.2.2.2.1
  have hRMapSmall : q i+10*(carry r (i+1)+1)=2*r i+backCarry r N (i+1) := by
    simpa only [hBR,hLR,Nat.add_zero] using hRMap
  have hUMapSmall : r i+10*carry u (i+1)=2*u i+backCarry u N (i+1) := by
    simpa only [hBU,hLU,Nat.add_zero] using hUMap
  have hDMapSmall : u i+10*(carry d (i+1)+1)=2*d i+1+backCarry d N (i+1) := by
    simpa only [hBD,hLD] using hDMap
  rcases hQCases with hThree | hTwelve
  · have hR := narrow_r_3 (r i) (carry r (i+1)) (backCarry r N (i+1))
      hRI.2.2.1 hRI.2.2.2.2.1 hRBackLower hRHi
      (by simpa only [hThree.1] using hRMapSmall)
    have hU := narrow_u_11 (u i) (carry u (i+1)) (backCarry u N (i+1))
      hUI.2.2.2.2.1 hUBackUpper
      (by simpa only [hR.1] using hUMapSmall)
    have hD := narrow_d_5_high (d i) (carry d (i+1)) (backCarry d N (i+1))
      hDI.2.2.1 hDI.2.2.2.2.1 hDBackLower hDHi
      (by simpa only [hU.1] using hDMapSmall)
    exact ⟨hSExact,hSV.1,hSV.2.1,hSV.2.2.1,hD.2.1,hU.2.1,hR.2.1,
      hSV.2.2.2.1,hSV.2.2.2.2,
      Or.inl ⟨hD.1,hU.1,hR.1,hThree.1,hD.2.2,hU.2.2,hR.2.2,hThree.2.1,hThree.2.2⟩⟩
  · have hR := narrow_r_12 (r i) (carry r (i+1)) (backCarry r N (i+1))
      hRI.2.2.1 hRI.2.2.2.2.1 hRBackLower hRHi
      (by simpa only [hTwelve.1] using hRMapSmall)
    have hU := narrow_u_16 (u i) (carry u (i+1)) (backCarry u N (i+1))
      hUI.2.2.2.2.1 hUBackUpper
      (by simpa only [hR.1] using hUMapSmall)
    have hD := narrow_d_8_high (d i) (carry d (i+1)) (backCarry d N (i+1))
      hDI.2.2.1 hDI.2.2.2.2.1 hDBackLower hDHi
      (by simpa only [hU.1] using hDMapSmall)
    exact ⟨hSExact,hSV.1,hSV.2.1,hSV.2.2.1,hD.2.1,hU.2.1,hR.2.1,
      hSV.2.2.2.1,hSV.2.2.2.2,
      Or.inr ⟨hD.1,hU.1,hR.1,hTwelve.1,hD.2.2,hU.2.2,hR.2.2,hTwelve.2.1,hTwelve.2.2⟩⟩


theorem three_growing_five_fourteen_next_corridor
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=5 ∧ backCarry f L i=0 ∧ carry f (i+1)=0) ∨
      (f i=14 ∧ backCarry f L i=1 ∧ carry f (i+1)=1))
    (hAEPrevious : a i=9 ∧ e i=14 ∧
      backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1)
    (hNextLow : carry a (i+1)=0 ∧ carry e (i+1)=1) :
    9≤d (i+1) ∧ a (i+1)+5=d (i+1) ∧
    4≤a (i+1) ∧ a (i+1)≤9 ∧ e (i+1)=a (i+1)+9 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    ((d (i+1)=12 ∨ d (i+1)=13) →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=11 ∨ f (i+1)=12) ∧
      (a (i+1)=7 ∨ a (i+1)=8) ∧
      carry f (i+2)=backCarry f L (i+1)) := by
  have hiA : i<L+1 := by omega
  have hiANext : i+1<L+1 := by omega
  have hiENext : i+1<L+2 := by omega
  have hiNextPos : 0<i+1 := by omega
  have hPred : (i+1)-1=i := by omega
  have hFNext := column_constraints f L (i+1) hf hRoom
  change f (i+1)≤18 ∧ carry f (i+1)≤1 ∧ carry f (i+2)≤1 ∧
    backCarry f L (i+1)≤1 ∧ backCarry f L (i+2)≤1 ∧
    10*carry f (i+2)≤f (i+1)+carry f (i+1) ∧
    f (i+1)+carry f (i+1)≤10*carry f (i+2)+9 ∧
    10*backCarry f L (i+1)≤f (i+1)+backCarry f L (i+2) ∧
    f (i+1)+backCarry f L (i+2)≤10*backCarry f L (i+1)+9 at hFNext
  have hAI := column_constraints a (L+1) i ha hiA
  have hANext := column_constraints a (L+1) (i+1) ha hiANext
  change a (i+1)≤18 ∧ carry a (i+1)≤1 ∧ carry a (i+2)≤1 ∧
    backCarry a (L+1) (i+1)≤1 ∧ backCarry a (L+1) (i+2)≤1 ∧
    10*carry a (i+2)≤a (i+1)+carry a (i+1) ∧
    a (i+1)+carry a (i+1)≤10*carry a (i+2)+9 ∧
    10*backCarry a (L+1) (i+1)≤a (i+1)+backCarry a (L+1) (i+2) ∧
    a (i+1)+backCarry a (L+1) (i+2)≤10*backCarry a (L+1) (i+1)+9 at hANext
  have hENext := column_constraints e (L+2) (i+1) he hiENext
  change e (i+1)≤18 ∧ carry e (i+1)≤1 ∧ carry e (i+2)≤1 ∧
    backCarry e (L+2) (i+1)≤1 ∧ backCarry e (L+2) (i+2)≤1 ∧
    10*carry e (i+2)≤e (i+1)+carry e (i+1) ∧
    e (i+1)+carry e (i+1)≤10*carry e (i+2)+9 ∧
    10*backCarry e (L+2) (i+1)≤e (i+1)+backCarry e (L+2) (i+2) ∧
    e (i+1)+backCarry e (L+2) (i+2)≤10*backCarry e (L+2) (i+1)+9 at hENext
  have hFMap := growing_balance f L (i+1) hf hiNextPos hRoom hFG
  rw [hFA,hPred] at hFMap
  change a (i+1)+10*(carry f (i+2)+backCarry f L i)=
    f (i+1)+f i+carry f (i+1)+backCarry f L (i+1) at hFMap
  have hAMap := growing_balance a (L+1) (i+1) ha hiNextPos hiANext hAG
  rw [hAE,hPred] at hAMap
  change e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=
    a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1) at hAMap
  have hEMap := growing_balance e (L+2) (i+1) he hiNextPos hiENext hEG
  rw [hED,hPred] at hEMap
  change d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=
    e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1) at hEMap
  have hABackNext := narrow_previous_nine (backCarry a (L+1) (i+1))
    (by simpa only [hAEPrevious.1,hAEPrevious.2.2.1,Nat.mul_zero,Nat.zero_add]
      using hAI.2.2.2.2.2.2.2.2)
  have hAUpper := narrow_column_upper (a (i+1)) (backCarry a (L+1) (i+2))
    (by simpa only [hABackNext,Nat.mul_zero,Nat.zero_add]
      using hANext.2.2.2.2.2.2.2.2)
  have hALower := narrow_five_fourteen_lower (f (i+1)) (a (i+1))
    (carry f (i+2)) (backCarry f L (i+1)) (f i) (carry f (i+1))
    (backCarry f L i) hFMap hFNext.2.2.2.2.2.1 hCurrent
  have hALowNext := narrow_small_low (a (i+1)) (carry a (i+2)) hAUpper
    (by simpa only [hNextLow.1,Nat.add_zero] using hANext.2.2.2.2.2.1)
  have hEExact := narrow_a_map (a (i+1)) (e (i+1)) (carry a (i+2))
    (backCarry a (L+1) i) (a i) (carry a (i+1)) (backCarry a (L+1) (i+1))
    hAMap hALowNext hAEPrevious.2.2.1 hAEPrevious.1 hNextLow.1 hABackNext
  have hFinish := narrow_e_five_finish (a (i+1)) (e (i+1)) (d (i+1))
    (carry e (i+2)) (backCarry e (L+2) (i+1)) (backCarry e (L+2) (i+2))
    hALower hEExact hENext.2.2.1 hENext.2.2.2.1
    (by simpa only [hNextLow.2] using hENext.2.2.2.2.2.2.1)
    hENext.2.2.2.2.2.2.2.2
    (by simpa only [hAEPrevious.2.1,hAEPrevious.2.2.2,hNextLow.2] using hEMap)
  refine ⟨hFinish.1,hFinish.2.1,hALower,hAUpper,hEExact,hABackNext,
    hFinish.2.2.1,hALowNext,hFinish.2.2.2,?_⟩
  intro hDOptions
  have hAOptions := narrow_a_seven_eight (a (i+1)) (d (i+1)) hFinish.2.1 hDOptions
  have hFOptions := narrow_five_fourteen_next (a (i+1)) (f (i+1))
    (carry f (i+2)) (backCarry f L (i+1)) (backCarry f L (i+2))
    (f i) (carry f (i+1)) (backCarry f L i)
    hAOptions hFNext.2.2.1 hFNext.2.2.2.1 hFNext.2.2.2.2.1
    hFNext.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.1
    hFNext.2.2.2.2.2.2.2.1 hFNext.2.2.2.2.2.2.2.2
    hFMap hCurrent
  exact ⟨hFOptions.1,hAOptions,hFOptions.2⟩


#print axioms after_fifteen_nine_twelve_thirteen
#print axioms three_growing_five_fourteen_next_corridor
end P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen
