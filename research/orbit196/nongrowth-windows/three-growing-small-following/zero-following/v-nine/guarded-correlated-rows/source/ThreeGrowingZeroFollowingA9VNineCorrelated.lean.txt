import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineGuarded

/-!
SOURCE_ONLY_UNCOMPILED.
Distinct A9/V9 correlated successor of the exact full58 guarded parent.
The complete parent conclusion is retained. At T=i+3, the SAME Q growing
equation selects (Q,S)=(1,9) or (10,9); the preceding SAME maps then give
(D,U,R,Q,S)=(12,5,10,1,9) or (13,7,14,10,9), with exact next carry ports.
F9 translations remain conditional. No extra caller room, residue,
realization, first-hit, or following-guard premise is added.
The parent source is used as a source-only dependency pending its
independent review and downstream compilation.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated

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

private theorem small_nine_eighteen_false (x : Nat)
    (_h9 : x=9) (_h18 : x=18) : False := by
  omega

private theorem small_nine_two_false (x : Nat)
    (_h9 : x=9) (_h2 : x=2) : False := by
  omega

private theorem small_low_zero (x c : Nat)
    (_hX : x≤9) (_hLow : 10*c≤x+0) : c=0 := by
  omega

private theorem small_large_low_one (x l c : Nat)
    (_hX : 10≤x) (_hBit : c≤1)
    (_hUpper : x+l≤10*c+9) : c=1 := by
  omega

private theorem small_large_back_one (x b n : Nat)
    (_hX : 10≤x) (_hBit : b≤1)
    (_hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem scalar_d_u_window (x y c b : Nat)
    (hD : x=12 ∨ x=13) (hB : b≤1)
    (hLow : 10*c≤x+0) (hUpper : x+0≤10*c+9)
    (hMap : y+10*(c+1)=2*x+0+b) :
    c=1 ∧ 4≤y ∧ y≤7 := by
  rcases hD with hTwelve | hThirteen <;> omega

private theorem scalar_reflected_one_next (z c b : Nat)
    (hB : b≤1) (hC : c≤1)
    (hBack : 10*1≤z+b) (hUpper : z+1≤10*c+9) :
    c=1 := by
  omega

private theorem scalar_q_guarded_rows (w z c b n : Nat)
    (hC : c≤1) (hB : b≤1) (hN : n≤1)
    (hLow : 10*c≤w+1) (hUpper : w+1≤10*c+9)
    (hBackLow : 10*b≤w+n) (hBackUpper : w+n≤10*b+9)
    (hMap : z+10*(c+1)=w+17+1+b)
    (hAllowed : z=0 ∨ z=1 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=9) :
    (w=1 ∧ z=9 ∧ c=0 ∧ b=0) ∨
      (w=10 ∧ z=9 ∧ c=1 ∧ b=1) := by
  rcases hAllowed with hZero | hOne | hFour | hFive | hSix | hNine <;> omega

private theorem scalar_r_for_q_one (z b : Nat) (hB : b≤1)
    (hMap : 1+10*(1+1)=2*z+1+b) :
    z=10 ∧ b=0 := by
  omega

private theorem scalar_r_for_q_ten (z b : Nat) (hB : b≤1)
    (hMap : 10+10*(1+1)=2*z+1+b) :
    z=14 ∧ b=1 := by
  omega

private theorem scalar_u_for_r_ten (y b : Nat) (hB : b≤1)
    (hMap : 10+10*(0+0)=2*y+0+b) :
    y=5 ∧ b=0 := by
  omega

private theorem scalar_u_for_r_fourteen (y b : Nat) (hB : b≤1)
    (hMap : 14+10*(0+0)=2*y+0+b) :
    y=7 ∧ b=0 := by
  omega

private theorem scalar_d_for_u_five (x b : Nat) (hB : b≤1)
    (hMap : 5+10*(1+1)=2*x+0+b) :
    x=12 ∧ b=1 := by
  omega

private theorem scalar_d_for_u_seven (x b : Nat) (hB : b≤1)
    (hMap : 7+10*(1+1)=2*x+0+b) :
    x=13 ∧ b=1 := by
  omega

private theorem scalar_f_three (x : Nat) (hMap : 12=x+9) :
    x=3 := by
  omega

private theorem scalar_f_four (x : Nat) (hMap : 13=x+9) :
    x=4 := by
  omega

theorem three_growing_zero_following_a9_v_nine_correlated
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
      (carry v (i+3)+backCarry v (L+4) (i+4))) :
    ((d (i+3)=12 ∨ d (i+3)=13) ∧
    (f (i+2)=9 → f (i+3)=3 ∨ f (i+3)=4) ∧
    s (i+1)=9 ∧ s (i+2)=9 ∧
    carry s (i+2)=1 ∧ carry s (i+3)=1 ∧
    backCarry s (L+4) (i+1)=0 ∧ backCarry s (L+4) (i+2)=0 ∧
    backCarry s (L+4) (i+3)=0 ∧ v (i+2)=9 ∧
    carry v (i+2)=1 ∧ carry v (i+3)=1 ∧ s (i+3)≤9 ∧
    v (i+3)+10*carry s (i+4)=
      2*s (i+3)+1+backCarry s (L+4) (i+4) ∧
    ((s (i+3)%5=1 ∧ backCarry s (L+4) (i+4)=1) →
      backCarry v (L+4) (i+4)=0) ∧
    (((s (i+3)=0 ∨ s (i+3)=1) ∧
      1≤v (i+3) ∧ v (i+3)≤4 ∧
      carry s (i+4)=0 ∧ carry v (i+4)=0 ∧
      backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=4 ∧ (v (i+3)=9 ∨ v (i+3)=10) ∧
      carry s (i+4)=0 ∧ carry v (i+4)=1 ∧
      ((backCarry s (L+4) (i+4)=0 ∧
        backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4)) ∨
       (backCarry s (L+4) (i+4)=1 ∧ backCarry v (L+4) (i+3)=1))) ∨
     ((s (i+3)=5 ∨ s (i+3)=6) ∧
      11≤v (i+3) ∧ v (i+3)≤14 ∧
      carry s (i+4)=0 ∧ carry v (i+4)=1 ∧
      backCarry v (L+4) (i+3)=1) ∨
     (s (i+3)=9 ∧ v (i+3)=9 ∧
      carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
      backCarry s (L+4) (i+4)=0 ∧
      backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4)))) ∧
    (s (i+3)=9 ∧ v (i+3)=9 ∧
    carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
    backCarry s (L+4) (i+4)=0 ∧
    backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4) ∧
    carry d (i+4)=1 ∧ backCarry d (L+3) (i+4)=1 ∧
    carry u (i+4)=0 ∧ backCarry u (L+3) (i+4)=0 ∧
    carry r (i+4)=1 ∧
    ((d (i+3)=12 ∧ u (i+3)=5 ∧ r (i+3)=10 ∧ q (i+3)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧ carry q (i+4)=0 ∧
      backCarry q (L+3) (i+3)=0 ∧
      (f (i+2)=9 → f (i+3)=3)) ∨
     (d (i+3)=13 ∧ u (i+3)=7 ∧ r (i+3)=14 ∧ q (i+3)=10 ∧
      backCarry r (L+3) (i+4)=1 ∧ carry q (i+4)=1 ∧
      backCarry q (L+3) (i+3)=1 ∧
      (f (i+2)=9 → f (i+3)=4)))) := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineGuarded.three_growing_zero_following_a9_v_nine_guarded
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard
  refine ⟨hParent,?_⟩
  rcases hParent with
    ⟨hDCases,_hFRange,_hSjNine,_hSKNine,_hSLowK,_hSLowT,
      _hSBackJ,_hSBackK,_hSBackT,_hVKNine,_hVLowK,_hVLowT,
      _hSSmall,_hSMap,_hGuardOne,hProfiles⟩
  have hAllowed : s (i+3)=0 ∨ s (i+3)=1 ∨ s (i+3)=4 ∨
      s (i+3)=5 ∨ s (i+3)=6 ∨ s (i+3)=9 := by
    rcases hProfiles with h01 | h4 | h56 | h9
    · rcases h01.1 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h4.1))
    · rcases h56.1 with h5 | h6
      · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h9.1))))
  have hJoint :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
  rcases hJoint with ⟨hDNine,_hVLow,_hGuard,hAD,hBridge,hRows⟩
  rcases hRows with hA9 | hB
  · rcases hA9 with
      ⟨_hRj,_hQj,_hSj,hRKEighteen,hQKSeventeen,_hSK,
        _hVProfile,hUBT,hRBT,_hDRange,_hFRange⟩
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
    have hUWindow :=
      scalar_d_u_window (d (i+3)) (u (i+3))
        (carry d (i+4)) (backCarry d (L+3) (i+4))
        hDCases hDT.2.2.2.2.1
        (by simpa only [hDLT] using hDT.2.2.2.2.2.1)
        (by simpa only [hDLT] using hDT.2.2.2.2.2.2.1)
        (by simpa only [hDLT,hDBT] using hDMap)
    have hDNext : carry d (i+4)=1 := hUWindow.1
    have hULowNext : carry u (i+4)=0 :=
      small_low_zero (u (i+3)) (carry u (i+4))
        (Nat.le_trans hUWindow.2.2 (by decide))
        (by simpa only [hULT] using hUT.2.2.2.2.2.1)
    have hRNext : carry r (i+4)=1 :=
      scalar_reflected_one_next (r (i+3)) (carry r (i+4))
        (backCarry r (L+3) (i+4))
        hRT.2.2.2.2.1 hRT.2.2.1
        (by simpa only [hRBT] using hRT.2.2.2.2.2.2.2.1)
        (by simpa only [hRLowT] using hRT.2.2.2.2.2.2.1)
    have hQCases :=
      scalar_q_guarded_rows (q (i+3)) (s (i+3)) (carry q (i+4))
        (backCarry q (L+3) (i+3)) (backCarry q (L+3) (i+4))
        hQT.2.2.1 hQT.2.2.2.1 hQT.2.2.2.2.1
        (by simpa only [hQLowT] using hQT.2.2.2.2.2.1)
        (by simpa only [hQLowT] using hQT.2.2.2.2.2.2.1)
        hQT.2.2.2.2.2.2.2.1 hQT.2.2.2.2.2.2.2.2
        (by simpa only [hPred,hQKSeventeen,hQLowT,hQBackK] using hQMap)
        hAllowed
    have hSNine : s (i+3)=9 :=
      hQCases.elim (fun h => h.2.1) (fun h => h.2.1)
    have hSVProfile : v (i+3)=9 ∧ carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
        backCarry s (L+4) (i+4)=0 ∧
        backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4) := by
      rcases hProfiles with h01 | h4 | h56 | h9
      · rcases h01.1 with h0 | h1
        · exact False.elim ((by decide : (9 : Nat)≠0) (hSNine.symm.trans h0))
        · exact False.elim ((by decide : (9 : Nat)≠1) (hSNine.symm.trans h1))
      · exact False.elim ((by decide : (9 : Nat)≠4) (hSNine.symm.trans h4.1))
      · rcases h56.1 with h5 | h6
        · exact False.elim ((by decide : (9 : Nat)≠5) (hSNine.symm.trans h5))
        · exact False.elim ((by decide : (9 : Nat)≠6) (hSNine.symm.trans h6))
      · exact h9.2
    have hFOffset : f (i+2)=9 → d (i+3)=f (i+3)+9 := by
      intro hNine
      rcases hBridge with hNineBranch | hEighteen
      · exact hAD.symm.trans hNineBranch.2.2.2.2
      · exact False.elim
          (small_nine_eighteen_false (f (i+2)) hNine hEighteen.1)
    rcases hQCases with ⟨hQOne,_hS,hQLowNext,hQBackT⟩ |
      ⟨hQTen,_hS,hQLowNext,hQBackT⟩
    · rcases scalar_r_for_q_one (r (i+3)) (backCarry r (L+3) (i+4))
          hRT.2.2.2.2.1
          (by simpa only [hQOne,hRNext,hRBT,hRLowT] using hRMap) with
        ⟨hRTen,hRBNext⟩
      rcases scalar_u_for_r_ten (u (i+3)) (backCarry u (L+3) (i+4))
          hUT.2.2.2.2.1
          (by simpa only [hRTen,hULowNext,hUBT,hULT] using hUMap) with
        ⟨hUFive,hUBNext⟩
      rcases scalar_d_for_u_five (d (i+3)) (backCarry d (L+3) (i+4))
          hDT.2.2.2.2.1
          (by simpa only [hUFive,hDNext,hDBT,hDLT] using hDMap) with
        ⟨hDTwelve,hDBNext⟩
      refine ⟨hSNine,hSVProfile.1,hSVProfile.2.1,hSVProfile.2.2.1,
        hSVProfile.2.2.2.1,hSVProfile.2.2.2.2,
        hDNext,hDBNext,hULowNext,hUBNext,hRNext,Or.inl ?_⟩
      refine ⟨hDTwelve,hUFive,hRTen,hQOne,hRBNext,hQLowNext,hQBackT,?_⟩
      intro hNine
      exact scalar_f_three (f (i+3))
        (by simpa only [hDTwelve] using hFOffset hNine)
    · rcases scalar_r_for_q_ten (r (i+3)) (backCarry r (L+3) (i+4))
          hRT.2.2.2.2.1
          (by simpa only [hQTen,hRNext,hRBT,hRLowT] using hRMap) with
        ⟨hRFourteen,hRBNext⟩
      rcases scalar_u_for_r_fourteen (u (i+3)) (backCarry u (L+3) (i+4))
          hUT.2.2.2.2.1
          (by simpa only [hRFourteen,hULowNext,hUBT,hULT] using hUMap) with
        ⟨hUSeven,hUBNext⟩
      rcases scalar_d_for_u_seven (d (i+3)) (backCarry d (L+3) (i+4))
          hDT.2.2.2.2.1
          (by simpa only [hUSeven,hDNext,hDBT,hDLT] using hDMap) with
        ⟨hDThirteen,hDBNext⟩
      refine ⟨hSNine,hSVProfile.1,hSVProfile.2.1,hSVProfile.2.2.1,
        hSVProfile.2.2.2.1,hSVProfile.2.2.2.2,
        hDNext,hDBNext,hULowNext,hUBNext,hRNext,Or.inr ?_⟩
      refine ⟨hDThirteen,hUSeven,hRFourteen,hQTen,hRBNext,hQLowNext,hQBackT,?_⟩
      intro hNine
      exact scalar_f_four (f (i+3))
        (by simpa only [hDThirteen] using hFOffset hNine)
  · rcases hB with
      ⟨_hR,_hQ,_hS,_hRN,_hQN,_hSN,hVTwo,_hUB,_hRB,_hDR,_hFR⟩
    exact False.elim (small_nine_two_false (v (i+1)) hVNine hVTwo)

#print axioms three_growing_zero_following_a9_v_nine_correlated

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated
