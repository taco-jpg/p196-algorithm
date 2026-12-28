import P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement

/-!
SOURCE_ONLY_UNCOMPILED.
A SAME-history successor inverse relation from all literal47 predecessor/future
hypotheses. This is an additive conditional port theorem, not an A/B/C exclusion.
No later residue, following guard, further room, or physical realization is assumed.
The extra room is obtained from the existing full26 supplier.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse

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

private theorem scalar_successor_indices (L i : Nat) (hRoom : i+2<L) :
    i+2<L+1 ∧ i+2<L+2 ∧ 0<i+3 ∧
    i+3<L+1 ∧ i+3<L+2 ∧ (i+3)-1=i+2 := by
  omega

private theorem small_nine_reflected_one (b : Nat)
    (hBit : b≤1) (hLower : 10*1≤9+b) : b=1 := by
  omega

private theorem small_nine_reflected_zero (b : Nat)
    (hUpper : 9+b≤10*0+9) : b=0 := by
  omega

private theorem small_a_lower (a b : Nat)
    (hBit : b≤1) (hLower : 10*1≤a+b) : 9≤a := by
  omega

private theorem small_a_balance (a e c : Nat)
    (hMap : e+10*(c+1)=a+9+0+1) : e+10*c=a := by
  omega

private theorem small_e_balance (e d c : Nat)
    (hMap : d+10*(c+0)=e+9+1+0) : d+10*c=e+10 := by
  omega

private theorem small_successor_inverse (a e d ca ce : Nat)
    (hALower : 9≤a) (hABound : a≤18)
    (hALow : 10*ca≤a) (hAUpper : a≤10*ca+9)
    (hELow : 10*ce≤e+1) (hEUpper : e+1≤10*ce+9)
    (hAE : e+10*ca=a) (hED : d+10*ce=e+10) :
    a=d ∧ 9≤d ∧
    ((a=9 ∧ e=9 ∧ d=9 ∧ ca=0 ∧ ce=1) ∨
     (10≤a ∧ a≤18 ∧ e+10=a ∧ d=e+10 ∧ ca=1 ∧ ce=0)) := by
  by_cases hNine : a=9
  · have hCA : ca=0 := by omega
    have hE : e=9 := by omega
    have hCE : ce=1 := by omega
    have hD : d=9 := by omega
    exact ⟨by omega,by omega,Or.inl ⟨hNine,hE,hD,hCA,hCE⟩⟩
  · have hA : 10≤a := by omega
    have hCA : ca=1 := by omega
    have hESmall : e≤8 := by omega
    have hCE : ce=0 := by omega
    exact ⟨by omega,by omega,
      Or.inr ⟨hA,hABound,by omega,by omega,hCA,hCE⟩⟩

theorem three_growing_zero_following_successor_inverse_ports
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
    (hResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3) :
    a (i+3)=d (i+3) ∧ 9≤d (i+3) ∧
    ((a (i+3)=9 ∧ e (i+3)=9 ∧ d (i+3)=9 ∧
      carry a (i+4)=0 ∧ carry e (i+4)=1) ∨
     (10≤a (i+3) ∧ a (i+3)≤18 ∧ e (i+3)+10=a (i+3) ∧
      d (i+3)=e (i+3)+10 ∧ carry a (i+4)=1 ∧ carry e (i+4)=0)) := by
  have hFurtherRoom : i+2<L :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).2.2
  rcases scalar_successor_indices L i hFurtherRoom with
    ⟨hAKRoom,hEKRoom,hTPositive,hATRoom,hETRoom,hTPred⟩
  rcases P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles.three_growing_zero_following_next_profiles
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero with
    ⟨_hDZero,_hDCases,_hFLowK,_hALowK,_hELowK,
      _hFBack,hABackK,hEBackK,_hProfiles⟩
  rcases P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement.three_growing_zero_following_next_nine_with_future
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue with
    ⟨_hDNine,hANine,hENine,_hFCases,hALowT,hELowT⟩
  have hAK := column_constraints a (L+1) (i+2) ha hAKRoom
  have hEK := column_constraints e (L+2) (i+2) he hEKRoom
  have hAT := column_constraints a (L+1) (i+3) ha hATRoom
  have hET := column_constraints e (L+2) (i+3) he hETRoom
  have hABackT : backCarry a (L+1) (i+3)=1 :=
    small_nine_reflected_one (backCarry a (L+1) (i+3)) hAK.2.2.2.2.1
      (by simpa only [hANine,hABackK] using hAK.2.2.2.2.2.2.2.1)
  have hEBackT : backCarry e (L+2) (i+3)=0 :=
    small_nine_reflected_zero (backCarry e (L+2) (i+3))
      (by simpa only [hENine,hEBackK] using hEK.2.2.2.2.2.2.2.2)
  have hALower : 9≤a (i+3) :=
    small_a_lower (a (i+3)) (backCarry a (L+1) (i+4)) hAT.2.2.2.2.1
      (by simpa only [hABackT] using hAT.2.2.2.2.2.2.2.1)
  have hAMap := growing_balance a (L+1) (i+3) ha hTPositive hATRoom hAG
  rw [hAE (i+3) hATRoom] at hAMap
  have hAMapReduced : e (i+3)+10*carry a (i+4)=a (i+3) :=
    small_a_balance (a (i+3)) (e (i+3)) (carry a (i+4))
      (by simpa only [hTPred,hANine,hALowT,hABackK,hABackT] using hAMap)
  have hEMap := growing_balance e (L+2) (i+3) he hTPositive hETRoom hEG
  rw [hED (i+3) hETRoom] at hEMap
  have hEMapReduced : d (i+3)+10*carry e (i+4)=e (i+3)+10 :=
    small_e_balance (e (i+3)) (d (i+3)) (carry e (i+4))
      (by simpa only [hTPred,hENine,hELowT,hEBackK,hEBackT] using hEMap)
  exact small_successor_inverse
    (a (i+3)) (e (i+3)) (d (i+3)) (carry a (i+4)) (carry e (i+4))
    hALower hAT.1
    (by simpa only [hALowT,Nat.add_zero] using hAT.2.2.2.2.2.1)
    (by simpa only [hALowT,Nat.add_zero] using hAT.2.2.2.2.2.2.1)
    (by simpa only [hELowT] using hET.2.2.2.2.2.1)
    (by simpa only [hELowT] using hET.2.2.2.2.2.2.1)
    hAMapReduced hEMapReduced

#print axioms three_growing_zero_following_successor_inverse_ports

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse
