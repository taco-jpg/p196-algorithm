import P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement

/-!
SOURCE_ONLY_UNCOMPILED.
All literal47 SAME-history hypotheses are retained. Only the existing F-nine
branch gains a strict successor-room fact and the next F-to-A relation.
The F-eighteen branch is preserved without an extra room claim.
No following guard, later residue, global contradiction, or native result is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingFSuccessor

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


private theorem scalar_strict_successor_room (L i : Nat)
    (hRoom : i+2<L) (hNe : i+3≠L) : i+3<L := by
  omega

private theorem scalar_successor_index (i : Nat) :
    0<i+3 ∧ (i+3)-1=i+2 := by
  omega

private theorem small_nine_zero_back (b : Nat)
    (hUpper : 9+b≤10*0+9) : b=0 := by
  omega

private theorem small_zero_back_column_bound (x b : Nat)
    (hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_bounded_low_zero (x c : Nat)
    (hX : x≤9) (hLower : 10*c≤x+0) : c=0 := by
  omega

theorem three_growing_zero_following_nine_successor_f_bridge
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
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ a (i+3)=f (i+3)+9) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) := by
  have hFurtherRoom : i+2<L :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).2.2
  rcases P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement.three_growing_zero_following_next_nine_with_future
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue with
    ⟨_hD,_hA,_hE,hFCases,_hALowNext,_hELowNext⟩
  rcases hFCases with ⟨hFNine,hFBackZero,hFLowZero⟩ | hEighteen
  · have hNotLast : i+3≠L := by
      intro hEq
      have hEndZero : carry f L=0 := by
        simpa only [hEq] using hFLowZero
      exact Nat.one_ne_zero (hFG.symm.trans hEndZero)
    have hStrict : i+3<L :=
      scalar_strict_successor_room L i hFurtherRoom hNotLast
    rcases scalar_successor_index i with ⟨hPositive,hPred⟩
    have hFK := column_constraints f L (i+2) hf hFurtherRoom
    have hFT := column_constraints f L (i+3) hf hStrict
    have hFBackNext : backCarry f L (i+3)=0 :=
      small_nine_zero_back (backCarry f L (i+3))
        (by simpa only [hFNine,hFBackZero] using hFK.2.2.2.2.2.2.2.2)
    have hFBound : f (i+3)≤9 :=
      small_zero_back_column_bound (f (i+3)) (backCarry f L (i+4))
        (by simpa only [hFBackNext] using hFT.2.2.2.2.2.2.2.2)
    have hFLowFollowing : carry f (i+4)=0 :=
      small_bounded_low_zero (f (i+3)) (carry f (i+4)) hFBound
        (by simpa only [hFLowZero] using hFT.2.2.2.2.2.1)
    have hMap := growing_balance f L (i+3) hf hPositive hStrict hFG
    rw [hFA (i+3) hStrict] at hMap
    have hRelation : a (i+3)=f (i+3)+9 := by
      simpa only [hPred,hFNine,hFLowZero,hFBackZero,hFBackNext,hFLowFollowing,
        Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hMap
    exact Or.inl ⟨hFNine,hFBackZero,hFLowZero,hStrict,hRelation⟩
  · exact Or.inr hEighteen

#print axioms three_growing_zero_following_nine_successor_f_bridge

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingFSuccessor
