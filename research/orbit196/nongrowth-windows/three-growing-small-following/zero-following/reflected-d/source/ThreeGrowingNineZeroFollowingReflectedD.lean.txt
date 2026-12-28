import P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles
import P196.Direct196Nongrowth.GrowingMatchedNineZeroRay

/-!
SOURCE_ONLY_UNCOMPILED.
The original three-growth zero arm forces the reflected D bit at the
following nine-or-ten column once SAME D is admissible.
The accepted zero-nine ray is reused unchanged. No six-row future guard
or physical occurrence is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingReflectedD

private theorem scalar_last_index (N r : Nat)
    (hr : r<N+1) (hNot : ¬ r<N) : r=N := by
  omega

private theorem scalar_third_room (L i : Nat)
    (hRoom : i+1<L) : i+2<L+2 ∧ i+2<L+3 := by
  omega

private theorem scalar_nonzero_bit (b : Nat)
    (hBit : b≤1) (hNonzero : b≠0) : b=1 := by
  omega

private theorem scalar_ten_zero_impossible (o n : Nat)
    (hBound : o≤9) (hEq : o+10*0=10+n) : False := by
  omega

private theorem growing_next_symmetric (q : Nat → Nat) (N r : Nat)
    (hGrow : carry q N=1) (hr : r<N+1) :
    nextColumns q N r=nextColumns q N ((N+1)-1-r) := by
  simp only [nextColumns,hGrow,Nat.one_ne_zero,if_false]
  exact columnSum_symmetric (extended q N) (N+1) r hr

private theorem growing_edge_outer_completion
    (q k : Nat → Nat) (N : Nat) (hN : 0<N)
    (hk : Admissible (N+1) k) (hGrow : carry q N=1)
    (hMap : ∀ r, r<N → nextColumns q N r=k r) :
    ∀ r, r<N+1 → nextColumns q N r=k r := by
  intro r hr
  by_cases hInner : r<N
  · exact hMap r hInner
  · have hLast : r=N := scalar_last_index N r hr hInner
    subst r
    have hNextSym := growing_next_symmetric q N N hGrow (Nat.lt_succ_self N)
    rw [Nat.add_sub_cancel,Nat.sub_self] at hNextSym
    have hKSym := hk.2.2.2.1 N (Nat.lt_succ_self N)
    rw [Nat.add_sub_cancel,Nat.sub_self] at hKSym
    exact hNextSym.trans ((hMap 0 hN).trans hKSym.symm)

theorem three_growing_zero_following_reflected_d_one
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
    (hd : Admissible (L+3) d) :
    backCarry d (L+3) (i+2)=1 := by
  have hProfiles :=
    P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles.three_growing_zero_following_next_profiles
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
  rcases hProfiles with
    ⟨_hDZero,_hDCases,_hFLowThird,_hALowThird,hELowThird,
      _hFBack,_hABack,hEBack,hCases⟩
  rcases scalar_third_room L i hRoom with ⟨hERoom,hDRoom⟩
  have hEDFull : ∀ r, r<(L+2)+1 → nextColumns e (L+2) r=d r :=
    growing_edge_outer_completion e d (L+2) he.1 hd hEG hED
  have hBackBit : backCarry d (L+3) (i+2)≤1 :=
    carry_bounded d (L+3) hd.2.2.1 ((L+3)-(i+2)) (Nat.sub_le _ _)
  have hNonzero : backCarry d (L+3) (i+2)≠0 := by
    intro hDBackZero
    rcases hCases with hNine | hEighteen | hTen
    · exact
        P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible
          e d (L+2) (i+2) he hd hERoom hEG hEDFull
          hNine.2.2.1 hNine.2.2.2.1 hELowThird hEBack hDBackZero
    · exact
        P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible
          e d (L+2) (i+2) he hd hERoom hEG hEDFull
          hEighteen.2.2.1 hEighteen.2.2.2.1 hELowThird hEBack hDBackZero
    · have hEquation :=
        back_column_equation d (L+3) (i+2) hd.2.2.2.1 hDRoom
      rw [hTen.2.2.2.1,hDBackZero] at hEquation
      have hOutputBound : backOutput d (L+3) (i+2)≤9 :=
        output_bounded d ((L+3)-1-(i+2))
      exact scalar_ten_zero_impossible
        (backOutput d (L+3) (i+2)) (backCarry d (L+3) ((i+2)+1))
        hOutputBound hEquation
  exact scalar_nonzero_bit (backCarry d (L+3) (i+2)) hBackBit hNonzero

#print axioms three_growing_zero_following_reflected_d_one

end P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingReflectedD
