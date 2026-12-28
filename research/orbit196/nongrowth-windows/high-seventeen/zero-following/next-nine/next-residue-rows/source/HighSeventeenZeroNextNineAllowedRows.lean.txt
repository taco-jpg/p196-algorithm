import P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows

/-!
SOURCE_ONLY_UNCOMPILED.
An explicit next-residue refinement of the exact full33 correlated-row theorem.
The new next-residue premise is retained visibly. This module makes no claim
that it follows from the original33 premises, or that an actual196 branch is
realized. The separate actual-orbit attachment must supply it on the SAME row.
-/ 
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroNextNineAllowedRows

private theorem small_allowed_next_nine (x : Nat)
    (hCases : x=8 ∨ x=9) (hNotThree : x%5≠3) : x=9 := by
  omega

private theorem small_next_plus_eight (q s : Nat)
    (hOffset : q=s+8) (hNine : s=9) : q=17 := by
  omega

private theorem small_next_two_three_impossible (x : Nat)
    (hCases : x=2 ∨ x=3) (hNotTwo : x%5≠2) (hNotThree : x%5≠3) :
    False := by
  omega

theorem high_seventeen_zero_next_nine_allowed_rows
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
    (hDi : d i=0)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1 ∧
      carry s i=1 ∧ carry s (i-1)=1 ∧ carry v (i-1)=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hGuardPrev : 2*(carry s (i-1)+backCarry s (N+1) i)+
      (carry v (i-1)+backCarry v (N+1) i)≤5)
    (hResidue : s i%5≠2 ∧ s i%5≠3)
    (hNextNine : d (i+1)=9)
    (hNextResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3) :
    carry v i=1 ∧
    (2*(carry s i+backCarry s (N+1) (i+1))+
      (carry v i+backCarry v (N+1) (i+1))≤5) ∧
    ((r i=4 ∧ q i=10 ∧ s i=9 ∧ r (i+1)=18 ∧
      q (i+1)=17 ∧ s (i+1)=9 ∧ (v i=0 ∨ v i=9)) ∨
     (r i=5 ∧ q i=11 ∧ s i=10 ∧ r (i+1)=9 ∧
      q (i+1)=18 ∧ s (i+1)=11 ∧ v i=2)) := by
  have hBase :=
    P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows.high_seventeen_zero_next_nine_correlated_rows
      d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue hNextNine
  rcases hBase with ⟨hVLow,_hVValues,hGuard,hCases⟩
  refine ⟨hVLow,hGuard,?_⟩
  rcases hCases with hA | hB | hC
  · rcases hA with ⟨hRi,hQi,hSi,hRn,_hQnCases,hSnCases,hOffset,hVcases⟩
    have hSn : s (i+1)=9 :=
      small_allowed_next_nine (s (i+1)) hSnCases hNextResidue.2
    have hQn : q (i+1)=17 :=
      small_next_plus_eight (q (i+1)) (s (i+1)) hOffset hSn
    have hVi : v i=0 ∨ v i=9 := by
      rcases hVcases with ⟨_hEight,hNine⟩ | ⟨_hSn,hAllowed⟩
      · exact Or.inr hNine
      · exact hAllowed
    exact Or.inl ⟨hRi,hQi,hSi,hRn,hQn,hSn,hVi⟩
  · exact Or.inr hB
  · rcases hC with ⟨_hRi,_hQi,_hSi,_hRn,_hQn,hSn,_hVi⟩
    exact False.elim
      (small_next_two_three_impossible (s (i+1)) hSn hNextResidue.1 hNextResidue.2)

#print axioms high_seventeen_zero_next_nine_allowed_rows

end P196.Direct196Nongrowth.HighSeventeenZeroNextNineAllowedRows
