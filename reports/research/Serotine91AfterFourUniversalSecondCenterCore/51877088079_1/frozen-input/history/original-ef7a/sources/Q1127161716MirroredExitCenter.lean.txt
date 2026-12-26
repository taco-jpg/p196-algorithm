import P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.Q1127161716MirroredExitCenter

private theorem even_growth_center
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hshape : L = 2*i+2) (hg : carry q L = 1)
    (hLow : carry q (i+1) = 1) :
    nextColumns q L (i+1) = 2*((q i+1)%10) := by
  have hi : i<L := by omega
  have hi1 : i+1<L := by omega
  have hMirror : L-1-i=i+1 := by omega
  have hNext : q (i+1)=q i := by
    have h := hq.2.2.2.1 i hi
    rw [hMirror] at h
    exact h.symm
  have hCenter : L-(i+1)=i+1 := by omega
  have h := folded_emission_overflow q L (i+1) hi1 hg
  rw [hCenter] at h
  have hSum : nextColumns q L (i+1) =
      (q i+1)%10+(q i+1)%10 := by
    simpa [extended,output,hi1,hNext,hLow] using h
  omega

private theorem even_fourteen_center_excluded
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hshape : L=2*i+2) (hg : carry q L=1)
    (hQ : q i=14) (hQL : carry q (i+1)=1)
    (hSL : carry (nextColumns q L) (i+1)=0)
    (hSB : carry (nextColumns q L) (L+1-(i+1))=0) :
    False := by
  let S := nextColumns q L
  change carry S (i+1)=0 at hSL
  change carry S (L+1-(i+1))=0 at hSB
  have hS : S (i+1)=10 := by
    have h := even_growth_center q L i hq hshape hg hQL
    simpa [hQ] using h
  have hNext : carry S ((i+1)+1)=1 := by
    change (S (i+1)+carry S (i+1))/10=1
    rw [hS,hSL]
    decide
  have hIndex : L+1-(i+1)=(i+1)+1 := by omega
  rw [hIndex] at hSB
  omega

private theorem even_eleven_center_excluded
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hshape : L=2*i+2) (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hQ : q i=11) (hQL : carry q (i+1)=1)
    (hSL : carry (nextColumns q L) (i+1)=0)
    (hZL : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0)
    (hSmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) (i+1)≤9) :
    False := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  change carry S (L+1)=0 at hs0
  change carry Z (L+1)=0 at hz0
  change carry S (i+1)=0 at hSL
  change carry Z (i+1)=0 at hZL
  change W (i+1)≤9 at hSmall
  have hS : S (i+1)=4 := by
    have h := even_growth_center q L i hq hshape hg hQL
    simpa [hQ] using h
  have wQ : nextWidth q L=L+1 := by simp [nextWidth,hg]
  have hSAdm : Admissible (L+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next q L hq
  have wS : nextWidth S (L+1)=L+1 := by simp [nextWidth,hs0]
  have hZAdm : Admissible (L+1) Z := by
    simpa only [wS] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hCenter : L+1-1-(i+1)=i+1 := by omega
  have hZ : Z (i+1)=8 := by
    have h := folded_emission_no_overflow S (L+1) (i+1)
      (by omega) hSAdm.2.2.2.1 hs0
    rw [hCenter] at h
    simpa [hS,hSL] using h
  have hW : W (i+1)=16 := by
    have h := folded_emission_no_overflow Z (L+1) (i+1)
      (by omega) hZAdm.2.2.2.1 hz0
    rw [hCenter] at h
    simpa [hZ,hZL] using h
  omega

theorem mirrored_nine_exit_center_restriction
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1≤i) (hi : i<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hprev : q (i-1)=9)
    (hqLow : carry q i=0)
    (hqBackPrev : carry q (L-(i-1))=1)
    (hsLow : carry (nextColumns q L) i=1)
    (hsBack : carry (nextColumns q L) (L+1-i)=0)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i=1)
    (hzBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) k≤9)
    (hExit : q i=10 ∨ q i=11 ∨ q i=14)
    (hHalf : 2*i+1≤L) :
    q i=10 ∨ 2*i+3≤L := by
  by_cases hMargin : 2*i+3≤L
  · exact Or.inr hMargin
  · apply Or.inl
    have hPoint := Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step
      q L i hq hi0 hi hg hs0 hz0 hprev hqLow hqBackPrev
      hsLow hsBack hzLow hzBack (hsmall i (by omega))
    by_cases hOdd : L=2*i+1
    · rcases hExit with hTen | hEleven | hFourteen
      · exact hTen
      · have hEven := hq.2.2.2.2 i hi (by omega)
        rw [hEleven] at hEven
        omega
      · obtain ⟨_hQL,_hS,_hSL,_hSB,_hZ,hZB,_hW,hZL⟩ :=
          hPoint.2.2.2.2.2.2 hFourteen
        have hIndex : L+1-(i+1)=i+1 := by omega
        rw [hIndex] at hZB
        omega
    · have hEven : L=2*i+2 := by omega
      rcases hExit with hTen | hEleven | hFourteen
      · exact hTen
      · obtain ⟨hQL,_hS,hSL,_hZ,_hW,_hBits,hZL⟩ :=
          hPoint.2.2.2.2.2.1 hEleven
        exact False.elim (even_eleven_center_excluded q L i hq hEven
          hg hs0 hz0 hEleven hQL hSL hZL (hsmall (i+1) (by omega)))
      · obtain ⟨hQL,_hS,hSL,hSB,_hZ,_hZB,_hW,_hZL⟩ :=
          hPoint.2.2.2.2.2.2 hFourteen
        exact False.elim (even_fourteen_center_excluded q L i hq hEven
          hg hFourteen hQL hSL hSB)

end P196.Direct196Nongrowth.Q1127161716MirroredExitCenter

#print axioms P196.Direct196Nongrowth.Q1127161716MirroredExitCenter.mirrored_nine_exit_center_restriction
