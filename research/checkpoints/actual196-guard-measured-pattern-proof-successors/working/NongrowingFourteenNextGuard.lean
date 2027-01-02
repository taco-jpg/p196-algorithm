import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. The actual next-row reflected carry rules out
a low successor after a zero-ordinary-carry fourteen. -/
namespace P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem nongrowing_fourteen_boundary_next_ge_fourteen
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : n+1<L)
    (flat : carry B L=0) (fourteen : B n=14)
    (low : carry B n=0)
    (nextHigh : carry (nextColumns B L) (L-n)=1) :
    14≤B (n+1) := by
  have nextAd := NormalizationBridge.admissible_next B L ad
  have width : nextWidth B L=L := by
    unfold nextWidth
    exact if_pos flat
  rw [width] at nextAd
  have cut : L-1-n=L-(n+1) := by omega
  have nextCut : L-1-(n+1)=L-(n+2) := by omega
  have innerBit := carry_bounded B L ad.2.2.1 (L-(n+1)) (by omega)
  have nextInnerBit :=
    carry_bounded (nextColumns B L) L nextAd.2.2.1 (L-(n+1)) (by omega)
  have emitted := folded_emission_no_overflow B L n
    (by omega) ad.2.2.2.1 flat
  rw [fourteen,low,cut] at emitted
  have nextReverse := (folded_carry_transition (nextColumns B L) L n
    (by omega) nextAd.2.2.2.1).2
  rw [cut,nextHigh] at nextReverse
  have boundary :
      carry B (L-(n+1))=1 ∧
      carry (nextColumns B L) (L-(n+1))=1 := by
    omega
  have lowNext : carry B (n+1)=1 := by
    simpa only [fourteen,low] using
      (folded_carry_transition B L n (by omega) ad.2.2.2.1).1
  have farBit := carry_bounded B L ad.2.2.1 (L-(n+2)) (by omega)
  have nextFarBit :=
    carry_bounded (nextColumns B L) L nextAd.2.2.1 (L-(n+2)) (by omega)
  have reverseFar := (folded_carry_transition B L (n+1)
    room ad.2.2.2.1).2
  rw [nextCut,boundary.1] at reverseFar
  have emittedFar := folded_emission_no_overflow B L (n+1)
    room ad.2.2.2.1 flat
  rw [nextCut,lowNext] at emittedFar
  have nextReverseFar := (folded_carry_transition (nextColumns B L) L
    (n+1) room nextAd.2.2.2.1).2
  rw [nextCut,boundary.2] at nextReverseFar
  omega

#print axioms P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard.nongrowing_fourteen_boundary_next_ge_fourteen

end P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard
