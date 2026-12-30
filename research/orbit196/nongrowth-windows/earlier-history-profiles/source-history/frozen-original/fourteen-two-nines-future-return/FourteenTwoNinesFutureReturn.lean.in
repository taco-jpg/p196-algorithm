import P196.Foundations.LychrelDigitSums

namespace P196.Research.FourteenTwoNinesFutureReturn
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Shared future-row bridge extracted from the guarded base-five return.
   The actual reflected Q bit is not fixed. No predecessor is replaced. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

theorem same_fourteen_two_nines_future_return
    (q : Nat → Nat) (L j : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : j+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ s, s<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) s≤9)
    (qFourteen : q j=14) (qNine : q (j+1)=9) (qReturn : q (j+2)=9)
    (qLow : carry q (j+1)=1)
    (bLow : carry (nextColumns q L) (j+1)=0)
    (cLow : carry (nextColumns (nextColumns q L) (L+1)) j=0)
    (cCurrent : nextColumns (nextColumns q L) (L+1) j=
      9+carry (nextColumns q L) ((L+1)-(j+1))) :
    q (j+2)=9 ∧ carry q (j+2)=1 ∧
    carry (nextColumns q L) (j+3)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (j+3)=0 ∧
    carry q (L-(j+2))=carry q (L-(j+1)) ∧
    nextColumns q L (j+2)=(9+carry q (L-(j+1)))%10 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change (∀ s, s<L+1 → nextColumns C (L+1) s≤9) at hsmall
  change carry B (j+1)=0 at bLow
  change carry C j=0 at cLow
  change C j=9+carry B ((L+1)-(j+1)) at cCurrent
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have dBit := row_bit q L (L-(j+1)) hq (Nat.sub_le _ _)
  have bAtFirst : B (j+1)=4+carry q (L-(j+1)) := by
    have emitted := row_grow q L j hq (by omega) hg
    have tail : (14+carry q (L-(j+1)))%10=4+carry q (L-(j+1)) := by omega
    simpa only [qNine,qLow,qFourteen,tail,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
      using emitted
  have bNextBit := row_bit B (L+1) ((L+1)-(j+2)) hB (Nat.sub_le _ _)
  have bFirstSmall : B (j+1)<10 := by omega
  have bFirstSumSmall : B (j+1)+carry B ((L+1)-(j+2))<10 := by omega
  have bCutZero : carry B ((L+1)-(j+1))=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.div_eq_of_lt bFirstSumSmall] using
      row_high B (L+1) (j+1) hB (by omega)
  have cCurrentNine : C j=9 := by
    simpa only [bCutZero,Nat.add_zero] using cCurrent
  have cLowFirst : carry C (j+1)=0 := by
    simpa only [cCurrentNine,cLow,Nat.add_zero,Nat.reduceDiv] using row_low C j
  have qLowReturn : carry q (j+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,qNine,qLow,Nat.reduceDiv] using
      row_low q (j+1)
  have dNextBit := row_bit q L (L-(j+2)) hq (Nat.sub_le _ _)
  have backSame : carry q (L-(j+2))=carry q (L-(j+1)) := by
    have reflected := row_high q L (j+1) hq (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,qNine] at reflected
    omega
  have bAtReturn : B (j+2)=(9+carry q (L-(j+1)))%10 := by
    have emitted := row_grow q L (j+1) hq hi hg
    simpa only [Nat.add_assoc,Nat.reduceAdd,qReturn,qNine,qLowReturn,backSame,
      Nat.reduceMod,Nat.zero_add] using emitted
  have bLowReturn : carry B (j+2)=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,bLow,Nat.add_zero,
      Nat.div_eq_of_lt bFirstSmall] using row_low B (j+1)
  have bReturnSmall : B (j+2)<10 := by
    rw [bAtReturn]
    exact Nat.mod_lt _ (by decide)
  have bLowFollowing : carry B (j+3)=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,bLowReturn,Nat.add_zero,
      Nat.div_eq_of_lt bReturnSmall] using row_low B (j+2)
  have cLowFollowing : carry C (j+3)=0 := by
    have dCases : carry q (L-(j+1))=0 ∨ carry q (L-(j+1))=1 := by omega
    rcases dCases with dZero | dOne
    · have bFirstFour : B (j+1)=4 := by
        simpa only [dZero,Nat.add_zero] using bAtFirst
      have backSmall : 4+carry B ((L+1)-(j+2))<10 := by omega
      have cAtFirst : C (j+1)=8+carry B ((L+1)-(j+2)) := by
        have emitted := row_ng B (L+1) (j+1) hB (by omega) hB0
        change C (j+1)=(B (j+1)+carry B (j+1))%10+
          (B (j+1)+carry B ((L+1)-((j+1)+1)))%10 at emitted
        simp only [Nat.add_assoc,Nat.reduceAdd,bFirstFour,bLow,Nat.add_zero,
          Nat.reduceMod,Nat.mod_eq_of_lt backSmall] at emitted
        omega
      have cFirstSmall : C (j+1)<10 := by omega
      have cLowReturn : carry C (j+2)=0 := by
        simpa only [Nat.add_assoc,Nat.reduceAdd,cLowFirst,Nat.add_zero,
          Nat.div_eq_of_lt cFirstSmall] using row_low C (j+1)
      have bReturnNine : B (j+2)=9 := by
        simpa only [dZero,Nat.add_zero,Nat.reduceMod] using bAtReturn
      have bBackBit := row_bit B (L+1) ((L+1)-(j+3)) hB (Nat.sub_le _ _)
      have cBackBit := row_bit C (L+1) ((L+1)-(j+3)) hC (Nat.sub_le _ _)
      have cAtReturn : C (j+2)=9+(9+carry B ((L+1)-(j+3)))%10 := by
        have emitted := row_ng B (L+1) (j+2) hB (by omega) hB0
        change C (j+2)=(B (j+2)+carry B (j+2))%10+
          (B (j+2)+carry B ((L+1)-((j+2)+1)))%10 at emitted
        simpa only [Nat.add_assoc,Nat.reduceAdd,bReturnNine,bLowReturn,
          Nat.add_zero,Nat.reduceMod] using emitted
      have dAtReturn := row_ng C (L+1) (j+2) hC (by omega) hC0
      simp only [Nat.add_assoc,Nat.reduceAdd,cLowReturn,Nat.add_zero] at dAtReturn
      have outputSmall := hsmall (j+2) (by omega)
      have backOne : carry B ((L+1)-(j+3))=1 := by omega
      have cReturnNine : C (j+2)=9 := by
        simpa only [backOne,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using cAtReturn
      simpa only [Nat.add_assoc,Nat.reduceAdd,cReturnNine,cLowReturn,
        Nat.add_zero,Nat.reduceDiv] using row_low C (j+2)
    · have bReturnZero : B (j+2)=0 := by
        simpa only [dOne,Nat.reduceAdd,Nat.reduceMod] using bAtReturn
      have backBit := row_bit B (L+1) ((L+1)-(j+3)) hB (Nat.sub_le _ _)
      have backSmall : carry B ((L+1)-(j+3))<10 := by omega
      have cAtReturn : C (j+2)=carry B ((L+1)-(j+3)) := by
        have emitted := row_ng B (L+1) (j+2) hB (by omega) hB0
        change C (j+2)=(B (j+2)+carry B (j+2))%10+
          (B (j+2)+carry B ((L+1)-((j+2)+1)))%10 at emitted
        simpa only [Nat.add_assoc,Nat.reduceAdd,bReturnZero,bLowReturn,Nat.zero_add,
          Nat.reduceMod,Nat.mod_eq_of_lt backSmall] using emitted
      have lowBit := row_bit C (L+1) (j+2) hC (by omega)
      have sumSmall : C (j+2)+carry C (j+2)<10 := by omega
      simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.div_eq_of_lt sumSmall] using
        row_low C (j+2)
  exact ⟨qReturn,qLowReturn,bLowFollowing,cLowFollowing,backSame,bAtReturn⟩

#check same_fourteen_two_nines_future_return
#print axioms same_fourteen_two_nines_future_return
end P196.Research.FourteenTwoNinesFutureReturn
