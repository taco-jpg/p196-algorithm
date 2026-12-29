import P196.Foundations.LychrelDigitSums

namespace P196.Research.NineSevenNineFutureExclusion
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   A focused future-row exclusion for the SAME U15/Q9/Qnext7 branch.
   No low-C premise is added, and the actual reflected Q bits remain free. -/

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

private theorem fourteen_bit_sum_small (b low back d : Nat)
    (bBit : b ≤ 1) (lowBit : low ≤ 1) (backBit : back ≤ 1)
    (emission : d = (14+b+low)%10 + (14+b+back)%10)
    (small : d ≤ 9) : b = 0 := by
  have left : (14+b+low)%10 = 4+b+low := by omega
  have right : (14+b+back)%10 = 4+b+back := by omega
  rw [left,right] at emission
  omega

theorem same_nine_seven_nine_impossible
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ s, s<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) s≤9)
    (qNine : q i=9) (qLow : carry q i=1)
    (bLow : carry (nextColumns q L) (i+1)=0)
    (qSeven : q (i+1)=7) (qReturn : q (i+2)=9) : False := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change (∀ s, s<L+1 → nextColumns C (L+1) s≤9) at hsmall
  change carry B (i+1)=0 at bLow
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have qLowFirst : carry q (i+1)=1 := by
    simpa only [qNine,qLow,Nat.reduceAdd,Nat.reduceDiv] using row_low q i
  have qAfterBit := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qFirstSmall : q (i+1)+carry q (L-(i+2))<10 := by
    rw [qSeven]
    omega
  have qFirstBack : carry q (L-(i+1))=0 := by
    have high : carry q (L-(i+1))=
        (q (i+1)+carry q (L-(i+2)))/10 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        row_high q L (i+1) hq (by omega)
    exact high.trans (Nat.div_eq_of_lt qFirstSmall)
  have bFirst : B (i+1)=17 := by
    have emitted := row_grow q L i hq (by omega) hg
    change B (i+1)=(q (i+1)+carry q (i+1))%10+
      (q i+carry q (L-(i+1)))%10 at emitted
    simpa only [qSeven,qLowFirst,qNine,qFirstBack,
      Nat.reduceAdd,Nat.reduceMod] using emitted
  have bAfterBit := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have bMod : (17+carry B ((L+1)-(i+2)))%10=
      7+carry B ((L+1)-(i+2)) := by omega
  have cFirst : C (i+1)=14+carry B ((L+1)-(i+2)) := by
    have emitted : C (i+1)=(B (i+1)+carry B (i+1))%10+
        (B (i+1)+carry B ((L+1)-(i+2)))%10 := by
      simpa only [C,Nat.add_assoc,Nat.reduceAdd] using
        row_ng B (L+1) (i+1) hB (by omega) hB0
    simp only [bFirst,bLow,Nat.add_zero,Nat.reduceMod,bMod] at emitted
    omega
  have cLowBit := row_bit C (L+1) (i+1) hC (by omega)
  have cAfterBit := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have dFirst : nextColumns C (L+1) (i+1)=
      (C (i+1)+carry C (i+1))%10+
      (C (i+1)+carry C ((L+1)-(i+2)))%10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      row_ng C (L+1) (i+1) hC (by omega) hC0
  have bBackZero : carry B ((L+1)-(i+2))=0 :=
    fourteen_bit_sum_small
      (carry B ((L+1)-(i+2))) (carry C (i+1))
      (carry C ((L+1)-(i+2))) (nextColumns C (L+1) (i+1))
      bAfterBit cLowBit cAfterBit
      (by simpa only [cFirst] using dFirst) (hsmall (i+1) (by omega))
  have qLowReturn : carry q (i+2)=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,qSeven,qLowFirst,Nat.reduceDiv] using
      row_low q (i+1)
  have qTailSmall : 7+carry q (L-(i+2))<10 := by omega
  have bReturn : B (i+2)=16+carry q (L-(i+2)) := by
    have emitted : B (i+2)=(q (i+2)+carry q (i+2))%10+
        (q (i+1)+carry q (L-(i+2)))%10 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        row_grow q L (i+1) hq (by omega) hg
    simp only [qReturn,qLowReturn,qSeven,Nat.add_zero,Nat.reduceMod,
      Nat.mod_eq_of_lt qTailSmall] at emitted
    omega
  have bHigh : carry B ((L+1)-(i+2))=
      (B (i+2)+carry B ((L+1)-(i+3)))/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      row_high B (L+1) (i+2) hB (by omega)
  rw [bBackZero,bReturn] at bHigh
  omega

#check same_nine_seven_nine_impossible
#print axioms same_nine_seven_nine_impossible
end P196.Research.NineSevenNineFutureExclusion
