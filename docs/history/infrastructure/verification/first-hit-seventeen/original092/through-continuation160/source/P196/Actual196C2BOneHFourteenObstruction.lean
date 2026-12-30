import P196.Actual196C2BOneHFourteenPredecessor
import P196.Actual196C2BOneHFourteenLowSeventhCertificate
import P196.Actual196SourceNineE8ThirdTwelveRestriction
import P196.Actual196C2BOneFixedLowerSevenObstruction

/-!
The whole actual H14 prefix is impossible. The same predecessor supplied by
HFourteenPredecessor is retained. Its seventh coefficient is at least nine;
the new certificate handles nine through thirteen, and the accepted H14
seventh obstruction handles the remaining values fourteen through eighteen.
No new age premise, nongrowing assumption, or identification of return ports
is used. The two folded-column utilities retain zero independent credit.
-/
namespace Actual196C2BOneHFourteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneHFourteenPredecessor
open Actual196C2BOneHFourteenLowSeventhCertificate
open Actual196C2BOneFixedLowerSevenObstruction

set_option autoImplicit false
set_option Elab.async false

/- Exact folded-column utility used in source 587142d5813daaa963a027bcb212200d25c02ea1;
its body is attributed to the earlier FixedReturn utility, with zero helper credit. -/
private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

/- Exact folded reverse utility used in source 587142d5813daaa963a027bcb212200d25c02ea1;
its body is attributed to the accepted FixedSAncestry utility, with zero helper credit. -/
private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem source_seventh_lower
    (a z : Nat) (hz : z≤1) (hcarry : SevenColumn.carry a z=1) :
    9≤a := by
  simp only [SevenColumn.carry] at hcarry
  omega

private theorem large_seventh_remainder
    (a : Nat) (hlo : 14≤a) (hhi : a≤18) :
    4≤a%10 ∧ a%10≤8 := by
  omega

theorem actual_nine_fourteen_eleven_five_four_nine_low_seventh_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hlo : 9≤v) (hhi : v≤13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[9,14,11,5,4,9,v]) : False :=
  Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
    (nine_fourteen_eleven_five_four_nine_low_seventh_dead v hlo hhi)
    t L d hL hd hp

theorem actual_ten_four_seven_seven_nine_fourteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14]) : False := by
  obtain ⟨e,K,hSame⟩ := actual_fixed_lower_fourteen_incoming t L d hL hd hp
  obtain ⟨_hd,he,hK,hL13,_ht,_hKL,_hw,hmap,hg,hRpre,hl6,_hr5,hr6⟩ := hSame
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K=1 at hg
  change wordPrefix q 6=[9,14,11,5,4,9] at hRpre
  change DecimalDigits.carry q 6=0 at hl6
  change DecimalDigits.carry q (K-6)=1 at hr6
  have hbound : q 6≤18 := hq.2.2.1 6 (by omega)
  have hz := DecimalDigits.carry_bounded q K hq.2.2.1 (K-7) (by omega)
  have hreverse := reverse_frame q K 6 hq (by omega)
  change SevenColumn.carry (q 6) (DecimalDigits.carry q (K-7))=
    DecimalDigits.carry q (K-6) at hreverse
  rw [hr6] at hreverse
  have hlo : 9≤q 6 := source_seventh_lower (q 6)
    (DecimalDigits.carry q (K-7)) hz hreverse
  have hR7 : wordPrefix q 7=[9,14,11,5,4,9,q 6] := by
    have h := congrArg (fun p : List Nat => p++[q 6]) hRpre
    change wordPrefix q 7=[9,14,11,5,4,9,q 6] at h
    exact h
  by_cases hsmall : q 6≤13
  · exact actual_nine_fourteen_eleven_five_four_nine_low_seventh_impossible
      (t-1) K (q 6) e (by omega) hlo hsmall he hR7
  · have hlarge : 14≤q 6 := by omega
    have hq5 : q 5=9 := congrArg (fun p : List Nat => p.getD 5 0) hRpre
    have hemit := growing_emission q K 6 hq (by omega) (by decide) hg
    change nextColumns q K 6=
      SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
      SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (K-6)) at hemit
    have hmap6 : nextColumns q K 6=columnSum d L 6 := hmap 6 (by omega)
    rw [hmap6,hl6,hq5,hr6] at hemit
    have hvalue : columnSum d L 6=q 6%10 := by
      simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
        using hemit
    have hrange : 4≤columnSum d L 6 ∧ columnSum d L 6≤8 := by
      rw [hvalue]
      exact large_seventh_remainder (q 6) hlarge hbound
    have hH7 : wordPrefix (columnSum d L) 7=
        [10,4,7,7,9,14,columnSum d L 6] := by
      have h := congrArg (fun p : List Nat => p++[columnSum d L 6]) hp
      change wordPrefix (columnSum d L) 7=
        [10,4,7,7,9,14,columnSum d L 6] at h
      exact h
    exact actual_ten_four_seven_seven_nine_fourteen_seventh_impossible
      t L (columnSum d L 6) d (by omega) hrange.1 hrange.2 hd hH7

#print axioms actual_nine_fourteen_eleven_five_four_nine_low_seventh_impossible
#print axioms actual_ten_four_seven_seven_nine_fourteen_impossible

end Actual196C2BOneHFourteenObstruction
