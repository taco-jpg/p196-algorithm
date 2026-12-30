import P196.Actual196SourceNineE8ThirdTwelvePZeroActual
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificate
import P196.Actual196SourceNineE8ThirdTwelveCoupling

/-!
The exact three p=0 roots are excluded, and the existing SAME coupling
therefore fixes its own first incoming bit to one. The six p=1 roots remain.
No new entrance, width, age, or identification of independently chosen
witnesses is assumed. The original complete coupling remains available.
-/
namespace Actual196SourceNineE8ThirdTwelvePZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196SourceNineE8ThirdTwelvePZeroActual
open Actual196SourceNineE8ThirdTwelvePZeroCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_eighteen_two_twelve_pzero_impossible
    (t L b w : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hb : b<2) (hw : w<2) (hwb : w≤b)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 =
      [18,2,12,8,8+9*b,0,9+9*w]) : False := by
  exact pzero_ancestor_dead_actual_impossible
    (pzero_three_root_certificate b w hb hw hwb) t L d hL hd hp

theorem actual_eighteen_third_twelve_first_one
    (t L p a b v w : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hp : p<2) (ha : a<2) (hb : b<2) (hv : v<2) (hw : w<2)
    (hvb : v≤b) (hvw : v≤w)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 7 =
      [18,2+9*p,12,8+9*a,8+9*b,9*v,9+9*w]) : p=1 := by
  obtain ⟨hvZero,hap,_hpab,hwpb⟩ :=
    Actual196SourceNineE8ThirdTwelveRestriction.actual_eighteen_third_twelve_seven_restriction
      t L p a b v w d hL hp ha hb hv hw hvb hvw hd hprefix
  by_cases hpZero : p=0
  · have haZero : a=0 := by omega
    have hwb : w≤b := by omega
    have hs : wordPrefix (columnSum d L) 7 =
        [18,2,12,8,8+9*b,0,9+9*w] := by
      simpa only [hpZero,haZero,hvZero,Nat.mul_zero,Nat.add_zero] using hprefix
    exact False.elim (actual_eighteen_two_twelve_pzero_impossible
      t L b w d hL hb hw hwb hd hs)
  · omega

theorem source_nine_eight_third_twelve_same_second_eleven
    (t L : Nat) (P A B : Nat → Nat) (K J : Nat)
    (hL : 8 ≤ L)
    (hA : Canonical (orbit 196 (t-1)) A K) (hKL : K+1 = L)
    (hmapA : ∀ i, i < L →
      nextColumns (columnSum A K) K i = columnSum P L i)
    (hoA : DecimalDigits.carry (columnSum A K) K = 1)
    (hpA : wordPrefix (columnSum A K) 6 = [9,11,5,11,16,8])
    (hP6 : columnSum P L 6 = 18)
    (hB : Canonical (orbit 196 (t-2)) B J) (hJK : J+1 = K)
    (hmapB : ∀ i, i < K →
      nextColumns (columnSum B J) J i = columnSum A K i)
    (hoB : DecimalDigits.carry (columnSum B J) J = 1)
    (hBzero : columnSum B J 0 = 18) (hB2 : columnSum B J 2 = 12) : columnSum B J 1=11 := by
  obtain ⟨_hA6,hJ8,p,a,b,w,hp,_ha,hb,hw,hap,_hpab,hwpb,hprefix,_ports⟩ :=
    Actual196SourceNineE8ThirdTwelveCoupling.source_nine_eight_third_twelve_same_seven
      t L P A B K J hL hA hKL hmapA hoA hpA hP6
      hB hJK hmapB hoB hBzero hB2
  have hpOne : p=1 := by
    by_cases hpZero : p=0
    · have haZero : a=0 := by omega
      have hwb : w≤b := by omega
      have hs : wordPrefix (columnSum B J) 7 =
          [18,2,12,8,8+9*b,0,9+9*w] := by
        simpa only [hpZero,haZero,Nat.mul_zero,Nat.add_zero] using hprefix
      exact False.elim (actual_eighteen_two_twelve_pzero_impossible
        (t-2) J b w B (by omega) hb hw hwb hB hs)
    · omega
  have hfirst := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  change columnSum B J 1=2+9*p at hfirst
  simpa only [hpOne,Nat.mul_one,Nat.reduceAdd] using hfirst

#print axioms actual_eighteen_two_twelve_pzero_impossible
#print axioms actual_eighteen_third_twelve_first_one
#print axioms source_nine_eight_third_twelve_same_second_eleven

end Actual196SourceNineE8ThirdTwelvePZeroObstruction
