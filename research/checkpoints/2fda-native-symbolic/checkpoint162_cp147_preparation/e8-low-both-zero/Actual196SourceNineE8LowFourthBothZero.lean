import P196.Actual196ThirteenFifteenFourLowObstruction
import P196.Actual196SourceNineE8LowFourthThirdZero

/-!
The same low-fourth source now has both initial source bits zero.
Every earlier B/C/D/e witness and map is retained through the supplied
third-zero history. No other original E8 arm or terminal bit is removed.
-/
namespace Actual196SourceNineE8LowFourthBothZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196ThirteenFifteenFourLowObstruction
open Actual196FourTenTenSixThirdBitRestriction
open Actual196SourceNineE8LowFourthThirdZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def FourTenTenSixBothZeroSource (t L : Nat) (d : Nat → Nat) : Prop :=
  FourTenTenSixThirdZeroSource t L d ∧
  11≤L ∧
  ∃ e K r z n,
    Canonical (orbit 196 (t-1)) e K ∧ 10≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    r<2 ∧ z<2 ∧ n<2 ∧ r≤z ∧ n≤z ∧
    wordPrefix (columnSum e K) 6=[13,6,4,2+9*r,9+9*z,5+9*n] ∧
    OverflowTail [10,10,6,11,14] (segment (columnSum e K) 1 5) 13 1 1

theorem refine_four_ten_ten_six_both_zero
    (t L : Nat) (d : Nat → Nat)
    (history : FourTenTenSixThirdZeroSource t L d) :
    FourTenTenSixBothZeroSource t L d := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_oldGrowing,hL,e,K,p,r,z,n,he,hK,hKL,hw,hmap,hg,
      hpBit,hr,hz,hn,hrz,hnz,hprefix,htail⟩
  have hpZero : p=0 := by
    by_cases hzero : p=0
    · exact hzero
    · have hone : p=1 := by omega
      have hpre4 := congrArg (fun s : List Nat => s.take 4) hprefix
      change wordPrefix (columnSum e K) 4=[13,6+9*p,4,2+9*r] at hpre4
      have hbad : wordPrefix (columnSum e K) 4=[13,15,4,2+9*r] := by
        simpa only [hone,Nat.mul_one,Nat.reduceAdd] using hpre4
      exact False.elim
        (actual_thirteen_fifteen_four_low_impossible
          (t-1) K r e (by omega) hr he hbad)
  have hfixed : wordPrefix (columnSum e K) 6=
      [13,6,4,2+9*r,9+9*z,5+9*n] := by
    simpa only [hpZero,Nat.mul_zero,Nat.add_zero] using hprefix
  exact ⟨history,hL,e,K,r,z,n,he,hK,hKL,hw,hmap,hg,
    hr,hz,hn,hrz,hnz,hfixed,htail⟩

def E8LowFourthBothZeroAncestry (t L : Nat) (B : Nat → Nat) : Prop :=
  E8LowFourthThirdZeroAncestry t L B ∧
  11≤L ∧
  ∃ C K, Canonical (orbit 196 (t-1)) C K ∧ K=L ∧
    nextWidth (columnSum C K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum C K) K i=columnSum B L i) ∧
    DecimalDigits.carry (columnSum C K) K=0 ∧
    wordPrefix (columnSum C K) 6=[9,1,1,14,3,10] ∧
    NoOverflow [18,2,3,8,8,0] (wordPrefix (columnSum C K) 6) 0 0 ∧
    ∃ D J, Canonical (orbit 196 (t-2)) D J ∧ J=K ∧
      nextWidth (columnSum D J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum D J) J i=columnSum C K i) ∧
      DecimalDigits.carry (columnSum D J) J=0 ∧
      wordPrefix (columnSum D J) 6=[4,10,10,6,11,14] ∧
      NoOverflow [9,1,1,14,3,10] (wordPrefix (columnSum D J) 6) 0 0 ∧
      FourTenTenSixBothZeroSource (t-2) J D

theorem refine_e8_low_fourth_both_zero
    (t L : Nat) (B : Nat → Nat)
    (history : E8LowFourthThirdZeroAncestry t L B) :
    E8LowFourthBothZeroAncestry t L B := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_oldHistory,hL,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
      D,J,hD,hJK,hwD,hmapD,hoD,hpD,hDtail,hThird⟩
  have hBoth := refine_four_ten_ten_six_both_zero (t-2) J D hThird
  exact ⟨history,hL,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
    D,J,hD,hJK,hwD,hmapD,hoD,hpD,hDtail,hBoth⟩

#print axioms refine_four_ten_ten_six_both_zero
#print axioms refine_e8_low_fourth_both_zero

end Actual196SourceNineE8LowFourthBothZero
