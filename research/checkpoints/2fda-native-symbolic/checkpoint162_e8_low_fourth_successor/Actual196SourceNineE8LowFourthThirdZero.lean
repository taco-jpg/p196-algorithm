import P196.Actual196SourceNineE8LowFourthIncoming
import P196.Actual196FourTenTenSixThirdBitRestriction

/-!
Attach the third-zero restriction to the SAME low-fourth B/C/D witnesses.
The entire earlier incoming record remains the first conjunct. No new
entrance, time, width, fourth, fifth, or terminal-port assumption is added.
All other original E8 arms remain outside this supplied-history refinement.
-/
namespace Actual196SourceNineE8LowFourthThirdZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourTenTenSixThirdBitRestriction
open Actual196SourceNineE8LowFourthIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def E8LowFourthThirdZeroAncestry (t L : Nat) (B : Nat → Nat) : Prop :=
  E8LowFourthIncomingAncestry t L B ∧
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
      FourTenTenSixThirdZeroSource (t-2) J D

theorem refine_e8_low_fourth_third_zero
    (t L : Nat) (B : Nat → Nat)
    (history : E8LowFourthIncomingAncestry t L B) :
    E8LowFourthThirdZeroAncestry t L B := by
  have historyCopy := history
  rcases historyCopy with
    ⟨hL,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
      D,J,hD,hJK,hwD,hmapD,hoD,hpD,hDtail,hGrowing⟩
  have hRefined := refine_four_ten_ten_six_third_zero (t-2) J D hGrowing
  exact ⟨history,hL,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
    D,J,hD,hJK,hwD,hmapD,hoD,hpD,hDtail,hRefined⟩

#print axioms refine_e8_low_fourth_third_zero

end Actual196SourceNineE8LowFourthThirdZero
