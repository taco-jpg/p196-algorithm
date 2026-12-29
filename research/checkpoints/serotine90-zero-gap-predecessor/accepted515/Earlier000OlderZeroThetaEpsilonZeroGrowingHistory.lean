import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroFlatHistory
import P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing

namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroFlatHistory
open P196.Direct196Nongrowth.Earlier000SevenElevenNineGrowing
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (SixteenThirteenEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem actual_zero_theta_epsilon_zero_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 0) :
    ((SixNineZeroThetaGrowingPorts (columnSum d L) L 0 ∧
      DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
      DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
      DecimalDigits.carry (columnSum d L) 2 = 0 ∧
      DecimalDigits.carry (columnSum d L) 3 = 0 ∧
      wordPrefix (columnSum d L) 3 = [15,3,0]) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,0,1+9*DecimalDigits.carry (columnSum d L) (L-3),
        9+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      ((DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 0 ∧
        (wordPrefix (columnSum e K) 5 = [7,11,9,10,4] ∨
         wordPrefix (columnSum e K) 5 = [7,11,9,10,9])) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,10,8]) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 1 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,14,18]))) ∧
    ∃ e K, (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,0,1+9*DecimalDigits.carry (columnSum d L) (L-3),
        9+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      ((DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 0 ∧
        (wordPrefix (columnSum e K) 5 = [7,11,9,10,4] ∨
         wordPrefix (columnSum e K) 5 = [7,11,9,10,9])) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,10,8]) ∨
       (DecimalDigits.carry (columnSum d L) (L-3) = 1 ∧
        DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
         wordPrefix (columnSum e K) 5 = [7,11,9,14,18]))) ∧
      wordPrefix (columnSum e K) 3 = [7,11,9] ∧
      7 ≤ L ∧ 9 ≤ t ∧
      ∃ p J, Canonical (orbit 196 (t-2)) p J ∧
      Admissible J (columnSum p J) ∧ J+1 = K ∧
      6 ≤ J ∧ 7 ≤ K ∧ 8 ≤ t-1 ∧
      nextWidth (columnSum p J) J = K ∧
      (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
      carry (columnSum p J) J = 1 ∧
      SevenElevenNineGrowingPorts (columnSum p J) J ∧
      carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
      wordPrefix (columnSum p J) 3 =
        [16,13,5+9*carry (columnSum p J) (J-2)] ∧
      SixteenThirteenEarlierAt (t-2) J (carry (columnSum p J) (J-2)) p := by
  have hOld := actual_zero_theta_epsilon_zero_flat_history t L d hL hd hPorts
  rcases hOld.2 with ⟨e,K,he,hKL,hwidth,hcols,hcarry,hno,hcases⟩
  have hH3 : wordPrefix (columnSum e K) 3 = [7,11,9] := by
    have slice : ∀ x y : Nat, wordPrefix (columnSum e K) 5 = [7,11,9,x,y] →
        wordPrefix (columnSum e K) 3 = [7,11,9] := by
      intro x y hx
      have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hx
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hx
      have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hx
      change columnSum e K 0 = 7 at h0
      change columnSum e K 1 = 11 at h1
      change columnSum e K 2 = 9 at h2
      change [columnSum e K 0,columnSum e K 1,columnSum e K 2] = _
      rw [h0,h1,h2]
    rcases hcases with ⟨_,_,h5 | h5⟩ | ⟨_,_,h5⟩ | ⟨_,_,h5⟩
    · exact slice 10 4 h5
    · exact slice 10 9 h5
    · exact slice 10 8 h5
    · exact slice 14 18 h5
  have hAnc := actual_seven_eleven_nine_growing_ancestry
    (t-1) K e (by omega) he hH3
  have hClocks : 7 ≤ K ∧ 8 ≤ t-1 := by
    rcases hAnc with ⟨p,J,_hp,_ha,_hJK,_hJ,hK,hT,_rest⟩
    exact ⟨hK,hT⟩
  refine ⟨hOld,e,K,⟨he,hKL,hwidth,hcols,hcarry,hno,hcases⟩,
    hH3,by omega,by omega,?_⟩
  simpa only [Nat.sub_sub,Nat.reduceAdd] using hAnc

#print axioms actual_zero_theta_epsilon_zero_growing_history
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroGrowingHistory
