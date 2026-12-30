import P196.Actual196SourceNineE8HighFourthIncoming
import P196.Actual196ElevenTwelveTwoElevenObstruction

/-! Strengthen the SAME retained high-fourth ancestry by its first source bit.
Every canonical row, width, complete map, mode and scalar tail is retained. -/
namespace Actual196SourceNineE8HighFourthFirstBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196SourceNineE8HighFourthIncoming
open Actual196ElevenTwelveTwoElevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000



def HighFourthGrowingSourceFirstBitZero (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ G K p q r s n,
    Canonical (orbit 196 (t-1)) G K ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum G K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum G K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum G K) K=1 ∧
    p<2 ∧ p=0 ∧ q<2 ∧ r<2 ∧ s<2 ∧ n<2 ∧
    wordPrefix (columnSum G K) 6=[11,3+9*p,2+9*q,2+9*r,6+9*s,1+9*n] ∧
    OverflowTail [5,5,4,8,7] (segment (columnSum G K) 1 5) 11 1 1

theorem refine_high_fourth_growing_first_bit
    (t L : Nat) (d : Nat → Nat) (old : HighFourthGrowingSource t L d) :
    HighFourthGrowingSourceFirstBitZero t L d := by
  obtain ⟨G,K,p,q,r,s,n,hG,hK,hKL,hw,hmap,hg,hp,hq,hr,hs,hn,hpre,htail⟩ := old
  have hp0 := actual_eleven_source_first_bit_zero (t-1) K p q G
    (by omega) hp hq hG (by exact congrArg (List.take 3) hpre)
  exact ⟨G,K,p,q,r,s,n,hG,hK,hKL,hw,hmap,hg,hp,hp0,hq,hr,hs,hn,hpre,htail⟩

theorem high_fourth_first_bit_preserves_growing_source
    (t L : Nat) (d : Nat → Nat) (hnew : HighFourthGrowingSourceFirstBitZero t L d) :
    HighFourthGrowingSource t L d := by
  obtain ⟨G,K,p,q,r,s,n,hG,hK,hKL,hw,hmap,hg,hp,_hp0,hq,hr,hs,hn,hpre,htail⟩ := hnew
  exact ⟨G,K,p,q,r,s,n,hG,hK,hKL,hw,hmap,hg,hp,hq,hr,hs,hn,hpre,htail⟩


def E8HighFourthFirstBitAncestry (t L : Nat) (B : Nat → Nat) : Prop :=
  11≤L ∧
  ∃ C K, Canonical (orbit 196 (t-1)) C K ∧ K=L ∧
    nextWidth (columnSum C K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum C K) K i=columnSum B L i) ∧
    DecimalDigits.carry (columnSum C K) K=0 ∧
    wordPrefix (columnSum C K) 6=[9,1,1,18,13,9] ∧
    NoOverflow [18,2,3,17,8,0] (wordPrefix (columnSum C K) 6) 0 0 ∧
    ∃ D J, Canonical (orbit 196 (t-2)) D J ∧ J=K ∧
      nextWidth (columnSum D J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum D J) J i=columnSum C K i) ∧
      DecimalDigits.carry (columnSum D J) J=0 ∧
      wordPrefix (columnSum D J) 6=[4,10,10,8,16,14] ∧
      NoOverflow [9,1,1,18,13,9] (wordPrefix (columnSum D J) 6) 0 0 ∧
      ∃ E V, Canonical (orbit 196 (t-3)) E V ∧ V=J ∧
        nextWidth (columnSum E V) V=J ∧
        (∀ i, i<J → nextColumns (columnSum E V) V i=columnSum D J i) ∧
        DecimalDigits.carry (columnSum E V) V=0 ∧
        wordPrefix (columnSum E V) 6=[2,5,5,4,8,7] ∧
        NoOverflow [4,10,10,8,16,14] (wordPrefix (columnSum E V) 6) 0 0 ∧
        HighFourthGrowingSourceFirstBitZero (t-3) V E

theorem refine_high_fourth_first_bit_ancestry
    (t L : Nat) (B : Nat → Nat) (old : E8HighFourthIncomingAncestry t L B) :
    E8HighFourthFirstBitAncestry t L B := by
  obtain ⟨hwidth,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
    D,J,hD,hJK,hwD,hmapD,hoD,hpD,hDtail,
    E,V,hE,hVJ,hwE,hmapE,hoE,hpE,hEtail,hGrowing⟩ := old
  have hnew := refine_high_fourth_growing_first_bit (t-3) V E hGrowing
  exact ⟨hwidth,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
    D,J,hD,hJK,hwD,hmapD,hoD,hpD,hDtail,
    E,V,hE,hVJ,hwE,hmapE,hoE,hpE,hEtail,hnew⟩

theorem actual_eighteen_two_three_high_first_bit
    (t L : Nat) (B : Nat → Nat) (hL : 6≤L)
    (hB : Canonical (orbit 196 t) B L)
    (hpB : wordPrefix (columnSum B L) 6=[18,2,3,17,8,0]) :
    E8HighFourthFirstBitAncestry t L B := by
  exact refine_high_fourth_first_bit_ancestry t L B
    (actual_eighteen_two_three_high_incoming t L B hL hB hpB)

#print axioms refine_high_fourth_growing_first_bit
#print axioms high_fourth_first_bit_preserves_growing_source
#print axioms refine_high_fourth_first_bit_ancestry
#print axioms actual_eighteen_two_three_high_first_bit

end Actual196SourceNineE8HighFourthFirstBit
