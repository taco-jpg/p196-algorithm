import P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion
import P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallFifthGrowingHistory

/-! SOURCE_ONLY_UNCOMPILED.
The complete supplied GrowingHistory is retained on its original e/K.
Its existing LargeSecondHistory refiner is invoked once. Only the actual
neutral terminal is excluded; no predecessor witness is selected again. -/
namespace P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallFifthGrowingHistory
open P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion
set_option autoImplicit false
set_option Elab.async false

def SmallSecondHistory
    (t W c : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  LargeSecondHistory t W c d e K ∧
  ∃ n, n<2 ∧ wordPrefix (columnSum e K) 5=[10,3,1,9,12+c] ∧
    [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
     DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
     DecimalDigits.carry (columnSum e K) 4,DecimalDigits.carry (columnSum e K) 5]=
      [0,1,0,0,0,1] ∧
    [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
     DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
     DecimalDigits.carry (columnSum e K) (K-4),DecimalDigits.carry (columnSum e K) (K-5)]=
      [1,0,0,1,1,n]

theorem extend_small_second_history
    (t W c : Nat) (d e : Nat → Nat) (K : Nat)
    (history : GrowingHistory t W c d e K) :
    SmallSecondHistory t W c d e K := by
  have complete := extend_large_second_history t W c d e K history
  have retained := complete
  rcases history with
    ⟨_can,_room,_cbit,_word,_positive,_wide,_previous,_wideE,
      x,n,xbit,nbit,source,lower,reverse⟩
  have xzero : x=0 := by
    by_cases zero : x=0
    · exact zero
    · exfalso
      have one : x=1 := by omega
      have second : columnSum e K 1=3+9*x :=
        congrArg (fun xs : List Nat => xs.getD 1 0) source
      have twelve : columnSum e K 1=12 := by omega
      obtain ⟨_clock,f,J,g,N,_m,_previousF,_sameWidth,_sourceF,_lowerF,_reverseF,
        previousG,wideG,_mbit,sourceG,_lowerG,_reverseG⟩ := complete.2 twelve
      exact actual_fourteen_ten_nine_nine_six_impossible
        (((t-1)-1)-1) N g (by omega) previousG.1 sourceG
  rw [xzero] at source lower reverse
  exact ⟨retained,n,nbit,source,lower,reverse⟩

theorem small_second_history_forget
    (t W c : Nat) (d e : Nat → Nat) (K : Nat)
    (history : SmallSecondHistory t W c d e K) :
    GrowingHistory t W c d e K := by
  exact history.1.1

theorem actual_one_four_four_eleven_small_second_history
    (t W c : Nat) (d : Nat → Nat)
    (cbit : c<2) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,4,11,2+c]) :
    ∃ e K, SmallSecondHistory t W c d e K := by
  obtain ⟨e,K,history⟩ :=
    actual_one_four_four_eleven_growing_history t W c d cbit room can word
  exact ⟨e,K,extend_small_second_history t W c d e K history⟩

end P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory

#print axioms P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.extend_small_second_history
#print axioms P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.small_second_history_forget
#print axioms P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.actual_one_four_four_eleven_small_second_history
