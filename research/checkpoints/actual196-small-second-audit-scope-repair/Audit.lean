import P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false

open P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallFifthGrowingHistory
open P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory

#check @P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.extend_small_second_history
example
    (t W c : Nat) (d e : Nat → Nat) (K : Nat)
    (history : GrowingHistory t W c d e K) :
    SmallSecondHistory t W c d e K :=
  P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.extend_small_second_history t W c d e K history
#print axioms P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.extend_small_second_history

#check @P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.small_second_history_forget
example
    (t W c : Nat) (d e : Nat → Nat) (K : Nat)
    (history : SmallSecondHistory t W c d e K) :
    GrowingHistory t W c d e K :=
  P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.small_second_history_forget t W c d e K history
#print axioms P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.small_second_history_forget

#check @P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.actual_one_four_four_eleven_small_second_history
example
    (t W c : Nat) (d : Nat → Nat)
    (cbit : c<2) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,4,11,2+c]) :
    ∃ e K, SmallSecondHistory t W c d e K :=
  P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.actual_one_four_four_eleven_small_second_history t W c d cbit room can word
#print axioms P196.Actual196NongrowthAdjacency.OneFourFourElevenSmallSecondHistory.actual_one_four_four_eleven_small_second_history

example
    (t W c : Nat) (d e : Nat → Nat) (K : Nat)  :
    SmallSecondHistory t W c d e K ↔
      (LargeSecondHistory t W c d e K ∧
  ∃ n, n<2 ∧ wordPrefix (columnSum e K) 5=[10,3,1,9,12+c] ∧
    [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
     DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
     DecimalDigits.carry (columnSum e K) 4,DecimalDigits.carry (columnSum e K) 5]=
      [0,1,0,0,0,1] ∧
    [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
     DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
     DecimalDigits.carry (columnSum e K) (K-4),DecimalDigits.carry (columnSum e K) (K-5)]=
      [1,0,0,1,1,n]) := by
  rfl

example
    (t W c : Nat) (d e : Nat → Nat) (K : Nat)  :
    GrowingHistory t W c d e K ↔
      (Canonical (orbit 196 t) d W ∧ 5≤W ∧ c<2 ∧
  wordPrefix (columnSum d W) 5=[1,4,4,11,2+c] ∧
  0<t ∧ 6≤W ∧ PreviousColumnRow t W d e K 1 ∧ 6≤K ∧
  ∃ x n, x<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*x,1,9,12+c] ∧
    [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
     DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
     DecimalDigits.carry (columnSum e K) 4,DecimalDigits.carry (columnSum e K) 5]=
      [0,1,x,0,0,1] ∧
    [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
     DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
     DecimalDigits.carry (columnSum e K) (K-4),DecimalDigits.carry (columnSum e K) (K-5)]=
      [1,x,0,1,1,n]) := by
  rfl

example
    (t W c : Nat) (d e : Nat → Nat) (K : Nat)  :
    LargeSecondHistory t W c d e K ↔
      (GrowingHistory t W c d e K ∧
  (columnSum e K 1=12 →
    3≤t ∧ ∃ f J g N n,
      PreviousColumnRow (t-1) K e f J 0 ∧ J=K ∧
      wordPrefix (columnSum f J) 5=[5,6,0,9,16] ∧
      [DecimalDigits.carry (columnSum f J) 0,DecimalDigits.carry (columnSum f J) 1,
       DecimalDigits.carry (columnSum f J) 2,DecimalDigits.carry (columnSum f J) 3,
       DecimalDigits.carry (columnSum f J) 4,DecimalDigits.carry (columnSum f J) 5]=
        [0,0,0,0,0,1] ∧
      [DecimalDigits.carry (columnSum f J) J,DecimalDigits.carry (columnSum f J) (J-1),
       DecimalDigits.carry (columnSum f J) (J-2),DecimalDigits.carry (columnSum f J) (J-3),
       DecimalDigits.carry (columnSum f J) (J-4),DecimalDigits.carry (columnSum f J) (J-5)]=
        [0,0,0,1,1,c] ∧
      PreviousColumnRow ((t-1)-1) J f g N 1 ∧ 6≤N ∧ n<2 ∧
      wordPrefix (columnSum g N) 5=[14,10,9,9,6] ∧
      [DecimalDigits.carry (columnSum g N) 0,DecimalDigits.carry (columnSum g N) 1,
       DecimalDigits.carry (columnSum g N) 2,DecimalDigits.carry (columnSum g N) 3,
       DecimalDigits.carry (columnSum g N) 4,DecimalDigits.carry (columnSum g N) 5]=
        [0,1,1,1,1,0] ∧
      [DecimalDigits.carry (columnSum g N) N,DecimalDigits.carry (columnSum g N) (N-1),
       DecimalDigits.carry (columnSum g N) (N-2),DecimalDigits.carry (columnSum g N) (N-3),
       DecimalDigits.carry (columnSum g N) (N-4),DecimalDigits.carry (columnSum g N) (N-5)]=
        [1,1,0,0,0,n])) := by
  rfl
