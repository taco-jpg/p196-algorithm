import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation
set_option autoImplicit false
set_option Elab.async false

example : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.growingSourceWords = (
  [[10,4,5,3,2],[10,4,5,3,11],[10,4,5,12,2],[10,4,5,12,11],[10,4,14,3,2],[10,4,14,3,11],[10,4,14,12,2],[10,4,14,12,11],[10,13,5,3,2],[10,13,5,3,11],[10,13,5,12,2],[10,13,5,12,11],[10,13,14,3,2],[10,13,14,3,11],[10,13,14,12,2],[10,13,14,12,11]]) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.growingSourceWords

example : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.retainedGrowingWords = (
  [[10,4,5,3,2],[10,4,5,3,11],[10,4,5,12,2],[10,4,5,12,11],[10,4,14,3,2],[10,4,14,3,11],[10,4,14,12,2],[10,4,14,12,11],[10,13,5,3,2],[10,13,5,3,11],[10,13,5,12,2],[10,13,5,12,11],[10,13,14,12,2],[10,13,14,12,11]]) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.retainedGrowingWords

example (t W : Nat) (d : Nat → Nat) (z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.PZeroSourceHistory t W d z = (
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[5,1,18,14,3] ∧ z<2 ∧ 10≤W ∧
  LowFive (columnSum d W)=[0,0,0,1,1,0] ∧
  HighFive (columnSum d W) W=[0,0,1,1,0,z] ∧ (W=10 → z=0) ∧
  ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 5=[2,10,18,16,11] ∧
  ∃ f L, PreviousColumnRow (t-1) K e f L 0 ∧ L=K ∧
    wordPrefix (columnSum f L) 5=[1,5,9,8,5] ∧
  ∃ g M, PreviousColumnRow ((t-1)-1) L f g M 1 ∧ M+1=L ∧ 9≤M ∧
    Canonical (orbit 196 (t-3)) g M ∧ 4≤t ∧
    wordPrefix (columnSum g M) 5∈retainedGrowingWords) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.PZeroSourceHistory

example
    (t K : Nat) (e h : Nat → Nat) (J mode z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.AttachedPZeroHistory t K e h J mode z = (
  EarlierIncomingHistory t K e h J mode 0 z ∧
  PZeroSourceHistory (t-1) J h z) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.AttachedPZeroHistory

example (q : Nat → Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.LowFive q = (
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
   DecimalDigits.carry q 2,DecimalDigits.carry q 3,
   DecimalDigits.carry q 4,DecimalDigits.carry q 5]) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.LowFive

example (q : Nat → Nat) (K : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.HighFive q K = (
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
   DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
   DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.HighFive

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) : Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode = (
  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

#check Actual196TwoFourteenOuterDescent.PreviousColumnRow

example (q : Nat → Nat) (J p z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.EarlierAlternatives q J p z = (
  (p=0 ∧ wordPrefix q 5=[5,1,18,14,3] ∧
    LowFive q=[0,0,0,1,1,0] ∧ HighFive q J=[0,0,1,1,0,z] ∧
    10≤J ∧ (J=10 → z=0)) ∨
  (p=1 ∧ wordPrefix q 5=[5,6,8,9,13+z] ∧
    LowFive q=[0,0,0,0,0,1] ∧ HighFive q J=[0,0,0,1,1,1-z] ∧
    (J=9 → z=1) ∧ (J=10 → z=0)) ∨
  (p=1 ∧ wordPrefix q 5=[5,6,8,14,13] ∧
    LowFive q=[0,0,0,0,1,1] ∧ HighFive q J=[0,0,0,1,1,z] ∧
    10≤J ∧ (J=10 → z=1))) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.EarlierAlternatives

example
    (t K : Nat) (e h : Nat → Nat) (J mode p z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.EarlierIncomingHistory t K e h J mode p z = (
  PreviousColumnRow t K e h J mode ∧ mode=0 ∧ J=K ∧ 9≤J ∧
    EarlierAlternatives (columnSum h J) J p z) := by rfl

#check P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.EarlierIncomingHistory

example
    (t W : Nat) (d : Nat → Nat) (z : Nat)
    (room : 10≤W) (hz : z<2) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[5,1,18,14,3])
    (low : LowFive (columnSum d W)=[0,0,0,1,1,0])
    (high : HighFive (columnSum d W) W=[0,0,1,1,0,z])
    (corner : W=10 → z=0) : PZeroSourceHistory t W d z := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.actual_pzero_source_continuation t W d z room hz can word low high corner

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.actual_pzero_source_continuation

example
    (t K : Nat) (e h : Nat → Nat) (J mode z : Nat)
    (hz : z<2) (history : EarlierIncomingHistory t K e h J mode 0 z) :
    AttachedPZeroHistory t K e h J mode z := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.supplied_pzero_earlier_continuation t K e h J mode z hz history

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.supplied_pzero_earlier_continuation

example
    (t K : Nat) (e h : Nat → Nat) (J mode z : Nat)
    (history : AttachedPZeroHistory t K e h J mode z) :
    EarlierIncomingHistory t K e h J mode 0 z := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.attached_pzero_forgets t K e h J mode z history

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.attached_pzero_forgets

