import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion
import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory
import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthRows
import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroSixthSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroSixthSelection
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthRows
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroSixthSelection
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory
set_option autoImplicit false
set_option Elab.async false

open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion

example (t W : Nat) (d : Nat → Nat) (n : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.PoneTerminalCutChain t W d n = (
PoneEarlierChain t W d n ∧
  Canonical (orbit 196 t) d W ∧ n<2 ∧
  wordPrefix (columnSum d W) 6=[5,6,8,9,13,10+4*n] ∧
  DecimalDigits.carry (columnSum d W) (W-6)=n ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[2,13,3,9,16,14+2*n] ∧
    DecimalDigits.carry (columnSum a A) 5=1 ∧
    DecimalDigits.carry (columnSum a A) (A-5)=1 ∧
    DecimalDigits.carry (columnSum a A) (A-6)=1 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[1,6,11,14,7,17+n] ∧
    DecimalDigits.carry (columnSum b B) 5=0 ∧
    DecimalDigits.carry (columnSum b B) (B-5)=1 ∧
    DecimalDigits.carry (columnSum b B) (B-6)=0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 1 ∧ C+1=B ∧
    ∃ u v, u<2 ∧ v<2 ∧
      wordPrefix (columnSum c C) 6=[10,5+9*u,6+9*v,17,9,7+n] ∧
      DecimalDigits.carry (columnSum c C) 5=1 ∧
      DecimalDigits.carry (columnSum c C) (C-5)=0 ∧ (u=1 ∨ v=1)
    ) := by
  rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.PoneTerminalCutSelectedHistory t W d e K mode = (
PoneSelectedSixthEightHistory t W d e K mode ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → 0=1 ∧ n=1) ∧ (K=10 → n=0) ∧
    ∃ h J, EarlierIncomingHistory (t-1) K e h J 0 p 0 ∧
      Canonical (orbit 196 (t-2)) h J ∧ 3≤t ∧
      columnSum e K 5=1+9*n ∧
      (p=0 → n=1 ∧ columnSum h J 5=5 ∧
        DecimalDigits.carry (columnSum h J) (J-6)=0) ∧
      (p=1 → PoneTerminalCutChain (t-2) J h n)
    ) := by
  rfl

example (t W : Nat) (d : Nat → Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.ActualPoneTerminalCutSelectedHistory t W d = (
ActualPoneSelectedSixthEightHistory t W d ∧
    ∃ e K, PoneTerminalCutSelectedHistory t W d e K 1
    ) := by
  rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory.PoneEarlierChain t W d n = (
Canonical (orbit 196 t) d W ∧ n<2 ∧
  wordPrefix (columnSum d W) 6=[5,6,8,9,13,10+4*n] ∧
  DecimalDigits.carry (columnSum d W) (W-6)=n ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[2,13,3,9,16,14+2*n] ∧
    DecimalDigits.carry (columnSum a A) 5=1 ∧
    DecimalDigits.carry (columnSum a A) (A-5)=1 ∧
    DecimalDigits.carry (columnSum a A) (A-6)=1 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[1,6,11,14,7,17+n] ∧
    DecimalDigits.carry (columnSum b B) 5=0 ∧
    DecimalDigits.carry (columnSum b B) (B-5)=1 ∧
    DecimalDigits.carry (columnSum b B) (B-6)=0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 1 ∧ C+1=B ∧
    ∃ u v, u<2 ∧ v<2 ∧
      wordPrefix (columnSum c C) 6=[10,5+9*u,6+9*v,17,9,7+n] ∧
      DecimalDigits.carry (columnSum c C) 5=1 ∧
      DecimalDigits.carry (columnSum c C) (C-5)=0
    ) := by
  rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory.PoneSelectedSixthEightHistory t W d e K mode = (
SelectedSixthEightHistory t W d e K mode ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → 0=1 ∧ n=1) ∧ (K=10 → n=0) ∧
    ∃ h J, EarlierIncomingHistory (t-1) K e h J 0 p 0 ∧
      Canonical (orbit 196 (t-2)) h J ∧ 3≤t ∧
      columnSum e K 5=1+9*n ∧
      (p=0 → n=1 ∧ columnSum h J 5=5 ∧
        DecimalDigits.carry (columnSum h J) (J-6)=0) ∧
      (p=1 → PoneEarlierChain (t-2) J h n)
    ) := by
  rfl

example (t W : Nat) (d : Nat → Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory.ActualPoneSelectedSixthEightHistory t W d = (
ActualSelectedSixthEightHistory t W d ∧
    ∃ e K, PoneSelectedSixthEightHistory t W d e K 1
    ) := by
  rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) : Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode = (

  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode
    ) := by
  rfl

example (q : Nat → Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.LowFive q = (

  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
   DecimalDigits.carry q 2,DecimalDigits.carry q 3,
   DecimalDigits.carry q 4,DecimalDigits.carry q 5]
    ) := by
  rfl

example (q : Nat → Nat) (K : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.HighFive q K = (

  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
   DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
   DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]
    ) := by
  rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.IncomingHistory t W d e K mode z = (

  PreviousColumnRow t W d e K mode ∧
  wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] ∧
  mode=1 ∧ K+1=W ∧ 9≤K ∧ 10≤W ∧ 2≤t ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7+z] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → z=1 ∧ n=1) ∧ (K=10 → n=0)
    ) := by
  rfl

example (t W : Nat) (d : Nat → Nat) (z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.ActualHistory t W d z = (

  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] ∧
  0<t ∧ ∃ e K, IncomingHistory t W d e K 1 z
    ) := by
  rfl

example (p z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.earlierRows p z = (

  if p=0 then [[5,1,18,14,3]]
  else [[5,6,8,9,13+z],[5,6,8,14,13]]
    ) := by
  rfl

example (q : Nat → Nat) (J p z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.EarlierAlternatives q J p z = (

  (p=0 ∧ wordPrefix q 5=[5,1,18,14,3] ∧
    LowFive q=[0,0,0,1,1,0] ∧ HighFive q J=[0,0,1,1,0,z] ∧
    10≤J ∧ (J=10 → z=0)) ∨
  (p=1 ∧ wordPrefix q 5=[5,6,8,9,13+z] ∧
    LowFive q=[0,0,0,0,0,1] ∧ HighFive q J=[0,0,0,1,1,1-z] ∧
    (J=9 → z=1) ∧ (J=10 → z=0)) ∨
  (p=1 ∧ wordPrefix q 5=[5,6,8,14,13] ∧
    LowFive q=[0,0,0,0,1,1] ∧ HighFive q J=[0,0,0,1,1,z] ∧
    10≤J ∧ (J=10 → z=1))
    ) := by
  rfl

example
    (t K : Nat) (e h : Nat → Nat) (J mode p z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.EarlierIncomingHistory t K e h J mode p z = (

  PreviousColumnRow t K e h J mode ∧ mode=0 ∧ J=K ∧ 9≤J ∧
    EarlierAlternatives (columnSum h J) J p z
    ) := by
  rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.TwoStepHistory t W d e K mode z = (

  IncomingHistory t W d e K mode z ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7+z] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → z=1 ∧ n=1) ∧ (K=10 → n=0) ∧
    ∃ h J, EarlierIncomingHistory (t-1) K e h J 0 p z ∧
      Canonical (orbit 196 (t-2)) h J ∧ 3≤t
    ) := by
  rfl

example (t W : Nat) (d : Nat → Nat) (z : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory.ActualTwoStepHistory t W d z = (

  ActualHistory t W d z ∧ ∃ e K, TwoStepHistory t W d e K 1 z
    ) := by
  rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroSixthSelection.SelectedSixthEightHistory t W d e K mode = (

  TwoStepHistory t W d e K mode 0 ∧ columnSum d W 5=8 ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → 0=1 ∧ n=1) ∧ (K=10 → n=0) ∧
    ∃ h J, EarlierIncomingHistory (t-1) K e h J 0 p 0 ∧
      Canonical (orbit 196 (t-2)) h J ∧ 3≤t ∧
      columnSum e K 5=1+9*n ∧
      (p=0 → n=1 ∧ columnSum h J 5=5 ∧
        DecimalDigits.carry (columnSum h J) (J-6)=0)
    ) := by
  rfl

example (t W : Nat) (d : Nat → Nat) : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroSixthSelection.ActualSelectedSixthEightHistory t W d = (

  ActualTwoStepHistory t W d 0 ∧
    ∃ e K, SelectedSixthEightHistory t W d e K 1
    ) := by
  rfl

example : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation.growingSourceWords = (

  [[10,4,5,3,2],[10,4,5,3,11],[10,4,5,12,2],[10,4,5,12,11],[10,4,14,3,2],[10,4,14,3,11],[10,4,14,12,2],[10,4,14,12,11],[10,13,5,3,2],[10,13,5,3,11],[10,13,5,12,2],[10,13,5,12,11],[10,13,14,3,2],[10,13,14,3,11],[10,13,14,12,2],[10,13,14,12,11]]
    ) := by
  rfl

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,5,6,17,9]) : False := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.actual_ten_five_six_seventeen_nine_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.actual_ten_five_six_seventeen_nine_impossible

example
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat)
    (history : PoneTerminalCutSelectedHistory t W d e K mode) :
    PoneSelectedSixthEightHistory t W d e K mode := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.pone_terminal_cut_forget t W d e K mode history

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.pone_terminal_cut_forget

example
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat)
    (history : PoneSelectedSixthEightHistory t W d e K mode) :
    PoneTerminalCutSelectedHistory t W d e K mode := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.refine_supplied_pone_terminal_cut t W d e K mode history

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.refine_supplied_pone_terminal_cut

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,11,7,17])
    (sixth : columnSum d W 5=8) :
    ActualPoneTerminalCutSelectedHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.actual_pone_terminal_cut_history t W d room can word sixth

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion.actual_pone_terminal_cut_history

example (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v < 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,5,13,v]) : False := by
  exact Actual196BandP1TerminalHistories.actual_one_five_thirteen_small_impossible t L v d hL hv hd hp
