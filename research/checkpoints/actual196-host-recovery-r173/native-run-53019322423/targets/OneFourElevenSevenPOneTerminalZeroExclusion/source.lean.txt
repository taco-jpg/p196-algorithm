import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows
import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory
import P196.Actual196BandP1TerminalHistories

/-! SOURCE_ONLY_UNCOMPILED.
Exclude only the SAME terminal u=v=0 subcase of the retained p1 history.
Three new inverse rows feed the existing CP162 actual [1,5,13,v<8]
exclusion. No reproof of that accepted endpoint is made. -/
namespace P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroSixthSelection
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "terminalChildPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory
  let declaration := `P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem row0 :
    prefixPredecessors [10,5,6,17,9]=[[5,2,13,8,4]] := by
  exact terminal_zero_predecessors ⟨0,by decide⟩
private theorem row1 :
    prefixPredecessors [5,2,13,8,4]=[[2,11,6,4,2]] := by
  exact terminal_zero_predecessors ⟨1,by decide⟩
private theorem row2 :
    prefixPredecessors [2,11,6,4,2]=[[1,5,13,1,11]] := by
  exact terminal_zero_predecessors ⟨2,by decide⟩

theorem actual_ten_five_six_seventeen_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,5,6,17,9]) : False := by
  obtain ⟨a,A,stepA,widthA,wordA⟩ := terminalChildPrivate[singleton_ng]
    t W d [10,5,6,17,9] [5,2,13,8,4] room can word row0 (by decide)
  obtain ⟨b,B,stepB,widthB,wordB⟩ := terminalChildPrivate[singleton_ng]
    (t-1) A a [5,2,13,8,4] [2,11,6,4,2] (by omega) stepA.1 wordA row1 (by decide)
  obtain ⟨c,C,stepC,widthC,wordC⟩ := terminalChildPrivate[singleton_ng]
    ((t-1)-1) B b [2,11,6,4,2] [1,5,13,1,11] (by omega) stepB.1 wordB row2 (by decide)
  have prefixFour := congrArg (fun xs : List Nat => xs.take 4) wordC
  change wordPrefix (columnSum c C) 4=[1,5,13,1] at prefixFour
  exact Actual196BandP1TerminalHistories.actual_one_five_thirteen_small_impossible
    (((t-1)-1)-1) C 1 c (by omega) (by decide) stepC.1 prefixFour

#print axioms actual_ten_five_six_seventeen_nine_impossible

def PoneTerminalCutChain (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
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

private theorem refine_chain
    (t W : Nat) (d : Nat → Nat) (n : Nat) (room : 7≤W)
    (history : PoneEarlierChain t W d n) :
    PoneTerminalCutChain t W d n := by
  have original := history
  obtain ⟨can,hn,wordD,upper,a,A,b,B,c,C,stepA,widthA,wordA,
    lowA5,highA5,highA6,stepB,widthB,wordB,lowB5,highB5,highB6,
    stepC,widthC,u,v,hu,hv,wordC,lowC5,highC5⟩ := history
  have noZero : ¬(u=0 ∧ v=0) := by
    rintro ⟨rfl,rfl⟩
    have prefixFive := congrArg (fun xs : List Nat => xs.take 5) wordC
    change wordPrefix (columnSum c C) 5=[10,5,6,17,9] at prefixFive
    exact actual_ten_five_six_seventeen_nine_impossible
      (((t-1)-1)-1) C c (by omega) stepC.1 prefixFive
  have positive : u=1 ∨ v=1 := by omega
  exact ⟨original,can,hn,wordD,upper,a,A,b,B,c,C,stepA,widthA,wordA,
    lowA5,highA5,highA6,stepB,widthB,wordB,lowB5,highB5,highB6,
    stepC,widthC,u,v,hu,hv,wordC,lowC5,highC5,positive⟩

def PoneTerminalCutSelectedHistory
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat) : Prop :=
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

def ActualPoneTerminalCutSelectedHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  ActualPoneSelectedSixthEightHistory t W d ∧
    ∃ e K, PoneTerminalCutSelectedHistory t W d e K 1

theorem pone_terminal_cut_forget
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat)
    (history : PoneTerminalCutSelectedHistory t W d e K mode) :
    PoneSelectedSixthEightHistory t W d e K mode := by
  exact history.1

#print axioms pone_terminal_cut_forget

theorem refine_supplied_pone_terminal_cut
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat)
    (history : PoneSelectedSixthEightHistory t W d e K mode) :
    PoneTerminalCutSelectedHistory t W d e K mode := by
  obtain ⟨p,n,hp,hn,wordE,lowE,highE,ninth,tenth,
    h,J,earlier,canH,age,sourceSixth,pZeroSelection,pOneContinuation⟩ := history.2
  have continuation : p=1 → PoneTerminalCutChain (t-2) J h n := by
    intro pOne
    have roomH : 9≤J := earlier.2.2.2.1
    exact refine_chain (t-2) J h n (by omega) (pOneContinuation pOne)
  exact ⟨history,p,n,hp,hn,wordE,lowE,highE,ninth,tenth,
    h,J,earlier,canH,age,sourceSixth,pZeroSelection,continuation⟩

#print axioms refine_supplied_pone_terminal_cut

theorem actual_pone_terminal_cut_history
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,11,7,17])
    (sixth : columnSum d W 5=8) :
    ActualPoneTerminalCutSelectedHistory t W d := by
  have original := actual_sixth_eight_pone_history t W d room can word sixth
  obtain ⟨e,K,history⟩ := original.2
  exact ⟨original,e,K,refine_supplied_pone_terminal_cut t W d e K 1 history⟩

#print axioms actual_pone_terminal_cut_history
end P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroExclusion
