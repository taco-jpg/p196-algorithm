import P196.CarrySwitchRunControl

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace N152CarrySeparation.CarrySwitchRunControl
open Agent109 PaperThreeRun
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchRunPairing
open Agent107.FoldedTransducer

example :
  (∀ (labels : List Nat) (center : Option Nat),
   Nat) :=
  @N152CarrySeparation.CarrySwitchRunControl.centerInlet

example :
  (∀ (labels : List Nat) (center : Option Nat),
   Nat) :=
  @N152CarrySeparation.CarrySwitchRunControl.finalCarry

example :
  (∀ (labels : List Nat) (center : Option Nat),
   Nat) :=
  @N152CarrySeparation.CarrySwitchRunControl.finalDelay

example :
  (∀ (labels : List Nat) (center : Option Nat),
   State) :=
  @N152CarrySeparation.CarrySwitchRunControl.terminalState

example :
  (∀ (rs : List Run) (center : Option Nat),
   Agent107.FoldedTransducer.Word) :=
  @N152CarrySeparation.CarrySwitchRunControl.completeOutput

example :
  (∀ (rs : List Run) (e : Nat) (hp : Positive rs) (hLetters : ∀ r ∈ rs, r.1≤18) (he : e≤1),
   exitCarry (expand rs) e = labelExit (rs.map Prod.fst) e) :=
  @N152CarrySeparation.CarrySwitchRunControl.exit_positive_runs

example :
  (∀ (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q) (rs : List Run) (hp : Positive rs) (hExpand : expand rs=halfWord q L),
   DecimalDigits.carry q (L/2) = labelExit (rs.map Prod.fst) 0 ∧
       exitCarry (halfWord q L ++ centerWord q L) 0 =
         centerInlet (rs.map Prod.fst) (inputCenter L q) ∧
       DecimalDigits.carry q L = finalCarry (rs.map Prod.fst) (inputCenter L q) ∧
       terminalExtra (actualState L q (L/2)) (inputCenter L q) =
         terminalExtra (terminalState (rs.map Prod.fst) (inputCenter L q))
           (inputCenter L q) ∧
       terminalCenter (actualState L q (L/2)) (inputCenter L q) =
         terminalCenter (terminalState (rs.map Prod.fst) (inputCenter L q))
           (inputCenter L q)) :=
  @N152CarrySeparation.CarrySwitchRunControl.original_terminal_control

example :
  (∀ (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q) (rs : List Run) (hp : Positive rs) (hExpand : expand rs=halfWord q L),
   foldPrefix (FoldedDecimal.nextWidth q L) (FoldedDecimal.nextColumns q L) =
         completeOutput rs (inputCenter L q)) :=
  @N152CarrySeparation.CarrySwitchRunControl.original_complete_control_expansion

#print axioms N152CarrySeparation.CarrySwitchRunControl.exit_positive_runs
#print axioms N152CarrySeparation.CarrySwitchRunControl.original_terminal_control
#print axioms N152CarrySeparation.CarrySwitchRunControl.original_complete_control_expansion

end N152CarrySeparation.CarrySwitchRunControl
end
