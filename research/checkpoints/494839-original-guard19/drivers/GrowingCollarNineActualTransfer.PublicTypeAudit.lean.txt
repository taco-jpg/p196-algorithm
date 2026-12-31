import P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer

namespace P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.PublicTypeAudit
open DecimalDigits FoldedDecimal CarryHistory
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.GrowingCollarNineContinuation
open P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns

set_option autoImplicit false
set_option Elab.async false
noncomputable section

example : (Nat → Nat) → Nat → Nat → Agent107.FoldedTransducer.Word := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actualWord

example : Nat → List Run := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.seventhRuns

example : List Nat := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.seventhPattern

example : Fin 8 → Option Nat := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.seventhProfile

example : Nat → List Run := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenthRuns

example : List Nat := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenthPattern

example : Fin 9 → Option Nat := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenthProfile

example : List Run := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenthResidualZeroRuns

example : List Run := P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenthInputZeroRuns

example (m : Nat) (i : Fin 8) :
    ((seventhRuns m).getD i.val (0,0)).2 =
      if i.val = 3 then m else 1 := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.seventh_lengths m i

example (n : Nat) (i : Fin 9) :
    ((tenthRuns n).getD i.val (0,0)).2 =
      if i.val = 4 then n else 1 := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenth_lengths n i

example (m : Nat) :
    expand (seventhRuns m) = (seventhWord m).pairs := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.seventh_expansion m

example (n : Nat) (hn : 0 < n) :
    Reduced (tenthRuns n) ∧
      expand (tenthRuns n) = (tenthWord n).pairs ∧
      (tenthRuns n).map Prod.fst = tenthPattern := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenth_positive_encoding n hn

example :
    Reduced tenthResidualZeroRuns ∧
    expand tenthResidualZeroRuns = (tenthWord 0).pairs ∧
    Reduced tenthInputZeroRuns ∧
    expand tenthInputZeroRuns = tenthZero.pairs ∧
    tenthResidualZeroRuns.length = 8 ∧ tenthInputZeroRuns.length = 7 := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenth_zero_encodings

example (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q) :
    actualWord q L (t+1) = stepWord (actualWord q L t) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_word_succ q L t ha

example (q : Nat → Nat) (L t n : Nat)
    (ha : Admissible L q)
    (hentry : actualWord q L t = seventhWord (n+1)) :
    actualWord q L (t+3) = tenthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_three_edge q L t n ha hentry

example (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hentry : actualWord q L t = seventhWord 0) :
    actualWord q L (t+3) = tenthZero := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_three_edge_input_zero q L t ha hentry

example (q : Nat → Nat) (L t n : Nat)
    (ha : Admissible L q) (hn : 0 < n)
    (hentry : actualWord q L t = seventhWord (n+1)) :
    actualRuns q L (t+3) = tenthRuns n ∧
    centerWord (rows q L (t+3)) (fullWidth q L (t+3)) = [0] ∧
    ∀ i : Fin 9, actualLengths q L 9 (t+3) i =
      if i.val = 4 then n else 1 := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_tenth_coordinates q L t n ha hn hentry

example (q : Nat → Nat) (L threshold t K : Nat)
    (hcontrol : ActualControl q L threshold seventhPattern [] K t)
    (hfits : ∀ i : Fin 8,
      coordinateMatch (seventhProfile i) K (actualLengths q L 8 t i)) :
    let m := actualLengths q L 8 t ⟨3,by decide⟩;
    K ≤ m ∧ actualWord q L t = seventhWord m := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_seventh_of_match q L threshold t K hcontrol hfits

example (q : Nat → Nat) (L threshold : Nat)
    (ha : Admissible L q)
    (hsource : Profile (ActualControl q L threshold seventhPattern [])
      (actualLengths q L 8) seventhProfile) :
    Profile (ActualControl q L threshold tenthPattern [0])
      (actualLengths q L 9) tenthProfile := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.cofinal_seventh_to_tenth q L threshold ha hsource

end

#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.seventh_lengths
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenth_lengths
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.seventh_expansion
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenth_positive_encoding
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.tenth_zero_encodings
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_word_succ
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_three_edge
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_three_edge_input_zero
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_tenth_coordinates
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.actual_seventh_of_match
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.cofinal_seventh_to_tenth

end P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer.PublicTypeAudit
