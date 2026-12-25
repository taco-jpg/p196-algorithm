import P196.Actual196NongrowthAdjacency.GrowingThirteenZeroZeroOneWidthTenControl

/-!
Fully expanded intended type for the one width-ten case-001 control.
This audit is UNCOMPILED and makes no acceptance claim.
The literal digit function is expanded; no candidate helper is used.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Lychrel196 DecimalDigits

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenZeroZeroOneWidthTenControl.positive_case001_width_ten_control :
    let d : Nat → Nat := (fun i : Nat => match i with
      | 0 => 6
      | 1 => 2
      | 2 => 3
      | 3 => 6
      | 4 => 4
      | 5 => 5
      | 6 => 6
      | 7 => 2
      | 8 => 3
      | 9 => 7
      | _ => 0);
    0 < (399180470 : Nat) ∧
    orbit 399180470 (6 - 2) = 7326546326 ∧
    Canonical (orbit 399180470 (6 - 2)) d 10 ∧
    columnSum d 10 0 = 13 ∧
    columnSum d 10 1 = 5 ∧
    columnSum d 10 2 = 5 ∧
    columnSum d 10 3 = 12 ∧
    (10 : Nat) < 11)

#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenZeroZeroOneWidthTenControl.positive_case001_width_ten_control
