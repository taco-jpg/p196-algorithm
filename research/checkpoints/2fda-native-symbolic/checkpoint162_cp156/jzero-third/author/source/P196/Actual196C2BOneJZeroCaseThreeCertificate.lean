import P196.Actual196C2BOneJZeroCaseThreeCertificateSixChunk02
import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk05

/-!
The two exact root conjunctions used by the guarded third-form actual obstruction.
All displayed row proofs are assembled from the nine earlier chunks; no table
is recomputed here. The actual-time and reflection frameworks are unchanged.
-/
namespace Actual196C2BOneJZeroCaseThreeCertificate

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem case_three_six_alternatives_dead :
    SixAncestorDead [1,5,8,17,3,11] ∧
    SixAncestorDead [11,8,9,5,3,0] ∧
    SixAncestorDead [11,8,9,5,12,0] ∧
    SixAncestorDead [11,8,18,5,3,0] ∧
    SixAncestorDead [11,8,18,5,12,0] ∧
    SixAncestorDead [11,8,18,5,12,9] ∧
    SixAncestorDead [11,8,18,14,3,0] ∧
    SixAncestorDead [11,8,18,14,12,0] ∧
    SixAncestorDead [11,8,18,14,12,9] ∧
    SixAncestorDead [11,17,18,5,3,0] ∧
    SixAncestorDead [11,17,18,5,12,0] ∧
    SixAncestorDead [11,17,18,5,12,9] ∧
    SixAncestorDead [11,17,18,14,3,0] ∧
    SixAncestorDead [11,17,18,14,12,0] ∧
    SixAncestorDead [11,17,18,14,12,9] ∧ True := by
  exact ⟨six_chunk00_rows_dead.1,six_chunk01_rows_dead.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,six_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,six_chunk02_rows_dead.1,six_chunk02_rows_dead.2.2.2.1,six_chunk02_rows_dead.2.2.2.2.1,six_chunk02_rows_dead.2.2.2.2.2.2.1,six_chunk02_rows_dead.2.2.2.2.2.2.2.2.1,True.intro⟩

theorem case_three_seven_roots_dead :
    SevenAncestorDead [11,8,9,5,12,9,9] ∧
    SevenAncestorDead [11,8,9,5,12,9,10] ∧
    SevenAncestorDead [11,8,9,5,12,9,11] ∧
    SevenAncestorDead [11,8,9,5,12,9,12] ∧
    SevenAncestorDead [11,8,9,5,12,9,13] ∧
    SevenAncestorDead [11,8,9,5,12,9,14] ∧
    SevenAncestorDead [11,8,9,5,12,9,15] ∧
    SevenAncestorDead [11,8,9,5,12,9,16] ∧
    SevenAncestorDead [11,8,9,5,12,9,17] ∧ True := by
  exact ⟨seven_chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,True.intro⟩

#print axioms case_three_six_alternatives_dead
#print axioms case_three_seven_roots_dead

end Actual196C2BOneJZeroCaseThreeCertificate
