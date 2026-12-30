import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk04

/-!
The exact 25 forbidden roots selected from the saved partial exploration.
This assembles only previously named row certificates. The remaining
seven concrete prefixes are intentionally outside this root list.
-/
namespace Actual196C2BOneJZeroFirstZeroCertificate

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def firstZeroForbiddenRoots : List (List Nat) :=
  [[10,3,4,0,5,2],
   [10,3,13,0,5,2],
   [10,3,13,0,5,11],
   [10,3,13,0,14,2],
   [10,3,13,0,14,11],
   [10,3,13,9,14,11],
   [10,3,4,0,5,3],
   [10,3,13,0,5,3],
   [10,3,13,0,5,12],
   [10,3,13,0,14,3],
   [10,3,13,0,14,12],
   [10,3,13,9,14,12],
   [10,3,4,0,6,4],
   [10,3,4,0,6,13],
   [10,3,13,0,6,4],
   [10,3,13,0,6,13],
   [10,3,13,0,15,4],
   [10,3,13,9,15,4],
   [10,3,13,9,15,13],
   [10,3,4,0,6,14],
   [10,3,13,0,6,5],
   [10,3,13,0,6,14],
   [10,3,13,0,15,5],
   [10,3,13,9,15,5],
   [10,3,13,9,15,14]]

theorem first_zero_root_certificate (p : List Nat)
    (hp : p ∈ firstZeroForbiddenRoots) : SixAncestorDead p := by
  unfold firstZeroForbiddenRoots at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk01_rows_dead.2.2.2.2.2.2.1
  · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk04_rows_dead.1
  · exact chunk01_rows_dead.2.2.2.2.2.2.2.1
  · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk04_rows_dead.2.1
  · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.1
  · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk04_rows_dead.2.2.2.2.1
  · exact chunk04_rows_dead.2.2.1
  · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact chunk04_rows_dead.2.2.2.2.2.1
  · exact chunk04_rows_dead.2.2.2.1

#print axioms first_zero_root_certificate

end Actual196C2BOneJZeroFirstZeroCertificate
