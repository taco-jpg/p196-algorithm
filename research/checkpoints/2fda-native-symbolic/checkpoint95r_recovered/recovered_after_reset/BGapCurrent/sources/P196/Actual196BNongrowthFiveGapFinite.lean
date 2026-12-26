import P196.Actual196AZeroTagTwoFourteenInterface

/-!
One exact nine-row obstruction for the retained nongrowing B history.
Only the oldest overflowing head10 is fixed; the next eight rows are
the same preserved B predecessor chain. The output columns are
11, five zeros, and two 11 columns. All103 finite certificates are
complete. Each frontier is a separate literal definition.
The conditional path theorem is independent of its future actual lift.
No compilation or performance result is claimed.
-/
namespace Actual196BNongrowthFiveGapFinite

open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local instance certificateDecidable (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (Certificate rs i wanted s next) := by
  unfold Certificate
  infer_instance

attribute [local irreducible] Certificate

def specNongrowth : List Spec := [⟨1,[10]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initialNongrowth : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def nongrowthLevel0 : List (List Cell) := [initialNongrowth]

private def nongrowthLevel1 : List (List Cell) := [[⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def nongrowthLevel2 : List (List Cell) := [[⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def nongrowthLevel3 : List (List Cell) := [[⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]]

private def nongrowthLevel4 : List (List Cell) := [[⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def nongrowthLevel5 : List (List Cell) := [[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def nongrowthLevel6 : List (List Cell) := [[⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩]]

private def nongrowthLevel7 : List (List Cell) := [[⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩],[⟨6,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩],[⟨15,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩]]

private def nongrowthLevel8 : List (List Cell) := []

private theorem nongrowthRow1_0 :
    Certificate specNongrowth 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] nongrowthLevel1 := by
  decide +kernel

private theorem nongrowthStep1 (s : List Cell)
    (hs : s∈nongrowthLevel0) :
    Certificate specNongrowth 1 11 s nongrowthLevel1 := by
  change s∈[initialNongrowth] at hs
  have he : s=initialNongrowth := List.mem_singleton.mp hs
  subst s
  exact nongrowthRow1_0

private theorem nongrowthRow2_0 :
    Certificate specNongrowth 2 0
      [⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] nongrowthLevel2 := by
  decide +kernel

private theorem nongrowthRow2_1 :
    Certificate specNongrowth 2 0
      [⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] nongrowthLevel2 := by
  decide +kernel

private theorem nongrowthStep2 (s : List Cell)
    (hs : s∈nongrowthLevel1) :
    Certificate specNongrowth 2 0 s nongrowthLevel2 := by
  simp only [nongrowthLevel1,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact nongrowthRow2_0
  · exact nongrowthRow2_1

private theorem nongrowthRow3_0 :
    Certificate specNongrowth 3 0
      [⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel3 := by
  decide +kernel

private theorem nongrowthRow3_1 :
    Certificate specNongrowth 3 0
      [⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel3 := by
  decide +kernel

private theorem nongrowthStep3 (s : List Cell)
    (hs : s∈nongrowthLevel2) :
    Certificate specNongrowth 3 0 s nongrowthLevel3 := by
  simp only [nongrowthLevel2,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact nongrowthRow3_0
  · exact nongrowthRow3_1

private theorem nongrowthRow4_0 :
    Certificate specNongrowth 4 0
      [⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthRow4_1 :
    Certificate specNongrowth 4 0
      [⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthRow4_2 :
    Certificate specNongrowth 4 0
      [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthRow4_3 :
    Certificate specNongrowth 4 0
      [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthRow4_4 :
    Certificate specNongrowth 4 0
      [⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthRow4_5 :
    Certificate specNongrowth 4 0
      [⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthRow4_6 :
    Certificate specNongrowth 4 0
      [⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthRow4_7 :
    Certificate specNongrowth 4 0
      [⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel4 := by
  decide +kernel

private theorem nongrowthStep4 (s : List Cell)
    (hs : s∈nongrowthLevel3) :
    Certificate specNongrowth 4 0 s nongrowthLevel4 := by
  simp only [nongrowthLevel3,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nongrowthRow4_0
  · exact nongrowthRow4_1
  · exact nongrowthRow4_2
  · exact nongrowthRow4_3
  · exact nongrowthRow4_4
  · exact nongrowthRow4_5
  · exact nongrowthRow4_6
  · exact nongrowthRow4_7

private theorem nongrowthRow5_0 :
    Certificate specNongrowth 5 0
      [⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_1 :
    Certificate specNongrowth 5 0
      [⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_2 :
    Certificate specNongrowth 5 0
      [⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_3 :
    Certificate specNongrowth 5 0
      [⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_4 :
    Certificate specNongrowth 5 0
      [⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_5 :
    Certificate specNongrowth 5 0
      [⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_6 :
    Certificate specNongrowth 5 0
      [⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_7 :
    Certificate specNongrowth 5 0
      [⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_8 :
    Certificate specNongrowth 5 0
      [⟨15,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_9 :
    Certificate specNongrowth 5 0
      [⟨16,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_10 :
    Certificate specNongrowth 5 0
      [⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_11 :
    Certificate specNongrowth 5 0
      [⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_12 :
    Certificate specNongrowth 5 0
      [⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_13 :
    Certificate specNongrowth 5 0
      [⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_14 :
    Certificate specNongrowth 5 0
      [⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_15 :
    Certificate specNongrowth 5 0
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_16 :
    Certificate specNongrowth 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_17 :
    Certificate specNongrowth 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_18 :
    Certificate specNongrowth 5 0
      [⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_19 :
    Certificate specNongrowth 5 0
      [⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_20 :
    Certificate specNongrowth 5 0
      [⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_21 :
    Certificate specNongrowth 5 0
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_22 :
    Certificate specNongrowth 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthRow5_23 :
    Certificate specNongrowth 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel5 := by
  decide +kernel

private theorem nongrowthStep5 (s : List Cell)
    (hs : s∈nongrowthLevel4) :
    Certificate specNongrowth 5 0 s nongrowthLevel5 := by
  simp only [nongrowthLevel4,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nongrowthRow5_0
  · exact nongrowthRow5_1
  · exact nongrowthRow5_2
  · exact nongrowthRow5_3
  · exact nongrowthRow5_4
  · exact nongrowthRow5_5
  · exact nongrowthRow5_6
  · exact nongrowthRow5_7
  · exact nongrowthRow5_8
  · exact nongrowthRow5_9
  · exact nongrowthRow5_10
  · exact nongrowthRow5_11
  · exact nongrowthRow5_12
  · exact nongrowthRow5_13
  · exact nongrowthRow5_14
  · exact nongrowthRow5_15
  · exact nongrowthRow5_16
  · exact nongrowthRow5_17
  · exact nongrowthRow5_18
  · exact nongrowthRow5_19
  · exact nongrowthRow5_20
  · exact nongrowthRow5_21
  · exact nongrowthRow5_22
  · exact nongrowthRow5_23

private theorem nongrowthRow6_0 :
    Certificate specNongrowth 6 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_1 :
    Certificate specNongrowth 6 0
      [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_2 :
    Certificate specNongrowth 6 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_3 :
    Certificate specNongrowth 6 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_4 :
    Certificate specNongrowth 6 0
      [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_5 :
    Certificate specNongrowth 6 0
      [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_6 :
    Certificate specNongrowth 6 0
      [⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_7 :
    Certificate specNongrowth 6 0
      [⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_8 :
    Certificate specNongrowth 6 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_9 :
    Certificate specNongrowth 6 0
      [⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_10 :
    Certificate specNongrowth 6 0
      [⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_11 :
    Certificate specNongrowth 6 0
      [⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_12 :
    Certificate specNongrowth 6 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_13 :
    Certificate specNongrowth 6 0
      [⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_14 :
    Certificate specNongrowth 6 0
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_15 :
    Certificate specNongrowth 6 0
      [⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_16 :
    Certificate specNongrowth 6 0
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthRow6_17 :
    Certificate specNongrowth 6 0
      [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel6 := by
  decide +kernel

private theorem nongrowthStep6 (s : List Cell)
    (hs : s∈nongrowthLevel5) :
    Certificate specNongrowth 6 0 s nongrowthLevel6 := by
  simp only [nongrowthLevel5,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nongrowthRow6_0
  · exact nongrowthRow6_1
  · exact nongrowthRow6_2
  · exact nongrowthRow6_3
  · exact nongrowthRow6_4
  · exact nongrowthRow6_5
  · exact nongrowthRow6_6
  · exact nongrowthRow6_7
  · exact nongrowthRow6_8
  · exact nongrowthRow6_9
  · exact nongrowthRow6_10
  · exact nongrowthRow6_11
  · exact nongrowthRow6_12
  · exact nongrowthRow6_13
  · exact nongrowthRow6_14
  · exact nongrowthRow6_15
  · exact nongrowthRow6_16
  · exact nongrowthRow6_17

private theorem nongrowthRow7_0 :
    Certificate specNongrowth 7 11
      [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_1 :
    Certificate specNongrowth 7 11
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_2 :
    Certificate specNongrowth 7 11
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_3 :
    Certificate specNongrowth 7 11
      [⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_4 :
    Certificate specNongrowth 7 11
      [⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_5 :
    Certificate specNongrowth 7 11
      [⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_6 :
    Certificate specNongrowth 7 11
      [⟨13,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_7 :
    Certificate specNongrowth 7 11
      [⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_8 :
    Certificate specNongrowth 7 11
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_9 :
    Certificate specNongrowth 7 11
      [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_10 :
    Certificate specNongrowth 7 11
      [⟨5,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_11 :
    Certificate specNongrowth 7 11
      [⟨5,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_12 :
    Certificate specNongrowth 7 11
      [⟨6,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_13 :
    Certificate specNongrowth 7 11
      [⟨6,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_14 :
    Certificate specNongrowth 7 11
      [⟨6,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_15 :
    Certificate specNongrowth 7 11
      [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_16 :
    Certificate specNongrowth 7 11
      [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_17 :
    Certificate specNongrowth 7 11
      [⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_18 :
    Certificate specNongrowth 7 11
      [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_19 :
    Certificate specNongrowth 7 11
      [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_20 :
    Certificate specNongrowth 7 11
      [⟨4,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_21 :
    Certificate specNongrowth 7 11
      [⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_22 :
    Certificate specNongrowth 7 11
      [⟨12,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_23 :
    Certificate specNongrowth 7 11
      [⟨12,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_24 :
    Certificate specNongrowth 7 11
      [⟨12,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_25 :
    Certificate specNongrowth 7 11
      [⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_26 :
    Certificate specNongrowth 7 11
      [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_27 :
    Certificate specNongrowth 7 11
      [⟨4,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_28 :
    Certificate specNongrowth 7 11
      [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_29 :
    Certificate specNongrowth 7 11
      [⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_30 :
    Certificate specNongrowth 7 11
      [⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_31 :
    Certificate specNongrowth 7 11
      [⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_32 :
    Certificate specNongrowth 7 11
      [⟨12,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_33 :
    Certificate specNongrowth 7 11
      [⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_34 :
    Certificate specNongrowth 7 11
      [⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_35 :
    Certificate specNongrowth 7 11
      [⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_36 :
    Certificate specNongrowth 7 11
      [⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_37 :
    Certificate specNongrowth 7 11
      [⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_38 :
    Certificate specNongrowth 7 11
      [⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_39 :
    Certificate specNongrowth 7 11
      [⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_40 :
    Certificate specNongrowth 7 11
      [⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_41 :
    Certificate specNongrowth 7 11
      [⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_42 :
    Certificate specNongrowth 7 11
      [⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_43 :
    Certificate specNongrowth 7 11
      [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthRow7_44 :
    Certificate specNongrowth 7 11
      [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] nongrowthLevel7 := by
  decide +kernel

private theorem nongrowthStep7 (s : List Cell)
    (hs : s∈nongrowthLevel6) :
    Certificate specNongrowth 7 11 s nongrowthLevel7 := by
  simp only [nongrowthLevel6,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nongrowthRow7_0
  · exact nongrowthRow7_1
  · exact nongrowthRow7_2
  · exact nongrowthRow7_3
  · exact nongrowthRow7_4
  · exact nongrowthRow7_5
  · exact nongrowthRow7_6
  · exact nongrowthRow7_7
  · exact nongrowthRow7_8
  · exact nongrowthRow7_9
  · exact nongrowthRow7_10
  · exact nongrowthRow7_11
  · exact nongrowthRow7_12
  · exact nongrowthRow7_13
  · exact nongrowthRow7_14
  · exact nongrowthRow7_15
  · exact nongrowthRow7_16
  · exact nongrowthRow7_17
  · exact nongrowthRow7_18
  · exact nongrowthRow7_19
  · exact nongrowthRow7_20
  · exact nongrowthRow7_21
  · exact nongrowthRow7_22
  · exact nongrowthRow7_23
  · exact nongrowthRow7_24
  · exact nongrowthRow7_25
  · exact nongrowthRow7_26
  · exact nongrowthRow7_27
  · exact nongrowthRow7_28
  · exact nongrowthRow7_29
  · exact nongrowthRow7_30
  · exact nongrowthRow7_31
  · exact nongrowthRow7_32
  · exact nongrowthRow7_33
  · exact nongrowthRow7_34
  · exact nongrowthRow7_35
  · exact nongrowthRow7_36
  · exact nongrowthRow7_37
  · exact nongrowthRow7_38
  · exact nongrowthRow7_39
  · exact nongrowthRow7_40
  · exact nongrowthRow7_41
  · exact nongrowthRow7_42
  · exact nongrowthRow7_43
  · exact nongrowthRow7_44

private theorem nongrowthRow8_0 :
    Certificate specNongrowth 8 11
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩] nongrowthLevel8 := by
  decide +kernel

private theorem nongrowthRow8_1 :
    Certificate specNongrowth 8 11
      [⟨6,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩] nongrowthLevel8 := by
  decide +kernel

private theorem nongrowthRow8_2 :
    Certificate specNongrowth 8 11
      [⟨15,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩] nongrowthLevel8 := by
  decide +kernel

private theorem nongrowthStep8 (s : List Cell)
    (hs : s∈nongrowthLevel7) :
    Certificate specNongrowth 8 11 s nongrowthLevel8 := by
  simp only [nongrowthLevel7,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact nongrowthRow8_0
  · exact nongrowthRow8_1
  · exact nongrowthRow8_2

/-- Only the complete shared-cell path with the stated gap is excluded. -/
theorem nongrowth_gap_impossible (f : Nat → List Cell)
    (h0 : f 1=initialNongrowth)
    (h1 : Next specNongrowth 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤6 → Next specNongrowth i 0 (f i) (f (i+1)))
    (hr0 : Next specNongrowth 7 11 (f 7) (f 8))
    (hr1 : Next specNongrowth 8 11 (f 8) (f 9)) : False := by
  have hm0 : f 1∈nongrowthLevel0 := by
    change f 1∈[initialNongrowth]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem specNongrowth 1 11 (f 1) (f 2) nongrowthLevel1
    (nongrowthStep1 (f 1) hm0) h1
  have hm2 := certificate_mem specNongrowth 2 0 (f 2) (f 3) nongrowthLevel2
    (nongrowthStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem specNongrowth 3 0 (f 3) (f 4) nongrowthLevel3
    (nongrowthStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  have hm4 := certificate_mem specNongrowth 4 0 (f 4) (f 5) nongrowthLevel4
    (nongrowthStep4 (f 4) hm3) (hz 4 (by decide) (by decide))
  have hm5 := certificate_mem specNongrowth 5 0 (f 5) (f 6) nongrowthLevel5
    (nongrowthStep5 (f 5) hm4) (hz 5 (by decide) (by decide))
  have hm6 := certificate_mem specNongrowth 6 0 (f 6) (f 7) nongrowthLevel6
    (nongrowthStep6 (f 6) hm5) (hz 6 (by decide) (by decide))
  have hm7 := certificate_mem specNongrowth 7 11 (f 7) (f 8) nongrowthLevel7
    (nongrowthStep7 (f 7) hm6) hr0
  have hm8 := certificate_mem specNongrowth 8 11 (f 8) (f 9) nongrowthLevel8
    (nongrowthStep8 (f 8) hm7) hr1
  change f 9∈[] at hm8
  cases hm8

#print axioms nongrowth_gap_impossible

end Actual196BNongrowthFiveGapFinite
