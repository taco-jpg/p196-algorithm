import P196.Actual196AZeroTagTwoFourteenInterface

/-!
A conditional thirteen-row obstruction for the nongrowing B gap four.
The oldest rows have overflowing head10 and nongrowing prefix[1,6],
followed by the retained [2,13,9] predecessor branch. The shared
output columns are11, four zeros, and two11 columns. All91 closed
certificates retain every possible next cell. Each frontier has
a separate literal definition. Canonical predecessor selection
and the original-orbit adapter are separate proof obligations.
No compilation or performance result is claimed.
-/
namespace Actual196BNongrowthThirteenGapFinite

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

def specThirteen : List Spec := [⟨1,[10]⟩,⟨0,[1,6]⟩,⟨0,[2,13,9]⟩,⟨0,[5,6,9]⟩,⟨1,[10,12,18]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initialThirteen : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def thirteenLevel0 : List (List Cell) := [initialThirteen]

private def thirteenLevel1 : List (List Cell) := [[⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩],[⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def thirteenLevel2 : List (List Cell) := [[⟨4,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def thirteenLevel3 : List (List Cell) := [[⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]]

private def thirteenLevel4 : List (List Cell) := [[⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def thirteenLevel5 : List (List Cell) := [[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨18,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def thirteenLevel6 : List (List Cell) := [[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨14,1,1⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩]]

private def thirteenLevel7 : List (List Cell) := []

private theorem thirteenRow1_0 :
    Certificate specThirteen 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] thirteenLevel1 := by
  decide +kernel

private theorem thirteenStep1 (s : List Cell)
    (hs : s∈thirteenLevel0) :
    Certificate specThirteen 1 11 s thirteenLevel1 := by
  change s∈[initialThirteen] at hs
  have he : s=initialThirteen := List.mem_singleton.mp hs
  subst s
  exact thirteenRow1_0

private theorem thirteenRow2_0 :
    Certificate specThirteen 2 0
      [⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] thirteenLevel2 := by
  decide +kernel

private theorem thirteenRow2_1 :
    Certificate specThirteen 2 0
      [⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] thirteenLevel2 := by
  decide +kernel

private theorem thirteenStep2 (s : List Cell)
    (hs : s∈thirteenLevel1) :
    Certificate specThirteen 2 0 s thirteenLevel2 := by
  simp only [thirteenLevel1,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact thirteenRow2_0
  · exact thirteenRow2_1

private theorem thirteenRow3_0 :
    Certificate specThirteen 3 0
      [⟨4,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel3 := by
  decide +kernel

private theorem thirteenRow3_1 :
    Certificate specThirteen 3 0
      [⟨9,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel3 := by
  decide +kernel

private theorem thirteenRow3_2 :
    Certificate specThirteen 3 0
      [⟨13,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel3 := by
  decide +kernel

private theorem thirteenRow3_3 :
    Certificate specThirteen 3 0
      [⟨18,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel3 := by
  decide +kernel

private theorem thirteenStep3 (s : List Cell)
    (hs : s∈thirteenLevel2) :
    Certificate specThirteen 3 0 s thirteenLevel3 := by
  simp only [thirteenLevel2,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact thirteenRow3_0
  · exact thirteenRow3_1
  · exact thirteenRow3_2
  · exact thirteenRow3_3

private theorem thirteenRow4_0 :
    Certificate specThirteen 4 0
      [⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_1 :
    Certificate specThirteen 4 0
      [⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_2 :
    Certificate specThirteen 4 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_3 :
    Certificate specThirteen 4 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_4 :
    Certificate specThirteen 4 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_5 :
    Certificate specThirteen 4 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_6 :
    Certificate specThirteen 4 0
      [⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_7 :
    Certificate specThirteen 4 0
      [⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_8 :
    Certificate specThirteen 4 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_9 :
    Certificate specThirteen 4 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_10 :
    Certificate specThirteen 4 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_11 :
    Certificate specThirteen 4 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_12 :
    Certificate specThirteen 4 0
      [⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_13 :
    Certificate specThirteen 4 0
      [⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_14 :
    Certificate specThirteen 4 0
      [⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_15 :
    Certificate specThirteen 4 0
      [⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_16 :
    Certificate specThirteen 4 0
      [⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_17 :
    Certificate specThirteen 4 0
      [⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_18 :
    Certificate specThirteen 4 0
      [⟨9,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_19 :
    Certificate specThirteen 4 0
      [⟨9,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_20 :
    Certificate specThirteen 4 0
      [⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_21 :
    Certificate specThirteen 4 0
      [⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_22 :
    Certificate specThirteen 4 0
      [⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenRow4_23 :
    Certificate specThirteen 4 0
      [⟨10,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel4 := by
  decide +kernel

private theorem thirteenStep4 (s : List Cell)
    (hs : s∈thirteenLevel3) :
    Certificate specThirteen 4 0 s thirteenLevel4 := by
  simp only [thirteenLevel3,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirteenRow4_0
  · exact thirteenRow4_1
  · exact thirteenRow4_2
  · exact thirteenRow4_3
  · exact thirteenRow4_4
  · exact thirteenRow4_5
  · exact thirteenRow4_6
  · exact thirteenRow4_7
  · exact thirteenRow4_8
  · exact thirteenRow4_9
  · exact thirteenRow4_10
  · exact thirteenRow4_11
  · exact thirteenRow4_12
  · exact thirteenRow4_13
  · exact thirteenRow4_14
  · exact thirteenRow4_15
  · exact thirteenRow4_16
  · exact thirteenRow4_17
  · exact thirteenRow4_18
  · exact thirteenRow4_19
  · exact thirteenRow4_20
  · exact thirteenRow4_21
  · exact thirteenRow4_22
  · exact thirteenRow4_23

private theorem thirteenRow5_0 :
    Certificate specThirteen 5 0
      [⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_1 :
    Certificate specThirteen 5 0
      [⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_2 :
    Certificate specThirteen 5 0
      [⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_3 :
    Certificate specThirteen 5 0
      [⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_4 :
    Certificate specThirteen 5 0
      [⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_5 :
    Certificate specThirteen 5 0
      [⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_6 :
    Certificate specThirteen 5 0
      [⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_7 :
    Certificate specThirteen 5 0
      [⟨11,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_8 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_9 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_10 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_11 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_12 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_13 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_14 :
    Certificate specThirteen 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_15 :
    Certificate specThirteen 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_16 :
    Certificate specThirteen 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_17 :
    Certificate specThirteen 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_18 :
    Certificate specThirteen 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_19 :
    Certificate specThirteen 5 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_20 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_21 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_22 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_23 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_24 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_25 :
    Certificate specThirteen 5 0
      [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_26 :
    Certificate specThirteen 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_27 :
    Certificate specThirteen 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_28 :
    Certificate specThirteen 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_29 :
    Certificate specThirteen 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_30 :
    Certificate specThirteen 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenRow5_31 :
    Certificate specThirteen 5 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel5 := by
  decide +kernel

private theorem thirteenStep5 (s : List Cell)
    (hs : s∈thirteenLevel4) :
    Certificate specThirteen 5 0 s thirteenLevel5 := by
  simp only [thirteenLevel4,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirteenRow5_0
  · exact thirteenRow5_1
  · exact thirteenRow5_2
  · exact thirteenRow5_3
  · exact thirteenRow5_4
  · exact thirteenRow5_5
  · exact thirteenRow5_6
  · exact thirteenRow5_7
  · exact thirteenRow5_8
  · exact thirteenRow5_9
  · exact thirteenRow5_10
  · exact thirteenRow5_11
  · exact thirteenRow5_12
  · exact thirteenRow5_13
  · exact thirteenRow5_14
  · exact thirteenRow5_15
  · exact thirteenRow5_16
  · exact thirteenRow5_17
  · exact thirteenRow5_18
  · exact thirteenRow5_19
  · exact thirteenRow5_20
  · exact thirteenRow5_21
  · exact thirteenRow5_22
  · exact thirteenRow5_23
  · exact thirteenRow5_24
  · exact thirteenRow5_25
  · exact thirteenRow5_26
  · exact thirteenRow5_27
  · exact thirteenRow5_28
  · exact thirteenRow5_29
  · exact thirteenRow5_30
  · exact thirteenRow5_31

private theorem thirteenRow6_0 :
    Certificate specThirteen 6 11
      [⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_1 :
    Certificate specThirteen 6 11
      [⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_2 :
    Certificate specThirteen 6 11
      [⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_3 :
    Certificate specThirteen 6 11
      [⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_4 :
    Certificate specThirteen 6 11
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_5 :
    Certificate specThirteen 6 11
      [⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_6 :
    Certificate specThirteen 6 11
      [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_7 :
    Certificate specThirteen 6 11
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_8 :
    Certificate specThirteen 6 11
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_9 :
    Certificate specThirteen 6 11
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_10 :
    Certificate specThirteen 6 11
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_11 :
    Certificate specThirteen 6 11
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_12 :
    Certificate specThirteen 6 11
      [⟨9,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_13 :
    Certificate specThirteen 6 11
      [⟨9,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_14 :
    Certificate specThirteen 6 11
      [⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_15 :
    Certificate specThirteen 6 11
      [⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_16 :
    Certificate specThirteen 6 11
      [⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_17 :
    Certificate specThirteen 6 11
      [⟨17,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_18 :
    Certificate specThirteen 6 11
      [⟨18,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_19 :
    Certificate specThirteen 6 11
      [⟨18,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_20 :
    Certificate specThirteen 6 11
      [⟨18,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_21 :
    Certificate specThirteen 6 11
      [⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_22 :
    Certificate specThirteen 6 11
      [⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_23 :
    Certificate specThirteen 6 11
      [⟨9,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_24 :
    Certificate specThirteen 6 11
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenRow6_25 :
    Certificate specThirteen 6 11
      [⟨9,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel6 := by
  decide +kernel

private theorem thirteenStep6 (s : List Cell)
    (hs : s∈thirteenLevel5) :
    Certificate specThirteen 6 11 s thirteenLevel6 := by
  simp only [thirteenLevel5,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirteenRow6_0
  · exact thirteenRow6_1
  · exact thirteenRow6_2
  · exact thirteenRow6_3
  · exact thirteenRow6_4
  · exact thirteenRow6_5
  · exact thirteenRow6_6
  · exact thirteenRow6_7
  · exact thirteenRow6_8
  · exact thirteenRow6_9
  · exact thirteenRow6_10
  · exact thirteenRow6_11
  · exact thirteenRow6_12
  · exact thirteenRow6_13
  · exact thirteenRow6_14
  · exact thirteenRow6_15
  · exact thirteenRow6_16
  · exact thirteenRow6_17
  · exact thirteenRow6_18
  · exact thirteenRow6_19
  · exact thirteenRow6_20
  · exact thirteenRow6_21
  · exact thirteenRow6_22
  · exact thirteenRow6_23
  · exact thirteenRow6_24
  · exact thirteenRow6_25

private theorem thirteenRow7_0 :
    Certificate specThirteen 7 11
      [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] thirteenLevel7 := by
  decide +kernel

private theorem thirteenRow7_1 :
    Certificate specThirteen 7 11
      [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨14,1,1⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] thirteenLevel7 := by
  decide +kernel

private theorem thirteenStep7 (s : List Cell)
    (hs : s∈thirteenLevel6) :
    Certificate specThirteen 7 11 s thirteenLevel7 := by
  simp only [thirteenLevel6,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact thirteenRow7_0
  · exact thirteenRow7_1

/-- Only the complete shared-cell path with the stated gap is excluded. -/
theorem thirteen_gap_impossible (f : Nat → List Cell)
    (h0 : f 1=initialThirteen)
    (h1 : Next specThirteen 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤5 → Next specThirteen i 0 (f i) (f (i+1)))
    (hr0 : Next specThirteen 6 11 (f 6) (f 7))
    (hr1 : Next specThirteen 7 11 (f 7) (f 8)) : False := by
  have hm0 : f 1∈thirteenLevel0 := by
    change f 1∈[initialThirteen]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem specThirteen 1 11 (f 1) (f 2) thirteenLevel1
    (thirteenStep1 (f 1) hm0) h1
  have hm2 := certificate_mem specThirteen 2 0 (f 2) (f 3) thirteenLevel2
    (thirteenStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem specThirteen 3 0 (f 3) (f 4) thirteenLevel3
    (thirteenStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  have hm4 := certificate_mem specThirteen 4 0 (f 4) (f 5) thirteenLevel4
    (thirteenStep4 (f 4) hm3) (hz 4 (by decide) (by decide))
  have hm5 := certificate_mem specThirteen 5 0 (f 5) (f 6) thirteenLevel5
    (thirteenStep5 (f 5) hm4) (hz 5 (by decide) (by decide))
  have hm6 := certificate_mem specThirteen 6 11 (f 6) (f 7) thirteenLevel6
    (thirteenStep6 (f 6) hm5) hr0
  have hm7 := certificate_mem specThirteen 7 11 (f 7) (f 8) thirteenLevel7
    (thirteenStep7 (f 7) hm6) hr1
  change f 8∈[] at hm7
  cases hm7

#print axioms thirteen_gap_impossible

end Actual196BNongrowthThirteenGapFinite
