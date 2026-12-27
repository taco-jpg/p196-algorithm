import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Two conditional obstructions for the genuine B inverse history.
The eight-row case is uniform in the zero-run length: after four zeros,
eleven explicit frames form a zero-closed set whose two-eleven exit is empty.
The nine-row case fails at the second zero. Actual canonical transport is
a separate consumer. This source has not been compiled.
-/
namespace Actual196BNongrowthSixthFinite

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

def eightSpec : List Spec := [⟨1,[11,7,0]⟩,⟨0,[2,9,7]⟩,⟨0,[4,18,14]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]
def eightInitial : List Cell := [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def eightLevel : Nat → List (List Cell)
  | 0 => [eightInitial]
  | 1 => [[⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 3 => [[⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨15,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨18,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 4 => [[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
    [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨18,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]]
  | _ => []

def zeroZone : List (List Cell) := [[⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
    [⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
    [⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],
    [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],
    [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
private def elevenZone : List (List Cell) := [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩],
    [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],
    [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩]]

def nineSpec : List Spec := [⟨1,[10,3,9]⟩,⟨0,[1,4,13]⟩,⟨0,[2,9,7]⟩,⟨0,[4,18,14]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]
def nineInitial : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def nineLevel : Nat → List (List Cell)
  | 0 => [nineInitial]
  | 1 => [[⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem eight_step_0_0 :
    Certificate eightSpec 1 11 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (eightLevel 1) := by
  decide +kernel

private theorem eight_step_0 (s : List Cell) (hs : s ∈ eightLevel 0) :
    Certificate eightSpec 1 11 s (eightLevel 1) := by
  simp only [eightLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact eight_step_0_0

private theorem eight_step_1_0 :
    Certificate eightSpec 2 0 [⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (eightLevel 2) := by
  decide +kernel

private theorem eight_step_1 (s : List Cell) (hs : s ∈ eightLevel 1) :
    Certificate eightSpec 2 0 s (eightLevel 2) := by
  simp only [eightLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact eight_step_1_0

private theorem eight_step_2_0 :
    Certificate eightSpec 3 0 [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (eightLevel 3) := by
  decide +kernel

private theorem eight_step_2 (s : List Cell) (hs : s ∈ eightLevel 2) :
    Certificate eightSpec 3 0 s (eightLevel 3) := by
  simp only [eightLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact eight_step_2_0

private theorem eight_step_3_0 :
    Certificate eightSpec 4 0 [⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (eightLevel 4) := by
  decide +kernel

private theorem eight_step_3_1 :
    Certificate eightSpec 4 0 [⟨9,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (eightLevel 4) := by
  decide +kernel

private theorem eight_step_3_2 :
    Certificate eightSpec 4 0 [⟨15,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (eightLevel 4) := by
  decide +kernel

private theorem eight_step_3_3 :
    Certificate eightSpec 4 0 [⟨18,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (eightLevel 4) := by
  decide +kernel

private theorem eight_step_3 (s : List Cell) (hs : s ∈ eightLevel 3) :
    Certificate eightSpec 4 0 s (eightLevel 4) := by
  simp only [eightLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact eight_step_3_0
  · exact eight_step_3_1
  · exact eight_step_3_2
  · exact eight_step_3_3

private theorem eight_step_4_0 :
    Certificate eightSpec 5 0 [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem eight_step_4_1 :
    Certificate eightSpec 5 0 [⟨9,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem eight_step_4_2 :
    Certificate eightSpec 5 0 [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem eight_step_4_3 :
    Certificate eightSpec 5 0 [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem eight_step_4_4 :
    Certificate eightSpec 5 0 [⟨18,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem eight_step_4 (s : List Cell) (hs : s ∈ eightLevel 4) :
    Certificate eightSpec 5 0 s (zeroZone) := by
  simp only [eightLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact eight_step_4_0
  · exact eight_step_4_1
  · exact eight_step_4_2
  · exact eight_step_4_3
  · exact eight_step_4_4

private theorem zone_zero_0 :
    Certificate eightSpec 3 0 [⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_1 :
    Certificate eightSpec 3 0 [⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_2 :
    Certificate eightSpec 3 0 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_3 :
    Certificate eightSpec 3 0 [⟨9,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_4 :
    Certificate eightSpec 3 0 [⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_5 :
    Certificate eightSpec 3 0 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_6 :
    Certificate eightSpec 3 0 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_7 :
    Certificate eightSpec 3 0 [⟨9,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_8 :
    Certificate eightSpec 3 0 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_9 :
    Certificate eightSpec 3 0 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero_10 :
    Certificate eightSpec 3 0 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (zeroZone) := by
  decide +kernel

private theorem zone_zero (s : List Cell) (hs : s ∈ zeroZone) :
    Certificate eightSpec 3 0 s (zeroZone) := by
  simp only [zeroZone,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zone_zero_0
  · exact zone_zero_1
  · exact zone_zero_2
  · exact zone_zero_3
  · exact zone_zero_4
  · exact zone_zero_5
  · exact zone_zero_6
  · exact zone_zero_7
  · exact zone_zero_8
  · exact zone_zero_9
  · exact zone_zero_10

private theorem zone_eleven_0 :
    Certificate eightSpec 3 11 [⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_1 :
    Certificate eightSpec 3 11 [⟨15,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_2 :
    Certificate eightSpec 3 11 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_3 :
    Certificate eightSpec 3 11 [⟨9,1,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_4 :
    Certificate eightSpec 3 11 [⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_5 :
    Certificate eightSpec 3 11 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_6 :
    Certificate eightSpec 3 11 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_7 :
    Certificate eightSpec 3 11 [⟨9,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_8 :
    Certificate eightSpec 3 11 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_9 :
    Certificate eightSpec 3 11 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven_10 :
    Certificate eightSpec 3 11 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (elevenZone) := by
  decide +kernel

private theorem zone_eleven (s : List Cell) (hs : s ∈ zeroZone) :
    Certificate eightSpec 3 11 s (elevenZone) := by
  simp only [zeroZone,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zone_eleven_0
  · exact zone_eleven_1
  · exact zone_eleven_2
  · exact zone_eleven_3
  · exact zone_eleven_4
  · exact zone_eleven_5
  · exact zone_eleven_6
  · exact zone_eleven_7
  · exact zone_eleven_8
  · exact zone_eleven_9
  · exact zone_eleven_10

private theorem zone_empty_0 :
    Certificate eightSpec 3 11 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩] ([]) := by
  decide +kernel

private theorem zone_empty_1 :
    Certificate eightSpec 3 11 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] ([]) := by
  decide +kernel

private theorem zone_empty_2 :
    Certificate eightSpec 3 11 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩] ([]) := by
  decide +kernel

private theorem zone_empty (s : List Cell) (hs : s ∈ elevenZone) :
    Certificate eightSpec 3 11 s ([]) := by
  simp only [elevenZone,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact zone_empty_0
  · exact zone_empty_1
  · exact zone_empty_2

private theorem nine_step_0_0 :
    Certificate nineSpec 1 11 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (nineLevel 1) := by
  decide +kernel

private theorem nine_step_0 (s : List Cell) (hs : s ∈ nineLevel 0) :
    Certificate nineSpec 1 11 s (nineLevel 1) := by
  simp only [nineLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact nine_step_0_0

private theorem nine_step_1_0 :
    Certificate nineSpec 2 0 [⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (nineLevel 2) := by
  decide +kernel

private theorem nine_step_1 (s : List Cell) (hs : s ∈ nineLevel 1) :
    Certificate nineSpec 2 0 s (nineLevel 2) := by
  simp only [nineLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact nine_step_1_0

private theorem nine_step_2_0 :
    Certificate nineSpec 3 0 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] ([]) := by
  decide +kernel

private theorem nine_step_2 (s : List Cell) (hs : s ∈ nineLevel 2) :
    Certificate nineSpec 3 0 s ([]) := by
  simp only [nineLevel,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact nine_step_2_0

/-- All row restrictions have length three, so later columns use one
unchanged transition relation. No later input coefficient is fixed. -/
private theorem eight_stable (i wanted : Nat) (s t : List Cell)
    (hi : 3 ≤ i) :
    Next eightSpec i wanted s t ↔ Next eightSpec 3 wanted s t := by
  have hfollow : ∀ (rs : List Spec) (cs : List Cell) (a : Nat),
      (∀ r ∈ rs, ∀ (c : Cell) (x b : Nat),
        stepCell r i c x b = stepCell r 3 c x b) →
      follow rs cs i a = follow rs cs 3 a := by
    intro rs
    induction rs with
    | nil =>
        intro cs a _hrows
        cases cs <;> rfl
    | cons r rs ih =>
        intro cs a hrows
        cases cs with
        | nil => rfl
        | cons c cs =>
            have hhead (x b : Nat) :
                stepCell r i c x b = stepCell r 3 c x b :=
              hrows r (List.mem_cons.mpr (Or.inl rfl)) c x b
            have htail : ∀ r' ∈ rs, ∀ (c' : Cell) (x b : Nat),
                stepCell r' i c' x b = stepCell r' 3 c' x b := by
              intro r' hr c' x b
              exact hrows r' (List.mem_cons.mpr (Or.inr hr)) c' x b
            have hrec (y : Nat) := ih cs y htail
            simp only [follow,hhead,hrec]
  have hrows : ∀ r ∈ eightSpec, ∀ (c : Cell) (a b : Nat),
      stepCell r i c a b = stepCell r 3 c a b := by
    intro r hr c a b
    have hlen : r.prefix.length = 3 := by
      simp only [eightSpec,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    have hp : r.prefix[i]? = none := List.getElem?_eq_none (by omega)
    have hp3 : r.prefix[3]? = none := List.getElem?_eq_none (by omega)
    simp only [stepCell,Guard,PrefixOK,hp,hp3]
  have hsame (a : Nat) := hfollow eightSpec s a hrows
  simp only [Next,hsame]

/-- The nine-row physical profile cannot emit the first two B zeros. -/
theorem nine_prefix_impossible (s : Nat → List Cell)
    (hinit : s 1 = nineInitial)
    (h1 : Next nineSpec 1 11 (s 1) (s 2))
    (h2 : Next nineSpec 2 0 (s 2) (s 3))
    (h3 : Next nineSpec 3 0 (s 3) (s 4)) : False := by
  have hs0 : s 1 ∈ nineLevel 0 := by
    change s 1 ∈ [nineInitial]
    exact List.mem_singleton.mpr hinit
  have hs1 := certificate_mem nineSpec 1 11 (s 1) (s 2)
    (nineLevel 1) (nine_step_0 (s 1) hs0) h1
  have hs2 := certificate_mem nineSpec 2 0 (s 2) (s 3)
    (nineLevel 2) (nine_step_1 (s 2) hs1) h2
  have hbad := certificate_mem nineSpec 3 0 (s 3) (s 4)
    [] (nine_step_2 (s 3) hs2) h3
  exact List.not_mem_nil hbad

/-- Every gap length at least four is excluded for this one coupled
eight-row profile, including arbitrary further zeros before the return. -/
theorem eight_B_return_impossible (m : Nat) (s : Nat → List Cell)
    (hm : 4 ≤ m) (hinit : s 1 = eightInitial)
    (h1 : Next eightSpec 1 11 (s 1) (s 2))
    (hzero : ∀ i, 2 ≤ i → i < m + 2 →
      Next eightSpec i 0 (s i) (s (i+1)))
    (hfirst : Next eightSpec (m+2) 11 (s (m+2)) (s (m+3)))
    (hlast : Next eightSpec (m+3) 11 (s (m+3)) (s (m+4))) : False := by
  have hs0 : s 1 ∈ eightLevel 0 := by
    change s 1 ∈ [eightInitial]
    exact List.mem_singleton.mpr hinit
  have hs1 := certificate_mem eightSpec 1 11 (s 1) (s 2)
    (eightLevel 1) (eight_step_0 (s 1) hs0) h1
  have hs2 := certificate_mem eightSpec 2 0 (s 2) (s 3)
    (eightLevel 2) (eight_step_1 (s 2) hs1) (hzero 2 (by omega) (by omega))
  have hs3 := certificate_mem eightSpec 3 0 (s 3) (s 4)
    (eightLevel 3) (eight_step_2 (s 3) hs2) (hzero 3 (by omega) (by omega))
  have hs4 := certificate_mem eightSpec 4 0 (s 4) (s 5)
    (eightLevel 4) (eight_step_3 (s 4) hs3) (hzero 4 (by omega) (by omega))
  have hs5 := certificate_mem eightSpec 5 0 (s 5) (s 6)
    zeroZone (eight_step_4 (s 5) hs4) (hzero 5 (by omega) (by omega))
  have hstay : ∀ n, n ≤ m - 4 → s (6+n) ∈ zeroZone := by
    intro n
    induction n with
    | zero =>
        intro _hn
        exact hs5
    | succ n ih =>
        intro hn
        have hs := ih (by omega)
        have hstep := hzero (6+n) (by omega) (by omega)
        have hstable := (eight_stable (6+n) 0 (s (6+n))
          (s (6+n+1)) (by omega)).mp hstep
        exact certificate_mem eightSpec 3 0 (s (6+n)) (s (6+n+1))
          zeroZone (zone_zero (s (6+n)) hs) hstable
  have hbefore : s (m+2) ∈ zeroZone := by
    have hh := hstay (m-4) (Nat.le_refl _)
    simpa only [show 6+(m-4)=m+2 by omega] using hh
  have hfirst' := (eight_stable (m+2) 11 (s (m+2))
    (s (m+3)) (by omega)).mp hfirst
  have hmid := certificate_mem eightSpec 3 11 (s (m+2)) (s (m+3))
    elevenZone (zone_eleven (s (m+2)) hbefore) hfirst'
  have hlast' := (eight_stable (m+3) 11 (s (m+3))
    (s (m+4)) (by omega)).mp hlast
  have hbad := certificate_mem eightSpec 3 11 (s (m+3)) (s (m+4))
    [] (zone_empty (s (m+3)) hmid) hlast'
  exact List.not_mem_nil hbad

#print axioms nine_prefix_impossible
#print axioms eight_B_return_impossible

end Actual196BNongrowthSixthFinite
