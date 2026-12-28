import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Two conditional thirteen-row obstructions behind the retained [1,5,7] row.
The oldest growing [10,4,3] or [10,13,3] row contradicts output
column1=11 and zero columns2,3. The next third12 alternatives remain.
All six literal certificates retain every possible shared-cell successor.
Actual canonical lifting is separate; strict verification is pending.
-/
namespace Actual196BOneFiveSevenFinite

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

def specThirdThree (a : Nat) : List Spec :=
  [⟨1,[10,a,3]⟩,⟨0,[1,5,7]⟩,⟨0,[2,10,14]⟩,⟨0,[5,1,9]⟩,
   ⟨1,[10,3,9]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,
   ⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,
   ⟨0,[5,15,9]⟩]

def initialThirdThree : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def fourLevel0 : List (List Cell) := [initialThirdThree]

private def fourLevel1 : List (List Cell) := [[⟨4,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def fourLevel2 : List (List Cell) := [[⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fourLevel3 : List (List Cell) := []

private theorem fourRow1_0 :
    Certificate (specThirdThree 4) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] fourLevel1 := by
  decide +kernel

private theorem fourStep1 (s : List Cell)
    (hs : s∈fourLevel0) :
    Certificate (specThirdThree 4) 1 11 s fourLevel1 := by
  simp only [fourLevel0,List.mem_singleton] at hs
  subst s
  exact fourRow1_0

private theorem fourRow2_0 :
    Certificate (specThirdThree 4) 2 0
      [⟨4,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] fourLevel2 := by
  decide +kernel

private theorem fourStep2 (s : List Cell)
    (hs : s∈fourLevel1) :
    Certificate (specThirdThree 4) 2 0 s fourLevel2 := by
  simp only [fourLevel1,List.mem_singleton] at hs
  subst s
  exact fourRow2_0

private theorem fourRow3_0 :
    Certificate (specThirdThree 4) 3 0
      [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fourLevel3 := by
  decide +kernel

private theorem fourStep3 (s : List Cell)
    (hs : s∈fourLevel2) :
    Certificate (specThirdThree 4) 3 0 s fourLevel3 := by
  simp only [fourLevel2,List.mem_singleton] at hs
  subst s
  exact fourRow3_0

private theorem four_impossible (f : Nat → List Cell)
    (h0 : f 1=initialThirdThree)
    (h1 : Next (specThirdThree 4) 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤3 → Next (specThirdThree 4) i 0 (f i) (f (i+1))) : False := by
  have hm0 : f 1∈fourLevel0 := by
    change f 1∈[initialThirdThree]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (specThirdThree 4) 1 11 (f 1) (f 2) fourLevel1
    (fourStep1 (f 1) hm0) h1
  have hm2 := certificate_mem (specThirdThree 4) 2 0 (f 2) (f 3) fourLevel2
    (fourStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem (specThirdThree 4) 3 0 (f 3) (f 4) fourLevel3
    (fourStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  change f 4∈[] at hm3
  cases hm3

private def thirteenLevel0 : List (List Cell) := [initialThirdThree]

private def thirteenLevel1 : List (List Cell) := [[⟨13,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def thirteenLevel2 : List (List Cell) := [[⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def thirteenLevel3 : List (List Cell) := []

private theorem thirteenRow1_0 :
    Certificate (specThirdThree 13) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] thirteenLevel1 := by
  decide +kernel

private theorem thirteenStep1 (s : List Cell)
    (hs : s∈thirteenLevel0) :
    Certificate (specThirdThree 13) 1 11 s thirteenLevel1 := by
  simp only [thirteenLevel0,List.mem_singleton] at hs
  subst s
  exact thirteenRow1_0

private theorem thirteenRow2_0 :
    Certificate (specThirdThree 13) 2 0
      [⟨13,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] thirteenLevel2 := by
  decide +kernel

private theorem thirteenStep2 (s : List Cell)
    (hs : s∈thirteenLevel1) :
    Certificate (specThirdThree 13) 2 0 s thirteenLevel2 := by
  simp only [thirteenLevel1,List.mem_singleton] at hs
  subst s
  exact thirteenRow2_0

private theorem thirteenRow3_0 :
    Certificate (specThirdThree 13) 3 0
      [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] thirteenLevel3 := by
  decide +kernel

private theorem thirteenStep3 (s : List Cell)
    (hs : s∈thirteenLevel2) :
    Certificate (specThirdThree 13) 3 0 s thirteenLevel3 := by
  simp only [thirteenLevel2,List.mem_singleton] at hs
  subst s
  exact thirteenRow3_0

private theorem thirteen_impossible (f : Nat → List Cell)
    (h0 : f 1=initialThirdThree)
    (h1 : Next (specThirdThree 13) 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤3 → Next (specThirdThree 13) i 0 (f i) (f (i+1))) : False := by
  have hm0 : f 1∈thirteenLevel0 := by
    change f 1∈[initialThirdThree]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (specThirdThree 13) 1 11 (f 1) (f 2) thirteenLevel1
    (thirteenStep1 (f 1) hm0) h1
  have hm2 := certificate_mem (specThirdThree 13) 2 0 (f 2) (f 3) thirteenLevel2
    (thirteenStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem (specThirdThree 13) 3 0 (f 3) (f 4) thirteenLevel3
    (thirteenStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  change f 4∈[] at hm3
  cases hm3

theorem third_three_impossible (a : Nat) (f : Nat → List Cell)
    (ha : a=4 ∨ a=13) (h0 : f 1=initialThirdThree)
    (h1 : Next (specThirdThree a) 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤3 → Next (specThirdThree a) i 0 (f i) (f (i+1))) : False := by
  rcases ha with rfl | rfl
  · exact four_impossible f h0 h1 hz
  · exact thirteen_impossible f h0 h1 hz

#print axioms third_three_impossible

end Actual196BOneFiveSevenFinite
