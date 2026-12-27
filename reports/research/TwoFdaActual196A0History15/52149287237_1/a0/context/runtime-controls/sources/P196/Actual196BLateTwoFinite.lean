import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Eight explicitly coupled eleven-row or thirteen-row histories cannot produce
the same next three target columns11,0,0. All24 certificates are closed
constructive reductions. Membership adapters expose concrete frontiers;
they do not simplify a generic large level matcher. The original-row
interpretation is supplied separately by Actual196BLateTwoHistory.
-/
namespace Actual196BLateTwoFinite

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

def baseSpec : List Spec := [⟨0,[5,6,9]⟩,⟨1,[10,12,18]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def fourteenSpec (b c : Nat) : List Spec :=
  ⟨1,[14,b,c]⟩ :: baseSpec

def oneSixSpec (b c : Nat) : List Spec :=
  ⟨1,[10,b,c]⟩ :: ⟨0,[1,6,12]⟩ :: ⟨0,[2,13,4]⟩ :: baseSpec

def initialFourteen : List Cell := [⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

def initialOneSix : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def level0 : Nat → List (List Cell)
  | 0 => [initialFourteen]
  | 1 => [[⟨1,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨8,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row0_0 :
    Certificate (fourteenSpec 1 8) 1 11
      [⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level0 1) := by
  decide +kernel

private theorem row0_1 :
    Certificate (fourteenSpec 1 8) 2 0
      [⟨1,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level0 2) := by
  decide +kernel

private theorem row0_2 :
    Certificate (fourteenSpec 1 8) 3 0
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level0 3) := by
  decide +kernel

private theorem step0_0 (s : List Cell) (hs : s∈level0 0) :
    Certificate (fourteenSpec 1 8) 1 11 s (level0 1) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row0_0

private theorem step0_1 (s : List Cell) (hs : s∈level0 1) :
    Certificate (fourteenSpec 1 8) 2 0 s (level0 2) := by
  change s ∈ [[⟨1,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row0_1

private theorem step0_2 (s : List Cell) (hs : s∈level0 2) :
    Certificate (fourteenSpec 1 8) 3 0 s (level0 3) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row0_2

private theorem path0_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFourteen)
    (h1 : Next (fourteenSpec 1 8) 1 11 (f 1) (f 2))
    (h2 : Next (fourteenSpec 1 8) 2 0 (f 2) (f 3))
    (h3 : Next (fourteenSpec 1 8) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level0 0 := by
    change f 1 ∈ [initialFourteen]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (fourteenSpec 1 8) 1 11 (f 1) (f 2) (level0 1)
    (step0_0 (f 1) hm0) h1
  have hm2 := certificate_mem (fourteenSpec 1 8) 2 0 (f 2) (f 3) (level0 2)
    (step0_1 (f 2) hm1) h2
  have hbad := certificate_mem (fourteenSpec 1 8) 3 0 (f 3) (f 4) (level0 3)
    (step0_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

private def level1 : Nat → List (List Cell)
  | 0 => [initialFourteen]
  | 1 => [[⟨1,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨17,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row1_0 :
    Certificate (fourteenSpec 1 17) 1 11
      [⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level1 1) := by
  decide +kernel

private theorem row1_1 :
    Certificate (fourteenSpec 1 17) 2 0
      [⟨1,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level1 2) := by
  decide +kernel

private theorem row1_2 :
    Certificate (fourteenSpec 1 17) 3 0
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level1 3) := by
  decide +kernel

private theorem step1_0 (s : List Cell) (hs : s∈level1 0) :
    Certificate (fourteenSpec 1 17) 1 11 s (level1 1) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row1_0

private theorem step1_1 (s : List Cell) (hs : s∈level1 1) :
    Certificate (fourteenSpec 1 17) 2 0 s (level1 2) := by
  change s ∈ [[⟨1,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row1_1

private theorem step1_2 (s : List Cell) (hs : s∈level1 2) :
    Certificate (fourteenSpec 1 17) 3 0 s (level1 3) := by
  change s ∈ [[⟨17,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row1_2

private theorem path1_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFourteen)
    (h1 : Next (fourteenSpec 1 17) 1 11 (f 1) (f 2))
    (h2 : Next (fourteenSpec 1 17) 2 0 (f 2) (f 3))
    (h3 : Next (fourteenSpec 1 17) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level1 0 := by
    change f 1 ∈ [initialFourteen]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (fourteenSpec 1 17) 1 11 (f 1) (f 2) (level1 1)
    (step1_0 (f 1) hm0) h1
  have hm2 := certificate_mem (fourteenSpec 1 17) 2 0 (f 2) (f 3) (level1 2)
    (step1_1 (f 2) hm1) h2
  have hbad := certificate_mem (fourteenSpec 1 17) 3 0 (f 3) (f 4) (level1 3)
    (step1_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

private def level2 : Nat → List (List Cell)
  | 0 => [initialFourteen]
  | 1 => [[⟨10,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨8,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row2_0 :
    Certificate (fourteenSpec 10 8) 1 11
      [⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level2 1) := by
  decide +kernel

private theorem row2_1 :
    Certificate (fourteenSpec 10 8) 2 0
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level2 2) := by
  decide +kernel

private theorem row2_2 :
    Certificate (fourteenSpec 10 8) 3 0
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level2 3) := by
  decide +kernel

private theorem step2_0 (s : List Cell) (hs : s∈level2 0) :
    Certificate (fourteenSpec 10 8) 1 11 s (level2 1) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row2_0

private theorem step2_1 (s : List Cell) (hs : s∈level2 1) :
    Certificate (fourteenSpec 10 8) 2 0 s (level2 2) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row2_1

private theorem step2_2 (s : List Cell) (hs : s∈level2 2) :
    Certificate (fourteenSpec 10 8) 3 0 s (level2 3) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row2_2

private theorem path2_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFourteen)
    (h1 : Next (fourteenSpec 10 8) 1 11 (f 1) (f 2))
    (h2 : Next (fourteenSpec 10 8) 2 0 (f 2) (f 3))
    (h3 : Next (fourteenSpec 10 8) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level2 0 := by
    change f 1 ∈ [initialFourteen]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (fourteenSpec 10 8) 1 11 (f 1) (f 2) (level2 1)
    (step2_0 (f 1) hm0) h1
  have hm2 := certificate_mem (fourteenSpec 10 8) 2 0 (f 2) (f 3) (level2 2)
    (step2_1 (f 2) hm1) h2
  have hbad := certificate_mem (fourteenSpec 10 8) 3 0 (f 3) (f 4) (level2 3)
    (step2_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

private def level3 : Nat → List (List Cell)
  | 0 => [initialFourteen]
  | 1 => [[⟨10,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨17,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row3_0 :
    Certificate (fourteenSpec 10 17) 1 11
      [⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level3 1) := by
  decide +kernel

private theorem row3_1 :
    Certificate (fourteenSpec 10 17) 2 0
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level3 2) := by
  decide +kernel

private theorem row3_2 :
    Certificate (fourteenSpec 10 17) 3 0
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level3 3) := by
  decide +kernel

private theorem step3_0 (s : List Cell) (hs : s∈level3 0) :
    Certificate (fourteenSpec 10 17) 1 11 s (level3 1) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row3_0

private theorem step3_1 (s : List Cell) (hs : s∈level3 1) :
    Certificate (fourteenSpec 10 17) 2 0 s (level3 2) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row3_1

private theorem step3_2 (s : List Cell) (hs : s∈level3 2) :
    Certificate (fourteenSpec 10 17) 3 0 s (level3 3) := by
  change s ∈ [[⟨17,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row3_2

private theorem path3_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFourteen)
    (h1 : Next (fourteenSpec 10 17) 1 11 (f 1) (f 2))
    (h2 : Next (fourteenSpec 10 17) 2 0 (f 2) (f 3))
    (h3 : Next (fourteenSpec 10 17) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level3 0 := by
    change f 1 ∈ [initialFourteen]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (fourteenSpec 10 17) 1 11 (f 1) (f 2) (level3 1)
    (step3_0 (f 1) hm0) h1
  have hm2 := certificate_mem (fourteenSpec 10 17) 2 0 (f 2) (f 3) (level3 2)
    (step3_1 (f 2) hm1) h2
  have hbad := certificate_mem (fourteenSpec 10 17) 3 0 (f 3) (f 4) (level3 3)
    (step3_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

private def level4 : Nat → List (List Cell)
  | 0 => [initialOneSix]
  | 1 => [[⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row4_0 :
    Certificate (oneSixSpec 5 7) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level4 1) := by
  decide +kernel

private theorem row4_1 :
    Certificate (oneSixSpec 5 7) 2 0
      [⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level4 2) := by
  decide +kernel

private theorem row4_2 :
    Certificate (oneSixSpec 5 7) 3 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level4 3) := by
  decide +kernel

private theorem step4_0 (s : List Cell) (hs : s∈level4 0) :
    Certificate (oneSixSpec 5 7) 1 11 s (level4 1) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row4_0

private theorem step4_1 (s : List Cell) (hs : s∈level4 1) :
    Certificate (oneSixSpec 5 7) 2 0 s (level4 2) := by
  change s ∈ [[⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row4_1

private theorem step4_2 (s : List Cell) (hs : s∈level4 2) :
    Certificate (oneSixSpec 5 7) 3 0 s (level4 3) := by
  change s ∈ [[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row4_2

private theorem path4_impossible (f : Nat → List Cell)
    (h0 : f 1=initialOneSix)
    (h1 : Next (oneSixSpec 5 7) 1 11 (f 1) (f 2))
    (h2 : Next (oneSixSpec 5 7) 2 0 (f 2) (f 3))
    (h3 : Next (oneSixSpec 5 7) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level4 0 := by
    change f 1 ∈ [initialOneSix]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (oneSixSpec 5 7) 1 11 (f 1) (f 2) (level4 1)
    (step4_0 (f 1) hm0) h1
  have hm2 := certificate_mem (oneSixSpec 5 7) 2 0 (f 2) (f 3) (level4 2)
    (step4_1 (f 2) hm1) h2
  have hbad := certificate_mem (oneSixSpec 5 7) 3 0 (f 3) (f 4) (level4 3)
    (step4_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

private def level5 : Nat → List (List Cell)
  | 0 => [initialOneSix]
  | 1 => [[⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row5_0 :
    Certificate (oneSixSpec 5 16) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level5 1) := by
  decide +kernel

private theorem row5_1 :
    Certificate (oneSixSpec 5 16) 2 0
      [⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level5 2) := by
  decide +kernel

private theorem row5_2 :
    Certificate (oneSixSpec 5 16) 3 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level5 3) := by
  decide +kernel

private theorem step5_0 (s : List Cell) (hs : s∈level5 0) :
    Certificate (oneSixSpec 5 16) 1 11 s (level5 1) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row5_0

private theorem step5_1 (s : List Cell) (hs : s∈level5 1) :
    Certificate (oneSixSpec 5 16) 2 0 s (level5 2) := by
  change s ∈ [[⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row5_1

private theorem step5_2 (s : List Cell) (hs : s∈level5 2) :
    Certificate (oneSixSpec 5 16) 3 0 s (level5 3) := by
  change s ∈ [[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row5_2

private theorem path5_impossible (f : Nat → List Cell)
    (h0 : f 1=initialOneSix)
    (h1 : Next (oneSixSpec 5 16) 1 11 (f 1) (f 2))
    (h2 : Next (oneSixSpec 5 16) 2 0 (f 2) (f 3))
    (h3 : Next (oneSixSpec 5 16) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level5 0 := by
    change f 1 ∈ [initialOneSix]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (oneSixSpec 5 16) 1 11 (f 1) (f 2) (level5 1)
    (step5_0 (f 1) hm0) h1
  have hm2 := certificate_mem (oneSixSpec 5 16) 2 0 (f 2) (f 3) (level5 2)
    (step5_1 (f 2) hm1) h2
  have hbad := certificate_mem (oneSixSpec 5 16) 3 0 (f 3) (f 4) (level5 3)
    (step5_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

private def level6 : Nat → List (List Cell)
  | 0 => [initialOneSix]
  | 1 => [[⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row6_0 :
    Certificate (oneSixSpec 14 7) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level6 1) := by
  decide +kernel

private theorem row6_1 :
    Certificate (oneSixSpec 14 7) 2 0
      [⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level6 2) := by
  decide +kernel

private theorem row6_2 :
    Certificate (oneSixSpec 14 7) 3 0
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level6 3) := by
  decide +kernel

private theorem step6_0 (s : List Cell) (hs : s∈level6 0) :
    Certificate (oneSixSpec 14 7) 1 11 s (level6 1) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row6_0

private theorem step6_1 (s : List Cell) (hs : s∈level6 1) :
    Certificate (oneSixSpec 14 7) 2 0 s (level6 2) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row6_1

private theorem step6_2 (s : List Cell) (hs : s∈level6 2) :
    Certificate (oneSixSpec 14 7) 3 0 s (level6 3) := by
  change s ∈ [[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row6_2

private theorem path6_impossible (f : Nat → List Cell)
    (h0 : f 1=initialOneSix)
    (h1 : Next (oneSixSpec 14 7) 1 11 (f 1) (f 2))
    (h2 : Next (oneSixSpec 14 7) 2 0 (f 2) (f 3))
    (h3 : Next (oneSixSpec 14 7) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level6 0 := by
    change f 1 ∈ [initialOneSix]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (oneSixSpec 14 7) 1 11 (f 1) (f 2) (level6 1)
    (step6_0 (f 1) hm0) h1
  have hm2 := certificate_mem (oneSixSpec 14 7) 2 0 (f 2) (f 3) (level6 2)
    (step6_1 (f 2) hm1) h2
  have hbad := certificate_mem (oneSixSpec 14 7) 3 0 (f 3) (f 4) (level6 3)
    (step6_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

private def level7 : Nat → List (List Cell)
  | 0 => [initialOneSix]
  | 1 => [[⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row7_0 :
    Certificate (oneSixSpec 14 16) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level7 1) := by
  decide +kernel

private theorem row7_1 :
    Certificate (oneSixSpec 14 16) 2 0
      [⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level7 2) := by
  decide +kernel

private theorem row7_2 :
    Certificate (oneSixSpec 14 16) 3 0
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level7 3) := by
  decide +kernel

private theorem step7_0 (s : List Cell) (hs : s∈level7 0) :
    Certificate (oneSixSpec 14 16) 1 11 s (level7 1) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row7_0

private theorem step7_1 (s : List Cell) (hs : s∈level7 1) :
    Certificate (oneSixSpec 14 16) 2 0 s (level7 2) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row7_1

private theorem step7_2 (s : List Cell) (hs : s∈level7 2) :
    Certificate (oneSixSpec 14 16) 3 0 s (level7 3) := by
  change s ∈ [[⟨16,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_singleton] at hs
  subst s
  exact row7_2

private theorem path7_impossible (f : Nat → List Cell)
    (h0 : f 1=initialOneSix)
    (h1 : Next (oneSixSpec 14 16) 1 11 (f 1) (f 2))
    (h2 : Next (oneSixSpec 14 16) 2 0 (f 2) (f 3))
    (h3 : Next (oneSixSpec 14 16) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level7 0 := by
    change f 1 ∈ [initialOneSix]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (oneSixSpec 14 16) 1 11 (f 1) (f 2) (level7 1)
    (step7_0 (f 1) hm0) h1
  have hm2 := certificate_mem (oneSixSpec 14 16) 2 0 (f 2) (f 3) (level7 2)
    (step7_1 (f 2) hm1) h2
  have hbad := certificate_mem (oneSixSpec 14 16) 3 0 (f 3) (f 4) (level7 3)
    (step7_2 (f 3) hm2) h3
  change f 4 ∈ ([] : List (List Cell)) at hbad
  exact List.not_mem_nil hbad

theorem fourteen_three_columns_impossible (b c : Nat)
    (hb : b=1 ∨ b=10) (hc : c=8 ∨ c=17)
    (f : Nat → List Cell) (h0 : f 1=initialFourteen)
    (h1 : Next (fourteenSpec b c) 1 11 (f 1) (f 2))
    (h2 : Next (fourteenSpec b c) 2 0 (f 2) (f 3))
    (h3 : Next (fourteenSpec b c) 3 0 (f 3) (f 4)) : False := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact path0_impossible f h0 h1 h2 h3
  · exact path1_impossible f h0 h1 h2 h3
  · exact path2_impossible f h0 h1 h2 h3
  · exact path3_impossible f h0 h1 h2 h3

theorem one_six_three_columns_impossible (b c : Nat)
    (hb : b=5 ∨ b=14) (hc : c=7 ∨ c=16)
    (f : Nat → List Cell) (h0 : f 1=initialOneSix)
    (h1 : Next (oneSixSpec b c) 1 11 (f 1) (f 2))
    (h2 : Next (oneSixSpec b c) 2 0 (f 2) (f 3))
    (h3 : Next (oneSixSpec b c) 3 0 (f 3) (f 4)) : False := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact path4_impossible f h0 h1 h2 h3
  · exact path5_impossible f h0 h1 h2 h3
  · exact path6_impossible f h0 h1 h2 h3
  · exact path7_impossible f h0 h1 h2 h3

#print axioms fourteen_three_columns_impossible
#print axioms one_six_three_columns_impossible

end Actual196BLateTwoFinite
