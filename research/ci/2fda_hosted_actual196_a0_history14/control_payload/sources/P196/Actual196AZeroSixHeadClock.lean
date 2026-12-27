import P196.Actual196AZeroTagTwoFourteenInterface

/-! Two genuine-history row shapes cannot emit three consecutive nines.
The physical same-orbit interpretation is a separate theorem. -/

namespace Actual196AZeroSixHeadClock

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

def spec : Nat → List Spec
  | 0 => [⟨1,[15]⟩,⟨0,[6,8]⟩,⟨1,[12]⟩,⟨0,[3,11]⟩,⟨0,[7,3]⟩,⟨1,[14,7,3]⟩,⟨0,[5,12,10]⟩,⟨1,[11,5,2]⟩,⟨0,[2,7,7]⟩,⟨0,[4,14,15]⟩,⟨1,[9]⟩,⟨1,[10]⟩,⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[4]⟩,⟨0,[8]⟩]
  | 1 => [⟨1,[12]⟩,⟨0,[3,4]⟩,⟨0,[6,8]⟩,⟨1,[12]⟩,⟨0,[3,11]⟩,⟨0,[7,3]⟩,⟨1,[14,7,3]⟩,⟨0,[5,12,10]⟩,⟨1,[11,5,2]⟩,⟨0,[2,7,7]⟩,⟨0,[4,14,15]⟩,⟨1,[9]⟩,⟨1,[10]⟩,⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[4]⟩,⟨0,[8]⟩]
  | _ => []

def initial : Nat → List Cell
  | 0 => [⟨15,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
  | 1 => [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
  | _ => []

def level : Nat → Nat → List (List Cell)
  | j,0 => [initial j]
  | 0,1 => [[⟨2,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩],
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]
  | 1,1 => [[⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩],
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]
  | 1,2 => [[⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]]
  | _,_ => []

private theorem row_0_0_0 :
    Certificate (spec 0) 1 9 [⟨15,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 0 1) := by
  decide +kernel

private theorem level_0_0_certificate (s : List Cell)
    (hs : s ∈ level 0 0) :
    Certificate (spec 0) 1 9 s (level 0 1) := by
  simp only [level,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_0_0_0

private theorem row_0_1_0 :
    Certificate (spec 0) 2 9 [⟨2,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 0 2) := by
  decide +kernel

private theorem row_0_1_1 :
    Certificate (spec 0) 2 9 [⟨11,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 0 2) := by
  decide +kernel

private theorem level_0_1_certificate (s : List Cell)
    (hs : s ∈ level 0 1) :
    Certificate (spec 0) 2 9 s (level 0 2) := by
  simp only [level,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact row_0_1_0
  · exact row_0_1_1

private theorem level_0_2_certificate (s : List Cell)
    (hs : s ∈ level 0 2) :
    Certificate (spec 0) 3 9 s (level 0 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_0_0 :
    Certificate (spec 1) 1 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 1) := by
  decide +kernel

private theorem level_1_0_certificate (s : List Cell)
    (hs : s ∈ level 1 0) :
    Certificate (spec 1) 1 9 s (level 1 1) := by
  simp only [level,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_0_0

private theorem row_1_1_0 :
    Certificate (spec 1) 2 9 [⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 2) := by
  decide +kernel

private theorem row_1_1_1 :
    Certificate (spec 1) 2 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 2) := by
  decide +kernel

private theorem level_1_1_certificate (s : List Cell)
    (hs : s ∈ level 1 1) :
    Certificate (spec 1) 2 9 s (level 1 2) := by
  simp only [level,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact row_1_1_0
  · exact row_1_1_1

private theorem row_1_2_0 :
    Certificate (spec 1) 3 9 [⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_1 :
    Certificate (spec 1) 3 9 [⟨5,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_2 :
    Certificate (spec 1) 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_3 :
    Certificate (spec 1) 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_4 :
    Certificate (spec 1) 3 9 [⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_5 :
    Certificate (spec 1) 3 9 [⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_6 :
    Certificate (spec 1) 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_7 :
    Certificate (spec 1) 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem level_1_2_certificate (s : List Cell)
    (hs : s ∈ level 1 2) :
    Certificate (spec 1) 3 9 s (level 1 3) := by
  simp only [level,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1_2_0
  · exact row_1_2_1
  · exact row_1_2_2
  · exact row_1_2_3
  · exact row_1_2_4
  · exact row_1_2_5
  · exact row_1_2_6
  · exact row_1_2_7

private theorem step_certificate (j n : Nat) (s : List Cell)
    (hj : j≤1) (hn : n<3) (hs : s ∈ level j n) :
    Certificate (spec j) (n+1) 9 s (level j (n+1)) := by
  have hc : j=0 ∨ j=1 := by omega
  rcases hc with rfl | rfl
  · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hnc with rfl | rfl | rfl
    · exact level_0_0_certificate s hs
    · exact level_0_1_certificate s hs
    · exact level_0_2_certificate s hs
  · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hnc with rfl | rfl | rfl
    · exact level_1_0_certificate s hs
    · exact level_1_1_certificate s hs
    · exact level_1_2_certificate s hs

/-- One fixed row case and one state sequence cannot emit three nines. -/
theorem no_three_nines (j : Nat) (hj : j≤1) (f : Nat → List Cell)
    (h0 : f 0=initial j)
    (hnext : ∀ n, n<3 → Next (spec j) (n+1) 9 (f n) (f (n+1))) :
    False := by
  have hmem : ∀ n, n≤3 → f n ∈ level j n := by
    intro n
    induction n with
    | zero =>
        intro _
        have hcases : j=0 ∨ j=1 := by omega
        rcases hcases with rfl | rfl
        · change f 0 ∈ [initial 0]
          exact List.mem_singleton.mpr h0
        · change f 0 ∈ [initial 1]
          exact List.mem_singleton.mpr h0
    | succ n ih =>
        intro hn
        exact certificate_mem (spec j) (n+1) 9 (f n) (f (n+1))
          (level j (n+1))
          (step_certificate j n (f n) hj (by omega) (ih (by omega)))
          (hnext n (by omega))
  have he : level j 3=[] := by
    have hc : j=0 ∨ j=1 := by omega
    rcases hc with rfl | rfl <;> rfl
  have hbad := hmem 3 (by decide)
  rw [he] at hbad
  exact List.not_mem_nil hbad

#print axioms no_three_nines

end Actual196AZeroSixHeadClock
