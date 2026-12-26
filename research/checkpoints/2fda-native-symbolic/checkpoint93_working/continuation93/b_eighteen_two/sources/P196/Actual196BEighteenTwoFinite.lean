import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Four conditional physical carry histories behind the B prefix [18,17,2].
There are three eleven-row cases and one thirteen-row case. Each keeps
the first three row coefficients and the exact initial carry cell.
Twelve closed certificates exclude output columns 11,0,0.
This is only a conditional finite theorem; the actual-orbit lift is separate.
The explicit constructive decision instance and local opacity retain
the original strict resource limits. No compilation is claimed here.
-/
namespace Actual196BEighteenTwoFinite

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
  | 0 => [⟨1,[10,2,9]⟩,⟨0,[1,3,11]⟩,⟨0,[2,7,2]⟩,⟨0,[4,14,5]⟩,⟨0,[9,8,11]⟩,⟨1,[18,17,2]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]
  | 1 => [⟨1,[10,2,18]⟩,⟨0,[1,3,11]⟩,⟨0,[2,7,2]⟩,⟨0,[4,14,5]⟩,⟨0,[9,8,11]⟩,⟨1,[18,17,2]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]
  | 2 => [⟨1,[10,11,18]⟩,⟨0,[1,3,11]⟩,⟨0,[2,7,2]⟩,⟨0,[4,14,5]⟩,⟨0,[9,8,11]⟩,⟨1,[18,17,2]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]
  | 3 => [⟨1,[10,11,9]⟩,⟨0,[1,3,1]⟩,⟨0,[2,6,2]⟩,⟨0,[4,12,4]⟩,⟨0,[9,4,10]⟩,⟨1,[18,9,1]⟩,⟨0,[9,8,11]⟩,⟨1,[18,17,2]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]
  | _ => []

def initial : Nat → List Cell
  | 0 => [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
  | 1 => [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
  | 2 => [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
  | 3 => [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
  | _ => []

def level : Nat → Nat → List (List Cell)
  | j,0 => [initial j]
  | 0,1 => [[⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 0,2 => [[⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 1,1 => [[⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 1,2 => [[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 2,1 => [[⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2,2 => [[⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 3,1 => [[⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 3,2 => [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _,_ => []

private theorem row_0_0 :
    Certificate (spec 0) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 1) := by
  decide +kernel

private theorem row_0_1 :
    Certificate (spec 0) 2 0
      [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level 0 2) := by
  decide +kernel

private theorem row_0_2 :
    Certificate (spec 0) 3 0
      [⟨9,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_1_0 :
    Certificate (spec 1) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 1) := by
  decide +kernel

private theorem row_1_1 :
    Certificate (spec 1) 2 0
      [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level 1 2) := by
  decide +kernel

private theorem row_1_2 :
    Certificate (spec 1) 3 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_2_0 :
    Certificate (spec 2) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 2 1) := by
  decide +kernel

private theorem row_2_1 :
    Certificate (spec 2) 2 0
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level 2 2) := by
  decide +kernel

private theorem row_2_2 :
    Certificate (spec 2) 3 0
      [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level 2 3) := by
  decide +kernel

private theorem row_3_0 :
    Certificate (spec 3) 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 3 1) := by
  decide +kernel

private theorem row_3_1 :
    Certificate (spec 3) 2 0
      [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level 3 2) := by
  decide +kernel

private theorem row_3_2 :
    Certificate (spec 3) 3 0
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level 3 3) := by
  decide +kernel

private theorem step_0 (j : Nat) (hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3)
    (s : List Cell) (hs : s∈level j 0) :
    Certificate (spec j) 1 11 s (level j 1) := by
  rcases hj with rfl | rfl | rfl | rfl
  · simp only [level,initial,List.mem_singleton] at hs
    subst s
    exact row_0_0
  · simp only [level,initial,List.mem_singleton] at hs
    subst s
    exact row_1_0
  · simp only [level,initial,List.mem_singleton] at hs
    subst s
    exact row_2_0
  · simp only [level,initial,List.mem_singleton] at hs
    subst s
    exact row_3_0

private theorem step_1 (j : Nat) (hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3)
    (s : List Cell) (hs : s∈level j 1) :
    Certificate (spec j) 2 0 s (level j 2) := by
  rcases hj with rfl | rfl | rfl | rfl
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_0_1
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_1_1
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_2_1
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_3_1

private theorem step_2 (j : Nat) (hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3)
    (s : List Cell) (hs : s∈level j 2) :
    Certificate (spec j) 3 0 s (level j 3) := by
  rcases hj with rfl | rfl | rfl | rfl
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_0_2
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_1_2
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_2_2
  · simp only [level,List.mem_singleton] at hs
    subst s
    exact row_3_2

/-- All paths use the same cells at shared column boundaries. -/
theorem three_columns_impossible (j : Nat)
    (hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3) (f : Nat → List Cell)
    (h0 : f 1=initial j)
    (h1 : Next (spec j) 1 11 (f 1) (f 2))
    (h2 : Next (spec j) 2 0 (f 2) (f 3))
    (h3 : Next (spec j) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level j 0 := by
    simpa only [level] using (List.mem_singleton.mpr h0)
  have hm1 := certificate_mem (spec j) 1 11 (f 1) (f 2) (level j 1)
    (step_0 j hj (f 1) hm0) h1
  have hm2 := certificate_mem (spec j) 2 0 (f 2) (f 3) (level j 2)
    (step_1 j hj (f 2) hm1) h2
  have hbad := certificate_mem (spec j) 3 0 (f 3) (f 4) (level j 3)
    (step_2 j hj (f 3) hm2) h3
  rcases hj with rfl | rfl | rfl | rfl <;>
    simpa only [level,List.not_mem_nil] using hbad

#print axioms three_columns_impossible

end Actual196BEighteenTwoFinite
