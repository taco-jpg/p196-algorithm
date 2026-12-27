import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Two exact ten-row histories beginning [9,13,5] or [9,13,14].
Each has a singleton initial frontier, two singleton successors, then
an empty frontier under output columns11,0,0. Six closed certificates
are checked constructively. The actual-row lift is separate.
The local Decidable/opacity pattern is the reviewed source-only preflight;
no compilation or performance success is inferred.
-/
namespace Actual196BFourEighteenFinite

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

def spec (c : Nat) : List Spec :=
  [⟨1,[9,13,c]⟩,⟨1,[10,3,9]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,
    ⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,
    ⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initial : List Cell := [⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def level5 : Nat → List (List Cell)
  | 0 => [initial]
  | 1 => [[⟨13,1,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨5,0,0⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row5_0 :
    Certificate (spec 5) 1 11
      [⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level5 1) := by
  decide +kernel

private theorem row5_1 :
    Certificate (spec 5) 2 0
      [⟨13,1,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level5 2) := by
  decide +kernel

private theorem row5_2 :
    Certificate (spec 5) 3 0
      [⟨5,0,0⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level5 3) := by
  decide +kernel

private theorem step5_0 (s : List Cell) (hs : s∈level5 0) :
    Certificate (spec 5) 1 11 s (level5 1) := by
  simp only [level5,initial,List.mem_singleton] at hs
  subst s
  exact row5_0

private theorem step5_1 (s : List Cell) (hs : s∈level5 1) :
    Certificate (spec 5) 2 0 s (level5 2) := by
  simp only [level5,List.mem_singleton] at hs
  subst s
  exact row5_1

private theorem step5_2 (s : List Cell) (hs : s∈level5 2) :
    Certificate (spec 5) 3 0 s (level5 3) := by
  simp only [level5,List.mem_singleton] at hs
  subst s
  exact row5_2

private theorem path5_impossible (f : Nat → List Cell)
    (h0 : f 1=initial)
    (h1 : Next (spec 5) 1 11 (f 1) (f 2))
    (h2 : Next (spec 5) 2 0 (f 2) (f 3))
    (h3 : Next (spec 5) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level5 0 := by
    simpa only [level5] using (List.mem_singleton.mpr h0)
  have hm1 := certificate_mem (spec 5) 1 11 (f 1) (f 2) (level5 1)
    (step5_0 (f 1) hm0) h1
  have hm2 := certificate_mem (spec 5) 2 0 (f 2) (f 3) (level5 2)
    (step5_1 (f 2) hm1) h2
  have hbad := certificate_mem (spec 5) 3 0 (f 3) (f 4) (level5 3)
    (step5_2 (f 3) hm2) h3
  simpa only [level5,List.not_mem_nil] using hbad

private def level14 : Nat → List (List Cell)
  | 0 => [initial]
  | 1 => [[⟨13,1,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨14,1,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row14_0 :
    Certificate (spec 14) 1 11
      [⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level14 1) := by
  decide +kernel

private theorem row14_1 :
    Certificate (spec 14) 2 0
      [⟨13,1,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level14 2) := by
  decide +kernel

private theorem row14_2 :
    Certificate (spec 14) 3 0
      [⟨14,1,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level14 3) := by
  decide +kernel

private theorem step14_0 (s : List Cell) (hs : s∈level14 0) :
    Certificate (spec 14) 1 11 s (level14 1) := by
  simp only [level14,initial,List.mem_singleton] at hs
  subst s
  exact row14_0

private theorem step14_1 (s : List Cell) (hs : s∈level14 1) :
    Certificate (spec 14) 2 0 s (level14 2) := by
  simp only [level14,List.mem_singleton] at hs
  subst s
  exact row14_1

private theorem step14_2 (s : List Cell) (hs : s∈level14 2) :
    Certificate (spec 14) 3 0 s (level14 3) := by
  simp only [level14,List.mem_singleton] at hs
  subst s
  exact row14_2

private theorem path14_impossible (f : Nat → List Cell)
    (h0 : f 1=initial)
    (h1 : Next (spec 14) 1 11 (f 1) (f 2))
    (h2 : Next (spec 14) 2 0 (f 2) (f 3))
    (h3 : Next (spec 14) 3 0 (f 3) (f 4)) : False := by
  have hm0 : f 1∈level14 0 := by
    simpa only [level14] using (List.mem_singleton.mpr h0)
  have hm1 := certificate_mem (spec 14) 1 11 (f 1) (f 2) (level14 1)
    (step14_0 (f 1) hm0) h1
  have hm2 := certificate_mem (spec 14) 2 0 (f 2) (f 3) (level14 2)
    (step14_1 (f 2) hm1) h2
  have hbad := certificate_mem (spec 14) 3 0 (f 3) (f 4) (level14 3)
    (step14_2 (f 3) hm2) h3
  simpa only [level14,List.not_mem_nil] using hbad

/-- Only the stated shared-cell Next path is excluded. -/
theorem three_columns_impossible (c : Nat) (hc : c=5 ∨ c=14)
    (f : Nat → List Cell) (h0 : f 1=initial)
    (h1 : Next (spec c) 1 11 (f 1) (f 2))
    (h2 : Next (spec c) 2 0 (f 2) (f 3))
    (h3 : Next (spec c) 3 0 (f 3) (f 4)) : False := by
  rcases hc with rfl | rfl
  · exact path5_impossible f h0 h1 h2 h3
  · exact path14_impossible f h0 h1 h2 h3

#print axioms three_columns_impossible

end Actual196BFourEighteenFinite
