import P196.Actual196AZeroTagTwoFourteenInterface

/-!
One exact thirteen-row carry history behind [18,17,11] followed by
the eighth prefix [18,9,5]. Four closed certificates exclude the
shared output columns 11,0,0,0. The actual-orbit lift is separate.
The constructive instance and local opacity match the source-only
preflight pattern; strict compilation is still pending.
-/
namespace Actual196BSeventeenElevenFinite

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

def spec : List Spec := [⟨1,[10,11,9]⟩,⟨0,[1,3,1]⟩,⟨0,[2,6,2]⟩,⟨0,[4,12,5]⟩,⟨0,[9,4,12]⟩,⟨1,[18,9,5]⟩,⟨0,[9,8,15]⟩,⟨1,[18,17,11]⟩,⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initial : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

def level : Nat → List (List Cell)
  | 0 => [initial]
  | 1 => [[⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]
  | 2 => [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 3 => [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | _ => []

private theorem row_0 :
    Certificate spec 1 11
      [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1) := by
  decide +kernel

private theorem row_1 :
    Certificate spec 2 0
      [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level 2) := by
  decide +kernel

private theorem row_2 :
    Certificate spec 3 0
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨11,1,1⟩,⟨10,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level 3) := by
  decide +kernel

private theorem row_3 :
    Certificate spec 4 0
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level 4) := by
  decide +kernel

private theorem step_0 (s : List Cell) (hs : s∈level 0) :
    Certificate spec 1 11 s (level 1) := by
  simp only [level,initial,List.mem_singleton] at hs
  subst s
  exact row_0

private theorem step_1 (s : List Cell) (hs : s∈level 1) :
    Certificate spec 2 0 s (level 2) := by
  simp only [level,List.mem_singleton] at hs
  subst s
  exact row_1

private theorem step_2 (s : List Cell) (hs : s∈level 2) :
    Certificate spec 3 0 s (level 3) := by
  simp only [level,List.mem_singleton] at hs
  subst s
  exact row_2

private theorem step_3 (s : List Cell) (hs : s∈level 3) :
    Certificate spec 4 0 s (level 4) := by
  simp only [level,List.mem_singleton] at hs
  subst s
  exact row_3

/-- Every step uses the same actual cell at its shared boundary. -/
theorem four_columns_impossible (f : Nat → List Cell)
    (h0 : f 1=initial)
    (h1 : Next spec 1 11 (f 1) (f 2))
    (h2 : Next spec 2 0 (f 2) (f 3))
    (h3 : Next spec 3 0 (f 3) (f 4))
    (h4 : Next spec 4 0 (f 4) (f 5)) : False := by
  have hm0 : f 1∈level 0 := by
    simpa only [level] using (List.mem_singleton.mpr h0)
  have hm1 := certificate_mem spec 1 11 (f 1) (f 2) (level 1)
    (step_0 (f 1) hm0) h1
  have hm2 := certificate_mem spec 2 0 (f 2) (f 3) (level 2)
    (step_1 (f 2) hm1) h2
  have hm3 := certificate_mem spec 3 0 (f 3) (f 4) (level 3)
    (step_2 (f 3) hm2) h3
  have hbad := certificate_mem spec 4 0 (f 4) (f 5) (level 4)
    (step_3 (f 4) hm3) h4
  simpa only [level,List.not_mem_nil] using hbad

#print axioms four_columns_impossible

end Actual196BSeventeenElevenFinite
