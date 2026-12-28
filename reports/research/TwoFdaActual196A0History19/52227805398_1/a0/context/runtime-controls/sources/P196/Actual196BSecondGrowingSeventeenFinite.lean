import P196.Actual196AZeroTagTwoFourteenInterface

/-!
The same thirteen-row second B history forces its oldest fourth
coefficient to3 or7. The first two singleton column frontiers and
the complete third-column outputs are reused from saved exact data.
The third certificate retains the actual input coefficient.
No compilation claim is made.
-/
namespace Actual196BSecondGrowingSeventeenFinite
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

def specs : List Spec := [⟨0,[5,14,8]⟩,⟨1,[11,8,17]⟩,⟨0,[2,10,16]⟩,⟨0,[5,1,14]⟩,⟨1,[10,3,9]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initial : List Cell := [⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def afterOne : List Cell := [⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]

private def afterTwo : List Cell := [⟨0,0,0⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]

private theorem checked_first :
    Certificate specs 1 11 initial [afterOne] := by
  decide +kernel

private theorem checked_second :
    Certificate specs 2 0 afterOne [afterTwo] := by
  decide +kernel

private theorem checked_third_input :
    ∀ a : Fin 19, ∀ z ∈ follow specs afterTwo 3 a.val,
      z.1=0 → a.val=3 ∨ a.val=7 := by
  decide +kernel

/-- The supplied third-column input is preserved by the finite implication. -/
theorem fourth_input_restricted (f : Nat → List Cell) (a : Fin 19)
    (h0 : f 1=initial)
    (h1 : Next specs 1 11 (f 1) (f 2))
    (h2 : Next specs 2 0 (f 2) (f 3))
    (h3 : (0,f 4)∈follow specs (f 3) 3 a.val) :
    a.val=3 ∨ a.val=7 := by
  have hc1 : Certificate specs 1 11 (f 1) [afterOne] := by
    rw [h0]
    exact checked_first
  have hm1 := certificate_mem specs 1 11 (f 1) (f 2) [afterOne] hc1 h1
  have he1 : f 2=afterOne := List.mem_singleton.mp hm1
  have hc2 : Certificate specs 2 0 (f 2) [afterTwo] := by
    rw [he1]
    exact checked_second
  have hm2 := certificate_mem specs 2 0 (f 2) (f 3) [afterTwo] hc2 h2
  have he2 : f 3=afterTwo := List.mem_singleton.mp hm2
  rw [he2] at h3
  exact checked_third_input a (0,f 4) h3 rfl

#print axioms fourth_input_restricted

end Actual196BSecondGrowingSeventeenFinite
