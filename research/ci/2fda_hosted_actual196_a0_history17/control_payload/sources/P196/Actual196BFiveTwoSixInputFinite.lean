import P196.Actual196AZeroTagTwoFourteenInterface

/-!
The same fourteen-row [5,2,6] history forces its oldest fourth coefficient4.
Only output columns1=11 and2,3=0 are used. The actual coefficient is kept
as the explicit input of follow; an unrelated existential Next input
cannot replace it. Two transition certificates and one input certificate
reuse the already saved exact fourteen-row data. Strict verification is pending.
-/
namespace Actual196BFiveTwoSixInputFinite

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

def specFiveTwoSix : List Spec := [⟨0,[5,2,6]⟩,⟨1,[10,4,12]⟩,⟨0,[1,5,7]⟩,⟨0,[2,10,14]⟩,⟨0,[5,1,9]⟩,⟨1,[10,3,9]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initialFiveTwoSix : List Cell := [⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def level1 : List (List Cell) := [[⟨0,0,0⟩,⟨4,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def level2 : List (List Cell) := [[⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private theorem row1 :
    Certificate specFiveTwoSix 1 11
      [⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] level1 := by
  decide +kernel

private theorem row2 :
    Certificate specFiveTwoSix 2 0
      [⟨0,0,0⟩,⟨4,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] level2 := by
  decide +kernel

private theorem row3_input :
    ∀ a : Fin 19, ∀ z ∈ follow specFiveTwoSix
      [⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] 3 a.val,
      z.1=0 → a.val=4 := by
  decide +kernel

theorem oldest_fourth_four (f : Nat → List Cell) (a : Nat)
    (ha : a<19) (h0 : f 1=initialFiveTwoSix)
    (h1 : Next specFiveTwoSix 1 11 (f 1) (f 2))
    (h2 : Next specFiveTwoSix 2 0 (f 2) (f 3))
    (h3 : (0,f 4)∈follow specFiveTwoSix (f 3) 3 a) : a=4 := by
  have hc1 : Certificate specFiveTwoSix 1 11 (f 1) level1 := by
    rw [h0]
    exact row1
  have hm1 := certificate_mem specFiveTwoSix 1 11 (f 1) (f 2) level1 hc1 h1
  have he1 : f 2=[⟨0,0,0⟩,⟨4,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] := by
    simpa only [level1,List.mem_singleton] using hm1
  have hc2 : Certificate specFiveTwoSix 2 0 (f 2) level2 := by
    rw [he1]
    exact row2
  have hm2 := certificate_mem specFiveTwoSix 2 0 (f 2) (f 3) level2 hc2 h2
  have he2 : f 3=[⟨0,0,0⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] := by
    simpa only [level2,List.mem_singleton] using hm2
  rw [he2] at h3
  exact row3_input ⟨a,ha⟩ (0,f 4) h3 rfl

#print axioms oldest_fourth_four

end Actual196BFiveTwoSixInputFinite
