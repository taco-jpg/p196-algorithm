import P196.NeutralNineRightWidthFour.Core

/-! Exhaustion of the first possible positive neutral-nine RIGHT width.
The46 roots are derived from existing all-width suffix, charge and support
theorems. Their first12 actual transitions are checked by the Lean kernel. -/
namespace NeutralNineRightWidthFour

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap Agent2Exterior PaperMod11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def roots : List (List Nat) := [
  [0,0,1,4],
  [0,11,1,4],
  [1,1,1,4],
  [1,10,10,4],
  [1,12,1,4],
  [2,2,1,4],
  [2,13,1,4],
  [3,1,10,4],
  [3,3,1,4],
  [3,12,10,4],
  [3,14,1,4],
  [4,4,1,4],
  [4,15,1,4],
  [5,3,10,4],
  [5,5,1,4],
  [5,14,10,4],
  [5,16,1,4],
  [6,6,1,4],
  [6,17,1,4],
  [7,5,10,4],
  [7,7,1,4],
  [7,18,1,4],
  [8,8,1,4],
  [10,10,1,4],
  [11,0,1,4],
  [11,11,1,4],
  [12,1,1,4],
  [12,10,10,4],
  [12,12,1,4],
  [13,2,1,4],
  [13,13,1,4],
  [14,1,10,4],
  [14,3,1,4],
  [14,12,10,4],
  [14,14,1,4],
  [15,4,1,4],
  [15,15,1,4],
  [16,3,10,4],
  [16,5,1,4],
  [16,14,10,4],
  [16,16,1,4],
  [17,6,1,4],
  [17,17,1,4],
  [18,5,10,4],
  [18,7,1,4],
  [18,18,1,4]
]

private theorem one_four_complete :
    ∀ a b : Fin 19,
      4≤([a.val,b.val,1,4].filter (fun x => decide (x≠9))).length →
      alternatingSum [a.val,b.val,1,4]%11=8 →
      [a.val,b.val,1,4]∈roots := by
  decide +kernel

private theorem ten_four_complete :
    ∀ a b : Fin 19,
      4≤([a.val,b.val,10,4].filter (fun x => decide (x≠9))).length →
      alternatingSum [a.val,b.val,10,4]%11=8 →
      b.val∈[1,3,5,10,12,14] →
      [a.val,b.val,10,4]∈roots := by
  decide +kernel

theorem roots_rejected :
    roots.all (fun P => !(follows 12 0 P))=true := by
  decide +kernel

private theorem four_shape (P : List Nat) (hw : P.length=4) :
    ∃ a b x d : Nat, P=[a,b,x,d] := by
  rcases P with _|⟨a,P⟩
  · simp at hw
  rcases P with _|⟨b,P⟩
  · simp at hw
  rcases P with _|⟨x,P⟩
  · simp at hw
  rcases P with _|⟨d,P⟩
  · simp at hw
  have hz : P.length=0 := by
    simp only [List.length_cons] at hw
    omega
  have hp : P=[] := List.length_eq_zero.mp hz
  subst P
  exact ⟨a,b,x,d,rfl⟩

theorem actual_root_mem (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=4)
    (hR : ReturningNeutralRightCap C Q) : Q 0∈roots := by
  have hpos : 0<(Q 0).length := by omega
  rcases four_shape (Q 0) hw with ⟨a,b,x,d,hroot⟩
  have hd := (returning_neutral_root_terminal_four C Q hR [a,b,x] d
    (by simpa using hroot)).1
  subst d
  have hx := returning_neutral_root_penultimate_options C Q hR [a,b] x 4
    (by simpa using hroot)
  have ha : a≤18 := (hR 0 (by decide)).2.1 a (by simp [hroot])
  have hb : b≤18 := (hR 0 (by decide)).2.1 b (by simp [hroot])
  let af : Fin 19 := ⟨a,by omega⟩
  let bf : Fin 19 := ⟨b,by omega⟩
  have hs := returning_neutral_root_four_defects C Q hW hpos hR
  have hc := returning_neutral_root_charge C Q hW hpos hR
  rw [hroot] at hs hc
  have hc' : alternatingSum [a,b,x,4]%11=8 := by simpa using hc
  rcases hx with rfl|rfl
  · rw [hroot]
    exact one_four_complete af bf hs hc'
  · have ht := returning_neutral_root_ten_options C Q hR [a] b
      (by simpa using hroot)
    rw [hroot]
    exact ten_four_complete af bf hs hc' ht

/-- No actual constant-width228 neutral RIGHT return has free width4.
The inlet sequence remains arbitrary: its value at each edge is forced
from that same accepted collar, not supplied as a search assumption. -/
theorem no_right_width_four (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=4)
    (hR : ReturningNeutralRightCap C Q) : False := by
  have hm := actual_root_mem C Q hW hw hR
  have hf := actual_follows C Q hW hw hR 12 0 (by decide)
  have hb : (!(follows 12 0 (Q 0)))=true :=
    (List.all_eq_true.mp roots_rejected) (Q 0) hm
  rw [hf] at hb
  cases hb

theorem returning_neutral_width_at_least_five (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q)
    (hpos : 0<(Q 0).length) (hR : ReturningNeutralRightCap C Q) :
    5≤(Q 0).length := by
  have hfour := returning_neutral_width_at_least_four C Q hW hpos hR
  have hnot : (Q 0).length≠4 := by
    intro hw
    exact no_right_width_four C Q hW hw hR
  omega

#print axioms one_four_complete
#print axioms ten_four_complete
#print axioms roots_rejected
#print axioms actual_root_mem
#print axioms no_right_width_four
#print axioms returning_neutral_width_at_least_five
end NeutralNineRightWidthFour
