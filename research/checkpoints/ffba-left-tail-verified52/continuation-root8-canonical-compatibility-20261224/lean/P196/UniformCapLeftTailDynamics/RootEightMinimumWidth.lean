import P196.UniformCapLeftTailDynamics.RootEightClosingFifthRefined
import P196.UniformCapLeftTailDynamics.OpeningHeads

/-! The actual root-eight fifth bound excludes the width-five boundary
by the already verified opening-head restriction. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal
open OpeningThirdInternal OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false

theorem returning_left_root_eight_width_ge_six
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    6≤(Q 0).length := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hsmall := returning_left_root_eight_fifth_le_seven Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨P,R,_,h0,_⟩ := hshape.2
  have ht : tail2 (Q 0)=8 ∧ tail1 (Q 0)=6 ∧ tail0 (Q 0)=2 := by
    rw [hroot]
    exact (opening_append_tails P0 8 6 2).2
  have hv : tail3 (Q 0)=0 := by
    rw [h0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have hs := split_five (Q 0) hwidth
  rw [hv,ht.1,ht.2.1,ht.2.2] at hs
  have hne : prefix5 (Q 0)≠[] := by
    intro he
    rw [he,List.nil_append] at hs
    have hh := UniformCapOpeningHeads.returning_left_root_head
      0 Q h (0 : Fin 3) (tail4 (Q 0)) [0,8,6,2] hs
    omega
  have hp : 1≤(prefix5 (Q 0)).length := by
    have hz : (prefix5 (Q 0)).length≠0 :=
      fun he => hne (List.length_eq_zero_iff.mp he)
    omega
  have hlen := congrArg List.length hs
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  omega

theorem checked_left_root_eight_width_ge_six
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    6≤(rowFn rows 0).length :=
  returning_left_root_eight_width_ge_six (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_width_ge_six
#print axioms checked_left_root_eight_width_ge_six
end UniformCapLeftTailDynamics
