import P196.UniformCapLeftTailDynamics.RootEightMinimumWidth
import P196.UniformCapLeftTailDynamics.RootEightFifthIntersection
import P196.UniformCapLeftTailDynamics.RootEightWidthSix
import P196.UniformCapLeftTailDynamics.RootPairSixThirdEight

/-! The same actual root-eight family has free width at least seven.
Existing head and charge restrictions leave only the two already rejected
width-six words. No additional cap enumeration is performed. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal
open OpeningThirdInternal OpeningSixthInternal Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem root_eight_six_charge_options (a n : Nat)
    (ha : a=8 ∨ a=17 ∨ a=18)
    (hn : n∈[1,2,4,6,7,8])
    (hc : alternatingSum [a,n,0,8,6,2]%11=1) :
    (a=17 ∧ n=1) ∨ (a=18 ∧ n=2) := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hn
  simp only [alternatingSum] at hc
  omega

private theorem root_eight_width_six_false
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2])
    (hw6 : (Q 0).length=6) : False := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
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
  have hlen := congrArg List.length hs
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  have hp5 : (prefix5 (Q 0)).length=1 := by omega
  cases hp : prefix5 (Q 0) with
  | nil => simp only [hp,List.length_nil] at hp5; omega
  | cons a L =>
    have hL : L=[] := List.length_eq_zero_iff.mp (by
      rw [hp] at hp5
      simp only [List.length_cons] at hp5
      omega)
    rw [hp,hL] at hs
    let n := tail4 (Q 0)
    have hrow : Q 0=[a,n,0,8,6,2] := by simpa only [List.cons_append,List.nil_append] using hs
    have ha := UniformCapOpeningHeads.returning_left_root_head
      0 Q h (0 : Fin 3) a [n,0,8,6,2] hrow
    have hn : n∈[1,2,4,6,7,8] :=
      returning_left_root_eight_fifth_small_domain Q h P0 hroot
    have hc := returning_left_all_phase_charge_automatic 0 Q h (0 : Fin 228)
    change alternatingSum (Q 0)%11=leftPhaseResidue (Q 0).length 0 0 at hc
    rw [hrow] at hc
    change alternatingSum [a,n,0,8,6,2]%11=leftPhaseResidue 6 0 0 at hc
    rw [odd_opening_phase0_charge] at hc
    rcases root_eight_six_charge_options a n ha hn hc with he | he
    · exact returning_left_root_eight_width_six_candidate_rejected (0 : Fin 2) Q h
        (by simpa [rootEightWidthSixCandidate,he.1,he.2] using hrow)
    · exact returning_left_root_eight_width_six_candidate_rejected (1 : Fin 2) Q h
        (by simpa [rootEightWidthSixCandidate,he.1,he.2] using hrow)

theorem returning_left_root_eight_width_ge_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    7≤(Q 0).length := by
  have h6 := returning_left_root_eight_width_ge_six Q h P0 hroot
  have hne : (Q 0).length≠6 := root_eight_width_six_false Q h P0 hroot
  omega

theorem checked_left_root_eight_width_ge_seven
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    7≤(rowFn rows 0).length :=
  returning_left_root_eight_width_ge_seven (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

theorem returning_left_suffix_w62_width_ge_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (w : Nat) (hroot : Q 0=P++[w,6,2]) :
    7≤(Q 0).length := by
  have hw := returning_left_suffix_w62_third_eight Q h P w hroot
  exact returning_left_root_eight_width_ge_seven Q h P
    (by simpa only [hw] using hroot)

theorem checked_left_suffix_w62_width_ge_seven
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (w : Nat) (hroot : rowFn rows 0=P++[w,6,2]) :
    7≤(rowFn rows 0).length :=
  returning_left_suffix_w62_width_ge_seven (rowFn rows)
    (returning_left_of_checked 0 rows h) P w hroot

#print axioms returning_left_root_eight_width_ge_seven
#print axioms checked_left_root_eight_width_ge_seven
#print axioms returning_left_suffix_w62_width_ge_seven
#print axioms checked_left_suffix_w62_width_ge_seven
end UniformCapLeftTailDynamics
