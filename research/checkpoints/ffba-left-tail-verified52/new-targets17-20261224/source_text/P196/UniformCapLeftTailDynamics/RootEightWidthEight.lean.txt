import P196.UniformCapLeftTailDynamics.RootEightWidthSeven
import P196.UniformCapLeftTailDynamics.RootEightFifthFinalDomain
import P196.UniformCapLeftTailDynamics.RootEightFifthOneOpening
import P196.UniformCapLeftTailDynamics.RootEightWidthSevenRejections

/-! Width at least eight for the SAME actual original root-eight family.
The accepted head, fifth, sixth and charge constraints give exact coverage
of the separate physical rejection certificate. No existence is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal
open OpeningThirdInternal OpeningSixthInternal Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem root_eight_seven_charge_options (a m n : Nat)
    (ha : a=8 ∨ a=17 ∨ a=18) (hm : m≤18)
    (hn : n∈[1,2,4,6]) (hone : n=1 → m=8 ∨ m=17)
    (hc : alternatingSum [a,m,n,0,8,6,2]%11=3) :
    [a,m,n,0,8,6,2]∈rootEightWidthSevenCandidates := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hn
  simp only [alternatingSum] at hc
  rcases ha with rfl | rfl | rfl <;>
    rcases hn with rfl | rfl | rfl | rfl <;>
    simp [rootEightWidthSevenCandidates] <;> omega

private theorem root_eight_width_seven_false
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2])
    (hw7 : (Q 0).length=7) : False := by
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
  have hp5 : (prefix5 (Q 0)).length=2 := by omega
  cases hp : prefix5 (Q 0) with
  | nil => simp only [hp,List.length_nil] at hp5; omega
  | cons a L =>
    cases hL : L with
    | nil => simp only [hp,hL,List.length_cons,List.length_nil] at hp5; omega
    | cons m N =>
      have hN : N=[] := List.length_eq_zero_iff.mp (by
        rw [hp,hL] at hp5
        simp only [List.length_cons] at hp5
        omega)
      have hprefix : prefix5 (Q 0)=[a,m] := by rw [hp,hL,hN]
      rw [hprefix] at hs
      let n := tail4 (Q 0)
      have hrow : Q 0=[a,m,n,0,8,6,2] := by
        simpa only [List.cons_append,List.nil_append] using hs
      have ha := UniformCapOpeningHeads.returning_left_root_head
        0 Q h (0 : Fin 3) a [m,n,0,8,6,2] hrow
      have hb : bounded (Q 0++[2,2]) := (h 0 (by decide)).1
      have hm : m≤18 := hb m (by rw [hrow]; simp)
      have hn : n∈[1,2,4,6] :=
        returning_left_root_eight_fifth_four_values Q h P0 hroot
      have hone : n=1 → m=8 ∨ m=17 := by
        intro hn1
        have hx := returning_left_root_eight_fifth_one_opening Q h P0 hroot hn1
        simpa [hprefix] using hx.2.2.2
      have hc := returning_left_all_phase_charge_automatic 0 Q h (0 : Fin 228)
      change alternatingSum (Q 0)%11=leftPhaseResidue (Q 0).length 0 0 at hc
      rw [hrow] at hc
      change alternatingSum [a,m,n,0,8,6,2]%11=leftPhaseResidue 7 0 0 at hc
      have hres : leftPhaseResidue 7 0 0=3 := by decide +kernel
      rw [hres] at hc
      have hmember := root_eight_seven_charge_options a m n ha hm hn hone hc
      exact returning_left_root_eight_width_seven_candidate_rejected Q h
        (by simpa only [hrow] using hmember)

theorem returning_left_root_eight_width_ge_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    8≤(Q 0).length := by
  have h7 := returning_left_root_eight_width_ge_seven Q h P0 hroot
  have hne : (Q 0).length≠7 := root_eight_width_seven_false Q h P0 hroot
  omega

theorem checked_left_root_eight_width_ge_eight
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    8≤(rowFn rows 0).length :=
  returning_left_root_eight_width_ge_eight (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

theorem returning_left_suffix_w62_width_ge_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (w : Nat) (hroot : Q 0=P++[w,6,2]) :
    8≤(Q 0).length := by
  have hw := returning_left_suffix_w62_third_eight Q h P w hroot
  exact returning_left_root_eight_width_ge_eight Q h P
    (by simpa only [hw] using hroot)

theorem checked_left_suffix_w62_width_ge_eight
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (w : Nat) (hroot : rowFn rows 0=P++[w,6,2]) :
    8≤(rowFn rows 0).length :=
  returning_left_suffix_w62_width_ge_eight (rowFn rows)
    (returning_left_of_checked 0 rows h) P w hroot

#print axioms returning_left_root_eight_width_ge_eight
#print axioms checked_left_root_eight_width_ge_eight
#print axioms returning_left_suffix_w62_width_ge_eight
#print axioms checked_left_suffix_w62_width_ge_eight
end UniformCapLeftTailDynamics
