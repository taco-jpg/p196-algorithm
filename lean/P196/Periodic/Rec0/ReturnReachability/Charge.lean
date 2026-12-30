import P196.Periodic.Rec0.ReturnReachability.Admissibility
import P196.DigitCarry.Charges.FoldedWordsMod11.Words
import P196.Boundaries.PeriodicCaps.RootedAllPhaseMod11.Core
import P196.Dynamics.RepunitQuotients.Predecessors.DecimalBridge

/-! The existing six-step ordinary divisibility law and word charge algebra,
specialized to actual complete rec0 returns. Odd and even centre lengths
must remain distinct. No shield, centre symmetry or cap-family premise is
used for the odd-centre filter. No returning centre is supplied. -/
namespace P8ReturnReachability

open Agent120.Neutral Agent2Exterior LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem template_odd_charge
    (q : Nat) (C : List Nat) (hodd : C.length % 2 = 1) :
    alternatingSum (template 0 q C) =
      48 - 88 * (q : Int) - alternatingSum C := by
  have hB : alternatingSum (cap (0 : Fin 8)) = 24 := by
    decide +kernel
  have hW : alternatingSum (tile (0 : Fin 8)) = 44 := by
    decide +kernel
  have hBsign : paritySign (cap (0 : Fin 8)).length = -1 := by
    decide +kernel
  have hR :
      alternatingSum (rp (tile (0 : Fin 8)) q) =
        (q : Int) * 44 := by
    simpa only [PaperMod11.copies, hW] using
      PaperMod11.alternating_copies_even
        (tile (0 : Fin 8)) (by decide +kernel) q
  have hhalf :
      alternatingSum (cap 0 ++ rp (tile 0) q) =
        24 - 44 * (q : Int) := by
    rw [alternatingSum_append, hB, hBsign, hR]
    omega
  have hsign :
      paritySign (cap 0 ++ rp (tile 0) q).length = -1 := by
    rw [PaperMod11.paritySign_mod]
    have ho :
        (cap 0 ++ rp (tile 0) q).length % 2 ≠ 0 := by
      simp only [
        List.length_append, length_rp,
        (phase_bounds (0 : Fin 8)).1,
        (phase_bounds (0 : Fin 8)).2.1
      ]
      omega
    exact if_neg ho
  have hframe :
      template 0 q C =
        PaperMod11.folded (cap 0 ++ rp (tile 0) q) C := by
    simp only [
      template, PaperMod11.folded, List.reverse_append,
      reverse_rp, List.append_assoc
    ]
  rw [hframe, PaperMod11.folded_odd _ _ hodd, hhalf, hsign]
  omega

theorem raw_return_target_mod11
    (T q e : Nat) (C : List Nat) (hT : 6 ≤ T)
    (hret :
      wordIter T (template 0 q C) = template 0 (q + e) C) :
    val 10 (template 0 (q + e) C) % 11 = 0 := by
  have hC := raw_return_centre_bounded T q e C (by omega) hret
  have hp := template_positive 0 q C hC
  have hz :=
    AstraModular.orbit_mod11_eq_zero_of_six_le
      (val 10 (template 0 q C)) T hp hT
  rw [
    PaperX07Predecessors.decimal_orbit_eq,
    P8UniversalPump.orbit_wordIter, hret
  ] at hz
  exact hz

theorem raw_return_odd_centre_mod11
    (T q e : Nat) (C : List Nat)
    (hT : 6 ≤ T) (hodd : C.length % 2 = 1)
    (hret :
      wordIter T (template 0 q C) = template 0 (q + e) C) :
    alternatingSum C % 11 = 4 := by
  have hz := raw_return_target_mod11 T q e C hT hret
  have hzi :
      (val 10 (template 0 (q + e) C) : Int) % 11 = 0 := by
    omega
  rw [
    RootedAllPhaseMod11.value_alternating_mod11,
    template_odd_charge (q + e) C hodd
  ] at hzi
  omega

#print axioms template_odd_charge
#print axioms raw_return_target_mod11
#print axioms raw_return_odd_centre_mod11
end P8ReturnReachability
