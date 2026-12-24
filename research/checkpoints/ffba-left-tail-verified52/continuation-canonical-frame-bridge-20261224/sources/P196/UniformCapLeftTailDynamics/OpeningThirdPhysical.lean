import P196.UniformCapLeftTailDynamics.OpeningThirdRootPair
import P196.UniformCapLeftTailDynamics.OpeningThirdCollapsePhysical

/-! The actual root suffix [6,6,2] determines the next triple [6,12,8].

Resource split of the reconstructed d84e3850 source after a compiler process
ended with signal 9 and no diagnostic. Mathematical statements and proof
bodies are unchanged; former private helpers use OpeningThirdInternal so
separate modules can reuse them. This split still requires Lean compilation
and official replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open OpeningThirdInternal

theorem returning_left_root662_opens6128 (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P0 : List Nat)
    (hs0 : Q 0=P0++[6,6,2]) :
    ∃ R, Q 1=R++[6,12,8] := by
  have hp := returning_root662_next_pair Q h P0 hs0
  have hwidth : 3≤(Q 0).length := by
    rw [hs0]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw1 : 3≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have hsplit := opening_split_three (Q 1) hw1
  have hrow : Q 1=prefix3 (Q 1)++[tail2 (Q 1),12,8] := by
    simpa only [hp.1,hp.2] using hsplit
  have hq := returning_left_opening_third_six
    Q h P0 (prefix3 (Q 1)) (tail2 (Q 1)) hs0 hrow
  exact ⟨prefix3 (Q 1),by simpa only [hq] using hrow⟩

theorem checked_left_root662_opens6128 (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (P0 : List Nat)
    (hs0 : rowFn rows 0=P0++[6,6,2]) :
    ∃ R, rowFn rows 1=R++[6,12,8] := by
  exact returning_left_root662_opens6128 (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hs0

#print axioms returning_root662_next_pair
#print axioms returning_phase1_triple
#print axioms returning_left_opening_third_six
#print axioms returning_left_root662_opens6128
#print axioms checked_left_root662_opens6128
end UniformCapLeftTailDynamics
