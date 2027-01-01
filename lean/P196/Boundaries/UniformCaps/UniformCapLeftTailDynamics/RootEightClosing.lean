import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingArithmetic
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ClosingPair62Reuse
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightSmallWidths

/-! Actual closing data for root-third-eight.
The existing opening constraint supplies the actual root fourth cell0.
The true227-to0 edge then has source suffix[9,13,12] with its computed
prefix inlet1. No cap existence or complete root-eight exclusion follows.
This source and its pending dependencies still require their own gates. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- All four conclusions refer to the SAME actual closing source word.
The width boundary is discharged before taking its real fourth output. -/
theorem returning_left_root_eight_closing_data
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail0 (Q 227)=12 ∧ tail1 (Q 227)=13 ∧ tail2 (Q 227)=9 ∧
      exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn=1 := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨P,_,_,hQ0,_⟩ := hshape.2
  have hw227 : 5≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    exact hwidth
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hv0 : tail3 (Q 0)=0 := by
    rw [hQ0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have hf := returning_four_tail 0 Q h hwidth 227 (by decide)
  change FourTailStep false true 10
    (tail4 (Q 227)) (tail3 (Q 227)) (tail2 (Q 227))
    (tail1 (Q 227)) (tail0 (Q 227))
    (exitCarry (prefix5 (Q 227)) (tableFrame 75).lowIn)
    (tail3 (Q 0)) (tail2 (Q 0)) (tail1 (Q 0)) (tail0 (Q 0)) at hf
  rw [hv0,hw0,hz0,hx0] at hf
  dsimp only [FourTailStep] at hf
  rcases hf with ⟨_,_,_,ht,hv⟩
  rw [←prefix4_exit (Q 227) hw227 (tableFrame 75).lowIn] at ht hv
  dsimp only [ThreeTailStep] at ht
  rcases ht with ⟨_,_,_,hp,hthird⟩
  rw [←prefix3_exit (Q 227) (by omega) (tableFrame 75).lowIn] at hp hthird hv
  have hpair := closing_pair62_actual
    (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227))
    (exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn) hp
  have hbnds := hp
  dsimp only [TwoTailStep] at hbnds
  rcases hbnds with ⟨_,hzB,_,hwB,hkB,_,_,_,_,_⟩
  change 8=
    (tail1 (Q 227)+(tail2 (Q 227)+
      exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)/10)%10+
    (tail1 (Q 227)+(tail0 (Q 227)+1)/10)%10 at hthird
  change 0=
    (tail2 (Q 227)+exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)%10+
    (tail2 (Q 227)+(tail1 (Q 227)+(tail0 (Q 227)+1)/10)/10)%10 at hv
  rw [hpair.1] at hthird hv
  change 8=
    (tail1 (Q 227)+(tail2 (Q 227)+
      exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)/10)%10+
    (tail1 (Q 227)+1)%10 at hthird
  change 0=
    (tail2 (Q 227)+exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)%10+
    (tail2 (Q 227)+(tail1 (Q 227)+1)/10)%10 at hv
  have hs := RootEightClosing.closing_suffix_values
    (tail2 (Q 227)) (tail1 (Q 227))
    (exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)
    hwB hzB hkB hpair.2 hthird hv
  exact ⟨hpair.1,hs.2.1,hs.1,hs.2.2⟩

/-- Retain the computed inlet on the full actual prefix of Q227. -/
theorem returning_left_root_eight_closing_suffix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    ∃ P, Q 227=P++[9,13,12] ∧
      exitCarry P (tableFrame 75).lowIn=1 := by
  have hd := returning_left_root_eight_closing_data Q h P0 hroot
  have hw0 := (returning_left_root_eight_shape Q h P0 hroot).1
  have hw227 : 3≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    omega
  have hs := opening_split_three (Q 227) hw227
  rw [hd.1,hd.2.1,hd.2.2.1] at hs
  exact ⟨prefix3 (Q 227),hs,hd.2.2.2⟩

#print axioms returning_left_root_eight_closing_data
#print axioms returning_left_root_eight_closing_suffix
end UniformCapLeftTailDynamics
