import P196.UniformCapLeftTailDynamics.ClosingPair62Reuse
import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.RootFifteenWidths

/-! Necessary closing data for the root-third-fifteen branch.
The real fourth root cell is positive. Source width at least five is
derived from the existing head/charge boundary before the actual
four-tail projection is used. The shared prefix exits are not free bits. -/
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

private theorem closing_fifteen_data (w z x k v : Nat)
    (hp : TwoTailStep false true 10 z x w k 6 2)
    (ht : 15=(z+(w+k)/10)%10+(z+(x+1)/10)%10)
    (hv : v=(w+k)%10+(w+(z+(x+1)/10)/10)%10) :
    x=12 ∧ z=17 ∧ (w+k)/10=0 ∧ 1≤v := by
  have hpair := closing_pair62_actual w z x k hp
  have hbnds := hp
  dsimp only [TwoTailStep] at hbnds
  rcases hbnds with ⟨_,hz,_,hw,hk,_,_,_,_,_⟩
  let a := (w+k)/10
  have ha : a≤1 := by dsimp only [a]; omega
  rw [hpair.1] at ht hv
  change 15=(z+a)%10+(z+1)%10 at ht
  have hzdata : z=17 ∧ a=0 :=
    nonnine_cell_unique z 17 1 a 0
      hz (by decide) (by decide) ha (by decide)
      (by change (z+a)/10=1; exact hpair.2)
      (by omega) (by omega)
  rw [hzdata.1] at hv
  change v=(w+k)%10+(w+1)%10 at hv
  have ha0 : (w+k)/10=0 := hzdata.2
  have hsum : w+k<10 := by omega
  rw [Nat.mod_eq_of_lt hsum] at hv
  have hvpos : 1≤v := by
    by_cases hw9 : w=9
    · have hk0 : k=0 := by omega
      rw [hw9,hk0] at hv
      omega
    · have hsmall : w+1<10 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hv
      omega
  exact ⟨hpair.1,hzdata.1,ha0,hvpos⟩

/-- An actual root ending[15,6,2] has a positive fourth coefficient.
The same closing source ends in second17,last12, with actual third
outlet zero. Width-three and width-four boundaries are discharged by
the previously stated physical head/charge theorem before extraction. -/
theorem returning_left_root_fifteen_closing_data
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[15,6,2]) :
    tail0 (Q 227)=12 ∧ tail1 (Q 227)=17 ∧
      (tail2 (Q 227)+exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)/10=0 ∧
      1≤tail3 (Q 0) := by
  have hwidth := returning_left_root_fifteen_width_five Q h P0 hroot
  have hw227 : 5≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    exact hwidth
  have ht0 := opening_append_tails P0 15 6 2
  have hw0 : tail2 (Q 0)=15 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hf := returning_four_tail 0 Q h hwidth 227 (by decide)
  change FourTailStep false true 10
    (tail4 (Q 227)) (tail3 (Q 227)) (tail2 (Q 227))
    (tail1 (Q 227)) (tail0 (Q 227))
    (exitCarry (prefix5 (Q 227)) (tableFrame 75).lowIn)
    (tail3 (Q 0)) (tail2 (Q 0)) (tail1 (Q 0)) (tail0 (Q 0)) at hf
  rw [hw0,hz0,hx0] at hf
  dsimp only [FourTailStep] at hf
  rcases hf with ⟨_,_,_,ht,hv⟩
  rw [←prefix4_exit (Q 227) hw227 (tableFrame 75).lowIn] at ht hv
  dsimp only [ThreeTailStep] at ht
  rcases ht with ⟨_,_,_,hp,hthird⟩
  rw [←prefix3_exit (Q 227) (by omega) (tableFrame 75).lowIn] at hp hthird hv
  change 15=
    (tail1 (Q 227)+(tail2 (Q 227)+
      exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)/10)%10+
    (tail1 (Q 227)+(tail0 (Q 227)+1)/10)%10 at hthird
  change tail3 (Q 0)=
    (tail2 (Q 227)+exitCarry (prefix3 (Q 227)) (tableFrame 75).lowIn)%10+
    (tail2 (Q 227)+(tail1 (Q 227)+(tail0 (Q 227)+1)/10)/10)%10 at hv
  exact closing_fifteen_data _ _ _ _ _ hp hthird hv

#print axioms returning_left_root_fifteen_closing_data
end UniformCapLeftTailDynamics
