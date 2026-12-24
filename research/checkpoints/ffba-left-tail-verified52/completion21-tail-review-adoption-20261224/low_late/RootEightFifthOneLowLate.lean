import P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixCarry
import P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixMoving
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate

/-! Same-family late restriction for the remaining fifth-one low arm.
The actual moving prefix supplies the inlet; the accepted phase-nine
relation removes its zero value without a replacement return premise. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal RootEightPhaseFourSixArithmetic
open FifthOneLowPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The same actual phase-eight fourth cannot be four in this suffix.
Its preceding carry is not identified with the phase-nine inlet. -/
theorem returning_phase8_four_five_zero_late
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (d : Nat) (hd : d≤1)
    (hv8 : tail3 (Q 8)=4+d) (hw8 : tail2 (Q 8)=0)
    (hz8 : tail1 (Q 8)=4) (hx8 : tail0 (Q 8)=8) :
    d=1 ∧ tail2 (Q 9)=5 ∧ tail1 (Q 9)=4 ∧ tail0 (Q 9)=12 ∧
      thirdInlet Q 9=0 ∧ thirdOutlet Q 9=0 ∧ thirdOutlet Q 10=1 := by
  have h8 := phase8_values Q h hw hx8
  have hk8 := h8.inlet_bound
  have ha8 : thirdOutlet Q 8=0 := by
    dsimp only [thirdOutlet]
    rw [hw8]
    exact Nat.div_eq_of_lt (by omega)
  have hb8 : secondOutlet Q 8=0 := by
    simp [secondOutlet,hz8,ha8]
  have hz9 := h8.next_second
  rw [hz8,ha8,hw8] at hz9
  change tail1 (Q 9)=4 at hz9
  have hx9 := h8.next_last
  rw [hz8,hb8] at hx9
  change tail0 (Q 9)=12 at hx9
  have hs8 := returning_three_tail 0 Q h hw 8 (by decide)
  change ThreeTailStep true false 8 (tail3 (Q 8)) (tail2 (Q 8))
    (tail1 (Q 8)) (tail0 (Q 8)) (fourthInlet Q 8)
    (tail2 (Q 9)) (tail1 (Q 9)) (tail0 (Q 9)) at hs8
  rw [hv8,hw8,hz8,hx8] at hs8
  dsimp only [ThreeTailStep] at hs8
  rcases hs8 with ⟨_,hb,_,_,hw9⟩
  change tail2 (Q 9)=(0+(4+d+fourthInlet Q 8)/10)%10+(4+d+0)%10 at hw9
  rw [Nat.zero_add,Nat.add_zero] at hw9
  have hquot : (4+d+fourthInlet Q 8)/10=0 := by omega
  have hrem : (4+d)%10=4+d := Nat.mod_eq_of_lt (by omega)
  rw [hquot,hrem] at hw9
  simp only [Nat.reduceMod,Nat.zero_add] at hw9
  change tail2 (Q 9)=4+d at hw9
  have hl := returning_phase9_small_second_pair Q h hw
    (by rw [hz9]; decide) (by rw [hz9]; decide) hx9
  have hp := hl.2.2.2
  simp only [LatePair] at hp
  have hd1 : d=1 := by omega
  have hw95 : tail2 (Q 9)=5 := by omega
  have hk90 : thirdInlet Q 9=0 := by omega
  exact ⟨hd1,hw95,hz9,hx9,hk90,hl.2.1,hl.2.2.1⟩

namespace FifthOneLowPrefix

def LowLateTrace (Q : Nat → List Nat) : Prop :=
  ∃ L : List Nat,
    prefix3 (Q 7)=8::L ∧ bounded L ∧
    exitCarry L 0=1 ∧ exitCarry L.reverse 0=1 ∧
    Q 7=(8::L)++[2,0,2] ∧
    Q 8=aligned L 0 0++[5,0,4,8] ∧
    tail2 (Q 9)=5 ∧ tail1 (Q 9)=4 ∧ tail0 (Q 9)=12 ∧
    thirdInlet Q 9=0 ∧ thirdOutlet Q 9=0 ∧ thirdOutlet Q 10=1

end FifthOneLowPrefix

theorem returning_left_root_eight_fifth_one_low_late
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (p : Nat)
    (hroot : Q 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (Q 4)=5) :
    (p=2 ∨ p=11) ∧ LowCarryOneTrace Q ∧ LowLateTrace Q := by
  obtain ⟨hp,_,_,hc⟩ :=
    returning_left_root_eight_fifth_one_low_carry_one Q h P p hroot hlow4
  have hc' := hc
  dsimp only [LowCarryOneTrace] at hc'
  rcases hc' with ⟨hc1,_,hb0,_,_⟩
  obtain ⟨_,_,_,hm⟩ :=
    returning_left_root_eight_fifth_one_low_moving_prefix Q h P p hroot hlow4
  dsimp only [LowMovingTrace] at hm
  rcases hm with ⟨L,hpref6,hpref7,hT,hL,_,hrow7,hrev,hrow8⟩
  have haT : exitCarry (aligned (phaseFourPrefix (prefix5 (Q 4))) 1 1) 0≤1 :=
    exit_bound _ 0 (by decide) hT
  have hz :
      (9+2*exitCarry (prefix5 (Q 4)) 0+
        exitCarry (phaseFourPrefix (prefix5 (Q 4))) 1+
        exitCarry (aligned (phaseFourPrefix (prefix5 (Q 4))) 1 1) 0)/10+
      (9+2*exitCarry (prefix5 (Q 4)) 0+
        exitCarry (phaseFourPrefix (prefix5 (Q 4))) 1)%10=2 := by
    rw [hc1,hb0]
    omega
  rw [hz] at hrow7 hrev hrow8
  change exitCarry L.reverse 0=1 at hrev
  change Q 8=aligned L 0 0++
    [(2+exitCarry L 0)%10+2,(2+exitCarry L 0)/10,4,8] at hrow8
  have hd : exitCarry L 0≤1 := exit_bound L 0 (by decide) hL
  have hquot : (2+exitCarry L 0)/10=0 := by omega
  have hrem : (2+exitCarry L 0)%10=2+exitCarry L 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hrow8' : Q 8=aligned L 0 0++[4+exitCarry L 0,0,4,8] := by
    have hrow8reduced := hrow8
    rw [hquot,hrem] at hrow8reduced
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hrow8reduced
  have htails : prefix3 (Q 8)=aligned L 0 0++[4+exitCarry L 0] ∧
      tail2 (Q 8)=0 ∧ tail1 (Q 8)=4 ∧ tail0 (Q 8)=8 := by
    have hcat : Q 8=(aligned L 0 0++[4+exitCarry L 0])++[0,4,8] :=
      hrow8'.trans (List.append_assoc (aligned L 0 0) [4+exitCarry L 0] [0,4,8]).symm
    rw [hcat]
    exact opening_append_tails (aligned L 0 0++[4+exitCarry L 0]) 0 4 8
  have hv8 : tail3 (Q 8)=4+exitCarry L 0 := by
    dsimp only [tail3]
    rw [htails.1,List.getLastD_concat]
  have hw : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨hd1,hw9,hz9,hx9,hk9,ha9,ha10⟩ :=
    returning_phase8_four_five_zero_late Q h hw (exitCarry L 0) hd
      hv8 htails.2.1 htails.2.2.1 htails.2.2.2
  rw [hd1] at hrow8'
  refine ⟨hp,hc,?_⟩
  dsimp only [LowLateTrace]
  exact ⟨L,hpref7,hL,hd1,hrev,hrow7,hrow8',hw9,hz9,hx9,hk9,ha9,ha10⟩

theorem checked_left_root_eight_fifth_one_low_late
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (p : Nat)
    (hroot : rowFn rows 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (rowFn rows 4)=5) :
    (p=2 ∨ p=11) ∧ LowCarryOneTrace (rowFn rows) ∧ LowLateTrace (rowFn rows) :=
  returning_left_root_eight_fifth_one_low_late (rowFn rows)
    (returning_left_of_checked 0 rows h) P p hroot hlow4

#print axioms returning_phase8_four_five_zero_late
#print axioms returning_left_root_eight_fifth_one_low_late
#print axioms checked_left_root_eight_fifth_one_low_late
end UniformCapLeftTailDynamics
