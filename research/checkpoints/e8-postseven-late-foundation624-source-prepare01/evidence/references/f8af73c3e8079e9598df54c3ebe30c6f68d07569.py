import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkLeftBoundaryCropClock

/-!
SOURCE ONLY, UNCOMPILED.
One SAME positive304*k return cannot have the phase-eight first four
cap coefficients seven, eight, eighteen, eighteen. Width at least
four permits precisely the current-cell indices through eleven and
their successor scans through twelve. The later phase-thirteen pair
seven/seven contradicts the accepted crop profile's actual reverse
carry. No supplied interval is created and no abstract graph path is
identified with an actual returning history.
-/
namespace NeutralNineCap.EightBulkSevenEightPrefixExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSevenEightPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingSevenEightWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingSevenEightFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))

macro "existingSevenEightHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingSevenEightLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingSevenEightHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private structure PrefixTrace (A L H : Nat → Nat → Nat) : Prop where
  high_bits : ∀ u j, H u j≤1
  low : ∀ u j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10
  high : ∀ u j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10
  step : ∀ u, 8≤u → u≤12 → ∀ j, 8≤j → j≤11 →
    A (u+1) j=if u%2=0 then
      (A u j+L u j)%10+(A u (j-1)+H u j)%10
    else (A u j+L u j)%10+(A u j+H u (j+1))%10
  left_low : L 8 8=0 ∧ L 9 8=1 ∧ L 10 8=0 ∧ L 11 8=1 ∧ L 12 8=0
  even_bulk : A 8 7=0 ∧ A 10 7=0 ∧ A 12 7=0

private theorem actual_prefix_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    PrefixTrace
      (fun u j => cell (fullRow k R u) j)
      (fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)
      (fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j) := by
  have length (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have bulk := (existingSevenEightPorts u).1
    have cap := existingSevenEightWidth k R hk h u
    simp only [fullRow,List.length_append,bulk,cap]
  refine { high_bits := ?_, low := ?_, high := ?_, step := ?_, left_low := ?_, even_bulk := ?_ }
  · intro u j
    exact existingSevenEightHighBound (fullRow k R u)
      (existingLocalColumnEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingSevenEightFrameHigh u)
  · intro u j _hj0 hj1
    exact existingSevenEightLowSucc (fullRow k R u)
      (rightFrameAt u).lowIn j (by rw [length]; omega)
  · intro u j _hj0 hj1
    exact existingSevenEightHighSucc (fullRow k R u)
      (rightFrameAt u).highIn j (by rw [length]; omega)
  · intro u hu0 hu1 j hj0 hj1
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      have clocks : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 := by omega
      rcases clocks with rfl | rfl | rfl | rfl | rfl <;> rfl
    have edge := right_cap_interior_step u j
      (fullRow k R u) (fullRow k R (u+1))
      (existingLocalColumnEdge k R hk h u)
      (by omega) (by rw [length]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,length]; omega)
    simpa only [cell,crop,Nat.sub_zero] using edge
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩


private theorem phase_eight_prefix
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=7) (b : A 8 9=8) (c : A 8 10=18) (d : A 8 11=18) :
    A 9 8=7 ∧ A 9 9=15 ∧ A 9 10=17 ∧ A 9 11=18 := by
  have l8 : L 8 8=0 := tr.left_low.1
  have l9 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    have bit := tr.high_bits 8 12
    rw [d] at eqn
    omega
  have h10 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_⟩
  · have eqn := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
    change A 9 8=(A 8 8+L 8 8)%10+(A 8 7+H 8 8)%10 at eqn
    rw [a,l8,tr.even_bulk.1,h8] at eqn
    exact eqn
  · have eqn := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
    change A 9 9=(A 8 9+L 8 9)%10+(A 8 8+H 8 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  · have eqn := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
    change A 9 10=(A 8 10+L 8 10)%10+(A 8 9+H 8 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  · have eqn := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
    change A 9 11=(A 8 11+L 8 11)%10+(A 8 10+H 8 11)%10 at eqn
    rw [d,l11,c,h11] at eqn
    exact eqn

private theorem phase_nine_prefix
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 9 8=7) (b : A 9 9=15) (c : A 9 10=17) (d : A 9 11=18) :
    A 10 8=16 ∧ A 10 9=11 ∧ A 10 10=16 ∧
      17≤A 10 11 ∧ A 10 11≤18 := by
  have l8 : L 9 8=1 := tr.left_low.2.1
  have l9 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 9 10=1 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    have bit := tr.high_bits 9 12
    rw [d] at eqn
    omega
  have h10 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 9 9=1 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_⟩
  · have eqn := tr.step 9 (by decide) (by decide) 8 (by decide) (by decide)
    change A 10 8=(A 9 8+L 9 8)%10+(A 9 8+H 9 9)%10 at eqn
    rw [a,l8,h9] at eqn
    exact eqn
  · have eqn := tr.step 9 (by decide) (by decide) 9 (by decide) (by decide)
    change A 10 9=(A 9 9+L 9 9)%10+(A 9 9+H 9 10)%10 at eqn
    rw [b,l9,h10] at eqn
    exact eqn
  · have eqn := tr.step 9 (by decide) (by decide) 10 (by decide) (by decide)
    change A 10 10=(A 9 10+L 9 10)%10+(A 9 10+H 9 11)%10 at eqn
    rw [c,l10,h11] at eqn
    exact eqn
  · have eqn := tr.step 9 (by decide) (by decide) 11 (by decide) (by decide)
    change A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 12)%10 at eqn
    have bit := tr.high_bits 9 12
    rw [d,l11] at eqn
    constructor <;> omega

private theorem phase_ten_prefix
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 10 8=16) (b : A 10 9=11) (c : A 10 10=16)
    (d0 : 17≤A 10 11) (d1 : A 10 11≤18) :
    A 11 8=7 ∧ A 11 9=9 ∧ A 11 10=9 ∧
      15≤A 11 11 ∧ A 11 11≤16 := by
  have l8 : L 10 8=0 := tr.left_low.2.2.1
  have l9 : L 10 9=1 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 10 11=1 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    have bit := tr.high_bits 10 12
    omega
  have h10 : H 10 10=1 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 10 8=1 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_⟩
  · have eqn := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
    change A 11 8=(A 10 8+L 10 8)%10+(A 10 7+H 10 8)%10 at eqn
    rw [a,l8,tr.even_bulk.2.1,h8] at eqn
    exact eqn
  · have eqn := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
    change A 11 9=(A 10 9+L 10 9)%10+(A 10 8+H 10 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  · have eqn := tr.step 10 (by decide) (by decide) 10 (by decide) (by decide)
    change A 11 10=(A 10 10+L 10 10)%10+(A 10 9+H 10 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  · have eqn := tr.step 10 (by decide) (by decide) 11 (by decide) (by decide)
    change A 11 11=(A 10 11+L 10 11)%10+(A 10 10+H 10 11)%10 at eqn
    rw [l11,c,h11] at eqn
    constructor <;> omega

private theorem phase_eleven_prefix
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 11 8=7) (b : A 11 9=9) (c : A 11 10=9)
    (d0 : 15≤A 11 11) (d1 : A 11 11≤16) :
    A 12 8=16 ∧ A 12 9=9 ∧ A 12 10=9 ∧
      10≤A 12 11 ∧ A 12 11≤13 := by
  have l8 : L 11 8=1 := tr.left_low.2.2.2.1
  have l9 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 11 10=0 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 11 11=0 := by
    have eqn := tr.low 11 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 11 11=1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    have bit := tr.high_bits 11 12
    omega
  have h10 : H 11 10=1 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 11 9=1 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_⟩
  · have eqn := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
    change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eqn
    rw [a,l8,h9] at eqn
    exact eqn
  · have eqn := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
    change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eqn
    rw [b,l9,h10] at eqn
    exact eqn
  · have eqn := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
    change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eqn
    rw [c,l10,h11] at eqn
    exact eqn
  · have eqn := tr.step 11 (by decide) (by decide) 11 (by decide) (by decide)
    change A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 12)%10 at eqn
    have bit := tr.high_bits 11 12
    rw [l11] at eqn
    constructor <;> omega

private theorem phase_twelve_prefix
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 12 8=16) (b : A 12 9=9) (c : A 12 10=9)
    (d0 : 10≤A 12 11) (d1 : A 12 11≤13) :
    A 13 8=7 ∧ A 13 9=7 ∧ H 13 9=0 := by
  have l8 : L 12 8=0 := tr.left_low.2.2.2.2
  have l9 : L 12 9=1 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have h11 : H 12 11=1 := by
    have eqn := tr.high 12 11 (by decide) (by decide)
    change H 12 11=(A 12 11+H 12 12)/10 at eqn
    have bit := tr.high_bits 12 12
    omega
  have h10 : H 12 10=1 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 12 9=1 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 12 8=1 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  have first : A 13 8=7 := by
    have eqn := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
    change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eqn
    rw [a,l8,tr.even_bulk.2.2,h8] at eqn
    exact eqn
  have second : A 13 9=7 := by
    have eqn := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
    change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  have reverse_zero : H 13 9=0 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    change H 13 9=(A 13 9+H 13 10)/10 at eqn
    have bit := tr.high_bits 13 10
    rw [second] at eqn
    omega
  exact ⟨first,second,reverse_zero⟩

/-- Both supplied eighteen cells are retained. The contradiction uses
the reverse scan of the SAME actual phase-thirteen complete row. -/
theorem returning_phase_eight_seven_eight_eighteen_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hseven : cell (fullRow k R 8) 8=7)
    (height : cell (fullRow k R 8) 9=8)
    (hfirst : cell (fullRow k R 8) 10=18)
    (hsecond : cell (fullRow k R 8) 11=18) : False := by
  have tr := actual_prefix_trace k R hk h hw
  have row9 := phase_eight_prefix _ _ _ tr hseven height hfirst hsecond
  have row10 := phase_nine_prefix _ _ _ tr
    row9.1 row9.2.1 row9.2.2.1 row9.2.2.2
  have row11 := phase_ten_prefix _ _ _ tr
    row10.1 row10.2.1 row10.2.2.1 row10.2.2.2.1 row10.2.2.2.2
  have row12 := phase_eleven_prefix _ _ _ tr
    row11.1 row11.2.1 row11.2.2.1 row11.2.2.2.1 row11.2.2.2.2
  have row13 := phase_twelve_prefix _ _ _ tr
    row12.1 row12.2.1 row12.2.2.1 row12.2.2.2.1 row12.2.2.2.2
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  rcases crop.2.2.2.1 with three | seven
  · have first := row13.1
    omega
  · have reverse_zero := row13.2.2
    omega

#print axioms returning_phase_eight_seven_eight_eighteen_pair_impossible
end NeutralNineCap.EightBulkSevenEightPrefixExclusion
