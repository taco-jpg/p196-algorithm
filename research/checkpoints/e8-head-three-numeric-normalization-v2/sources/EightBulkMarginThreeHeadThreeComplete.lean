import P196.NeutralNineCap.EightBulkMarginThreeHeadThree
import P196.NeutralNineCap.EightBulkPhaseElevenSevenPairProfile
import P196.NeutralNineCap.EightBulkPhaseSixTenUnitFiberExclusion

/-!
SOURCE ONLY, UNCOMPILED.
The odd-length margin-three head-three exclusion is reused unchanged.
For even length, the same phase-eight through phase-eleven rows force
the preceding phase-seven coefficient to be two. The residue-four arm
reuses the earlier late-clock exclusion. In the residue-one arm, two
actual phase-seven outputs equal to two force a phase-six unit fiber,
which the same earlier clocks exclude.
No separate residue witnesses are identified, and no interval is supplied.
-/
namespace NeutralNineCap.EightBulkMarginThreeHeadThreeComplete

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
open NeutralNineCap.EightBulkMarginThreeSeamPorts
open NeutralNineCap.EightBulkMarginThreeHeadThree
open NeutralNineCap.EightBulkThreeFourLatePrefixExclusion
open NeutralNineCap.EightBulkPhaseElevenSevenPairProfile
open NeutralNineCap.EightBulkPhaseSixTenUnitFiberExclusion
open NeutralNineCap.EightBulkRightAnchoredMarginTwoSeamExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem even_second_four
    (d x b c h q B C t r Y g V : Nat)
    (hd : d=1 ∨ d=4) (hx : 1≤x) (limit : d+x≤9)
    (eb : b=2*x) (ec : c=2*(d+x-1))
    (eh : h=(c+1)/10) (eq : q=(b+h)/10)
    (eB : B=b%10+3+q)
    (eC : C=(c+b/10)%10+(b+h)%10)
    (ht : t≤1) (hr : r≤1) (er : r=(C+t)/10)
    (eY : Y=2*B+r) (hY : Y≤18) (hg : g≤1)
    (eV : V=Y%10+7+(Y+g)/10) (hV : V=12 ∨ V=17) : x=2 := by
  have xb : x≤8 := by rcases hd with one | four <;> omega
  have bb : 2≤b ∧ b≤16 := by omega
  have cb : c≤16 := by omega
  have hbit : h≤1 := by omega
  have qbit : q≤1 := by omega
  have Bmin : 3≤B := by omega
  have Ymin : 6≤Y := by omega
  have fiber : Y=9 ∨ Y=14 := by
    by_cases small : Y≤8
    · have quotient : (Y+g)/10=0 := by omega
      have remainder : Y%10=Y := Nat.mod_eq_of_lt (by omega)
      rw [quotient,remainder] at eV
      rcases hV with twelve | seventeen <;> omega
    · by_cases nine : Y=9
      · exact Or.inl nine
      · have quotient : (Y+g)/10=1 := by omega
        rw [quotient] at eV
        rcases hV with twelve | seventeen <;> omega
  rcases fiber with nine | fourteen
  · have br : B=4 ∧ r=1 := by omega
    have bten : b=10 := by
      by_cases small : b<10
      · have bsmall : b≤8 := by omega
        have quotient : q=0 := by omega
        rw [quotient,Nat.mod_eq_of_lt small] at eB
        omega
      · have quotient : q=1 := by omega
        rw [quotient] at eB
        omega
    have cvalues : c=10 ∨ c=16 := by
      rcases hd with one | four <;> omega
    have Csmall : C≤8 := by
      rcases cvalues with ten | sixteen <;> omega
    omega
  · have br : B=7 ∧ r=0 := by omega
    have bfour : b=4 := by
      by_cases small : b<10
      · have bsmall : b≤8 := by omega
        have quotient : q=0 := by omega
        rw [quotient,Nat.mod_eq_of_lt small] at eB
        omega
      · have quotient : q=1 := by omega
        rw [quotient] at eB
        omega
    omega

private theorem actual_even_prefix_second_four
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (d x : Nat) (hd : d=1 ∨ d=4) (hx : 1≤x) (limit : d+x≤9)
    (ha : cell (fullRow k R 8) 8=3)
    (hb : cell (fullRow k R 8) 9=2*x)
    (hc : cell (fullRow k R 8) 10=2*(d+x-1))
    (hd18 : cell (fullRow k R 8) 11=18) : x=2 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingElevenSevenTrace A L H :=
    existingElevenSevenActualTrace k R hk h hw
  change A 8 8=3 at ha
  change A 8 9=2*x at hb
  change A 8 10=2*(d+x-1) at hc
  change A 8 11=18 at hd18
  have l88 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have l89 : L 8 9=0 := by
    have step := tr.low 8 8 (by decide) (by decide)
    rw [ha,l88] at step
    exact step
  have l810 : L 8 10=A 8 9/10 := by
    have step := tr.low 8 9 (by decide) (by decide)
    rw [l89,Nat.add_zero] at step
    exact step
  have h811 : H 8 11=1 := by
    have step := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at step
    have bit := tr.high_bits 8 12
    omega
  have h810 : H 8 10=(A 8 10+1)/10 := by
    have step := tr.high 8 10 (by decide) (by decide)
    rw [h811] at step
    exact step
  have h89 : H 8 9=(A 8 9+H 8 10)/10 :=
    tr.high 8 9 (by decide) (by decide)
  have h88 : H 8 8=0 := by
    have step := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at step
    have bit := tr.high_bits 8 9
    omega
  have first9 : A 9 8=3 := by
    have bulk := tr.even_bulk 8 (by omega)
    have edge := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
    change A 9 8=(A 8 8+L 8 8)%10+(A 8 7+H 8 8)%10 at edge
    rw [ha,l88,bulk,h88] at edge
    exact edge
  have second9 : A 9 9=A 8 9%10+3+H 8 9 := by
    have edge := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
    change A 9 9=(A 8 9+L 8 9)%10+(A 8 8+H 8 9)%10 at edge
    have bit := tr.high_bits 8 9
    rw [l89,ha,Nat.add_zero,
      Nat.mod_eq_of_lt (show 3+H 8 9<10 by omega)] at edge
    omega
  have third9 : A 9 10=(A 8 10+A 8 9/10)%10+(A 8 9+H 8 10)%10 := by
    have edge := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
    change A 9 10=(A 8 10+L 8 10)%10+(A 8 9+H 8 10)%10 at edge
    rw [l810] at edge
    exact edge
  have crop := returning_phase_eight_first_cap_range k R hk h (by omega)
  have port9 : H 9 9=0 := by
    rcases crop.2 with low | high
    · exact low.2
    · omega
  have small9 : A 9 9+H 9 10<10 := by
    have step := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at step
    omega
  have l98 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have l99 : L 9 9=0 := by
    have step := tr.low 9 8 (by decide) (by decide)
    rw [first9,l98] at step
    exact step
  have first10 : A 10 8=7 := by
    have edge := tr.step 9 (by decide) (by decide) 8 (by decide) (by decide)
    change A 10 8=(A 9 8+L 9 8)%10+(A 9 8+H 9 9)%10 at edge
    rw [first9,l98,port9] at edge
    exact edge
  have second10 : A 10 9=2*A 9 9+H 9 10 := by
    have edge := tr.step 9 (by decide) (by decide) 9 (by decide) (by decide)
    change A 10 9=(A 9 9+L 9 9)%10+(A 9 9+H 9 10)%10 at edge
    rw [l99,Nat.add_zero,
      Nat.mod_eq_of_lt (show A 9 9<10 by omega),
      Nat.mod_eq_of_lt small9] at edge
    omega
  have l108 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have l109 : L 10 9=0 := by
    have step := tr.low 10 8 (by decide) (by decide)
    rw [first10,l108] at step
    exact step
  have h108 : H 10 8=0 := by
    have step := tr.high 10 8 (by decide) (by decide)
    change H 10 8=(A 10 8+H 10 9)/10 at step
    have bit := tr.high_bits 10 9
    omega
  have first11 : A 11 8=7 := by
    have bulk := tr.even_bulk 10 (by omega)
    have edge := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
    change A 11 8=(A 10 8+L 10 8)%10+(A 10 7+H 10 8)%10 at edge
    rw [first10,l108,bulk,h108] at edge
    exact edge
  have second11 :
      A 11 9=A 10 9%10+7+(A 10 9+H 10 10)/10 := by
    have edge := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
    change A 11 9=(A 10 9+L 10 9)%10+(A 10 8+H 10 9)%10 at edge
    have bit := tr.high_bits 10 9
    rw [l109,first10,Nat.add_zero,
      Nat.mod_eq_of_lt (show 7+H 10 9<10 by omega),
      tr.high 10 9 (by decide) (by decide)] at edge
    change A 11 9=A 10 9%10+(7+(A 10 9+H 10 10)/10) at edge
    omega
  have eleven := returning_phase_eleven_seven_second_correlated_profile
    k R hk h hw first11
  have eleven_fiber : A 11 9=12 ∨ A 11 9=17 := by
    rcases eleven.1 with twelve | seventeen
    · exact Or.inl twelve.1
    · exact Or.inr seventeen.1
  have bound10 : A 10 9≤18 :=
    existingSeamHeadCellBound (fullRow k R 10)
      (existingSeamHeadEdge k R hk h 10).1 9
  exact even_second_four d x (A 8 9) (A 8 10) (H 8 10) (H 8 9)
    (A 9 9) (A 9 10) (H 9 11) (H 9 10) (A 10 9) (H 10 10) (A 11 9)
    hd hx limit hb hc h810 h89 second9 third9
    (tr.high_bits 9 11) (tr.high_bits 9 10)
    (tr.high 9 10 (by decide) (by decide))
    second10 bound10 (tr.high_bits 10 10) second11 eleven_fiber

private theorem two_unit_fiber
    (a t : Nat) (ha : a≤18) (ht : t≤1)
    (eq : 2=(a+1)%10+(a+t)/10) : a=1 ∨ a=10 := by
  by_cases small : a≤8
  · have quotient : (a+t)/10=0 := by omega
    rw [quotient,Nat.mod_eq_of_lt (show a+1<10 by omega)] at eq
    exact Or.inl (by omega)
  · by_cases nine : a=9
    · subst a
      omega
    · have quotient : (a+t)/10=1 := by omega
      rw [quotient] at eq
      exact Or.inr (by omega)

private theorem second_two_unit_fiber
    (a c t : Nat) (ha : a=1 ∨ a=10) (hc : c≤18) (ht : t≤1)
    (eq : 2=(c+(a+1)/10)%10+(a+(c+t)/10)%10) :
    c=1 ∨ c=10 := by
  rcases ha with one | ten
  · subst a
    have qbit : (c+t)/10≤1 := by omega
    have simple : 2=c%10+1+(c+t)/10 := by omega
    by_cases small : c≤8
    · have quotient : (c+t)/10=0 := by omega
      rw [quotient,Nat.mod_eq_of_lt (show c<10 by omega)] at simple
      exact Or.inl (by omega)
    · by_cases nine : c=9
      · subst c
        omega
      · have quotient : (c+t)/10=1 := by omega
        rw [quotient] at simple
        exact Or.inr (by omega)
  · subst a
    have qbit : (c+t)/10≤1 := by omega
    have simple : 2=(c+1)%10+(c+t)/10 := by omega
    exact two_unit_fiber c t hc ht simple

private theorem actual_two_successors_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 6) 9=10)
    (hb : cell (fullRow k R 7) 10=2)
    (hc : cell (fullRow k R 7) 11=2) : False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  change A 6 9=10 at ha
  change A 7 10=2 at hb
  change A 7 11=2 at hc
  have low (j : Nat) (hj : j≤11) : L 6 (j+1)=(A 6 j+L 6 j)/10 :=
    existingSeamHeadLowSucc (fullRow k R 6) (rightFrameAt 6).lowIn j
      (by rw [existingSeamHeadLength k R hk h]; omega)
  have high (j : Nat) (hj : j≤11) : H 6 j=(A 6 j+H 6 (j+1))/10 :=
    existingSeamHeadHighSucc (fullRow k R 6) (rightFrameAt 6).highIn j
      (by rw [existingSeamHeadLength k R hk h]; omega)
  have bit (j : Nat) : H 6 j≤1 :=
    existingSeamHeadHighBound (fullRow k R 6)
      (existingSeamHeadEdge k R hk h 6).1
      (rightFrameAt 6).highIn j (existingSeamHeadFrameHigh 6)
  have bound (j : Nat) : A 6 j≤18 :=
    existingSeamHeadCellBound (fullRow k R 6)
      (existingSeamHeadEdge k R hk h 6).1 j
  have step (j : Nat) (hj0 : 10≤j) (hj1 : j≤11) :
      A 7 j=(A 6 j+L 6 j)%10+(A 6 (j-1)+H 6 j)%10 := by
    have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
    have even : 6%2=0 := by decide
    have edge := right_cap_interior_step 6 j
      (fullRow k R 6) (fullRow k R 7) (existingSeamHeadEdge k R hk h 6)
      (by omega) (by rw [existingSeamHeadLength k R hk h]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,existingSeamHeadLength k R hk h]; omega)
    simpa only [cell,crop,Nat.sub_zero,even,ite_true] using edge
  have clamp := returning_phase_six_zero_first_cap k R hk h (by omega)
  change A 6 8=0 ∧ A 7 8=10 ∧ H 7 9=0 at clamp
  have port := returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)
  have l69 : L 6 9=0 := by
    have eq := low 8 (by decide)
    rw [port.1] at eq
    change L 6 9=(A 6 8+1)/10 at eq
    rw [clamp.1] at eq
    exact eq
  have l610 : L 6 10=1 := by
    have eq := low 9 (by decide)
    rw [ha,l69] at eq
    exact eq
  have l611 : L 6 11=(A 6 10+1)/10 := by
    have eq := low 10 (by decide)
    rw [l610] at eq
    exact eq
  have first := step 10 (by decide) (by decide)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at first
  rw [hb,ha,l610] at first
  have remainder : (10+H 6 10)%10=H 6 10 := by
    have hbit := bit 10
    omega
  rw [remainder,high 10 (by decide)] at first
  have unit10 := two_unit_fiber (A 6 10) (H 6 11) (bound 10) (bit 11) first
  have second := step 11 (by decide) (by decide)
  change A 7 11=(A 6 11+L 6 11)%10+(A 6 10+H 6 11)%10 at second
  rw [hc,l611,high 11 (by decide)] at second
  have unit11 := second_two_unit_fiber (A 6 10) (A 6 11) (H 6 12)
    unit10 (bound 11) (bit 12) second
  exact returning_phase_six_ten_unit_fiber_impossible k R hk h hw ha unit10 unit11

theorem returning_even_margin_three_head_three_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)
    (heven : n%2=0)
    (ha : cell (fullRow k R 8) 8=3) : False := by
  rcases returning_margin_three_head_three_correlated_prefix
    k R hk h n hn hanchor hrun ha with
    ⟨d,_hd0,_hd1,parity,xpos,limit,v10,_y1,q0,second,third⟩
  simp only [heven,ite_true] at parity
  have output : cell (fullRow k R 8) 11=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have x2 := actual_even_prefix_second_four k R hk h (by omega)
    d (cell (fullRow k R 7) 10) parity xpos limit ha second third output
  have second4 : cell (fullRow k R 8) 9=4 := by rw [x2] at second; exact second
  rcases parity with one | four
  · have third4 : cell (fullRow k R 8) 10=4 := by
      rw [one,x2] at third
      exact third
    have profile :=
      EightBulkRightAnchoredEighteenProfile.returning_right_anchored_eighteen_interval_profile
        k R hk h 3 n hn hanchor hrun
    have entry : cell (fullRow k R 7) 12=9 := by
      simpa only [Nat.add_zero] using profile.1 0 (by omega)
    have ports := returning_phase_eight_three_cell_correlated_ports
      k R hk h (by omega) entry output
    rcases ports with ⟨_p0,_p1,_p2,_p3,_p4,_p5,_p6,_p7,_p8,third_raw⟩
    have m2 : cell (fullRow k R 7) 11=2 := by omega
    exact actual_two_successors_impossible k R hk h (by omega) v10 x2 m2
  · have third10 : cell (fullRow k R 8) 10=10 := by
      rw [four,x2] at third
      exact third
    exact returning_phase_eight_three_four_ten_twelve_prefix_impossible
      k R hk h (by omega) ha second4 (Or.inl third10) output

theorem returning_margin_three_head_three_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)
    (ha : cell (fullRow k R 8) 8=3) : False := by
  by_cases even : n%2=0
  · exact returning_even_margin_three_head_three_impossible k R hk h n hn hanchor hrun even ha
  · have odd : n%2=1 := by
      have bound : n%2<2 := Nat.mod_lt _ (by decide)
      omega
    exact returning_odd_margin_three_head_three_impossible k R hk h n hn hanchor hrun odd ha

theorem returning_head_three_right_anchored_margin_at_least_four
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (ha : cell (fullRow k R 8) 8=3) : 4≤r := by
  have lower := returning_right_anchored_eighteen_margin_at_least_three
    k R hk h r n hn hanchor hrun
  by_contra bad
  have three : r=3 := by omega
  subst r
  exact returning_margin_three_head_three_impossible k R hk h n hn hanchor hrun ha

#print axioms returning_even_margin_three_head_three_impossible
#print axioms returning_margin_three_head_three_impossible
#print axioms returning_head_three_right_anchored_margin_at_least_four
end NeutralNineCap.EightBulkMarginThreeHeadThreeComplete
