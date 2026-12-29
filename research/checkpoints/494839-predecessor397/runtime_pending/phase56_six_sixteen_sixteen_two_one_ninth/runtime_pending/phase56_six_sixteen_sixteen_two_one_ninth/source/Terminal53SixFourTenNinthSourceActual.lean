import Lean
import P196.W20ScalarT240.Terminal53SixFourTenNinthSourceAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
import P196.W20ScalarT240.Terminal61EightHighFifthActual

namespace W20ScalarT240.Terminal53SixFourTenNinthSource
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixFourTenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed.actual_edge)
elab "p196SixFourTenFacts" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed.phase_facts)
elab "p196SixFourTenBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed.getD_bound)
elab "p196SixFourTenMoving" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed.moving_cell)
elab "p196SixFourTenTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)

private abbrev actual_edge := p196SixFourTenEdge
private abbrev phase_facts := p196SixFourTenFacts
private abbrev getD_bound := p196SixFourTenBound
private abbrev moving_cell := p196SixFourTenMoving
private abbrev take_value := p196SixFourTenTakeValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal53FiveSixSevenIncoming.ActualProfile rows base
  width_ten : 10≤width
  entry : (rows.getD (base+53) []).take 8=[12,10,5,6,7,6,4,10]
  seventh52 : (rows.getD (base+52) []).getD 6 0=2 ∨
    (rows.getD (base+52) []).getD 6 0=11
  eighth52 : (rows.getD (base+52) []).getD 7 0=2 ∨
    (rows.getD (base+52) []).getD 7 0=11
  ninth52 : (rows.getD (base+52) []).getD 8 0=8 ∨
    (rows.getD (base+52) []).getD 8 0=17
  cut52eight : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8=
    ((rows.getD (base+52) []).getD 8 0+
      highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 9)/10
  cut52nine : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 9=
    ((rows.getD (base+52) []).getD 9 0+
      highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 10)/10
  image_ninth : (rows.getD (base+53) []).getD 8 0=
    lowDigitAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 9+
      highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8
  lower53 : 7≤(rows.getD (base+53) []).getD 8 0

theorem caps_phase53_six_four_ten_ninth_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (incoming : Terminal53FiveSixSevenIncoming.ActualProfile rows base)
    (entry : (rows.getD (base+53) []).take 8=[12,10,5,6,7,6,4,10]) :
    ActualProfile width rows base := by
  obtain ⟨s,t,u,v,w,z,f,prior⟩ := incoming.prior
  have facts52 := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by
    simpa only [facts52.2.1] using
      actual_edge width rows hc (base+52) facts52.1
  have ports52 := edge_ports width (base+52) _ _ edge52
  have index9 : 9<(rows.getD (base+52) []).length := by rw [ports52.1]; omega
  have index8 : 8<(rows.getD (base+52) []).length := by omega
  have index7 : 7<(rows.getD (base+52) []).length := by omega
  have index6 : 6<(rows.getD (base+52) []).length := by omega
  have index5 : 5<(rows.getD (base+52) []).length := by omega
  have clock52 : clock (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have hSix : (rows.getD (base+53) []).getD 5 0=6 :=
    take_value _ _ 8 5 (by decide) entry
  have hSeven : (rows.getD (base+53) []).getD 6 0=4 :=
    take_value _ _ 8 6 (by decide) entry
  have hEight : (rows.getD (base+53) []).getD 7 0=10 :=
    take_value _ _ 8 7 (by decide) entry
  have cell5 := moving_cell width (base+52) _ _ edge52 clock52 advance52 5 (by omega)
  have image6 := cell5.symm.trans hSix
  rw [lowDigitAt_eq _ _ 6 index6,highDigitAt_eq _ _ 5 index5,
    lowCarryAt_succ _ _ 5 index5,highCarryAt_eq _ _ 6 index6,
    ←prior.wval,←prior.zval,←prior.fcut] at image6
  have choicesW : w.val=4 ∨ w.val=13 := by
    simpa only [prior.wval] using incoming.sixth52
  have choicesZ := Terminal56SixSixteenSixteenSeventh.middle_preimage w.val z.val f.val
    (lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 5)
    choicesW (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ f.isLt)
    (ports52.2.2.2.1 5) image6
  let r := (rows.getD (base+52) []).getD 7 0
  let n := (rows.getD (base+52) []).getD 8 0
  let p := (rows.getD (base+52) []).getD 9 0
  let d := highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8
  let e := highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 9
  let k := highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 10
  let L6 := lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6
  let L7 := lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7
  let L8 := lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 8
  have cell6 := moving_cell width (base+52) _ _ edge52 clock52 advance52 6 (by omega)
  have image7 := cell6.symm.trans hSeven
  rw [lowDigitAt_eq _ _ 7 index7,highDigitAt_eq _ _ 6 index6,
    lowCarryAt_succ _ _ 6 index6,highCarryAt_eq _ _ 7 index7,
    ←prior.zval] at image7
  change (r+(z.val+L6)/10)%10+(z.val+(r+d)/10)%10=4 at image7
  have choicesR := Terminal56SixSixteenSixteenTwoTwelveClosed.middle_r
    z.val r d L6 choicesZ (getD_bound _ 7 ports52.2.2.1)
    (ports52.2.2.2.2.1 8) (ports52.2.2.2.1 6) image7
  have link8 : d=(n+e)/10 := highCarryAt_eq _ _ 8 index8
  have link9 : e=(p+k)/10 := highCarryAt_eq _ _ 9 index9
  have cell7 := moving_cell width (base+52) _ _ edge52 clock52 advance52 7 (by omega)
  have image8 := cell7.symm.trans hEight
  rw [lowDigitAt_eq _ _ 8 index8,highDigitAt_eq _ _ 7 index7,
    lowCarryAt_succ _ _ 7 index7] at image8
  change (n+(r+L7)/10)%10+(r+d)%10=10 at image8
  have choicesN := ten_preimage r n d e L7 choicesR
    (getD_bound _ 8 ports52.2.2.1) (ports52.2.2.2.2.1 8)
    (ports52.2.2.2.2.1 9) (ports52.2.2.2.1 7) link8 image8
  have cell8 := moving_cell width (base+52) _ _ edge52 clock52 advance52 8 (by omega)
  have image9 := cell8
  rw [lowDigitAt_eq _ _ 9 index9,highDigitAt_eq _ _ 8 index8,
    lowCarryAt_succ _ _ 8 index8,highCarryAt_eq _ _ 9 index9] at image9
  change (rows.getD (base+53) []).getD 8 0=
    (p+(n+L8)/10)%10+(n+(p+k)/10)%10 at image9
  have lower := ninth_lower n p k L8 choicesN
    (getD_bound _ 9 ports52.2.2.1) (ports52.2.2.2.2.1 10)
    (ports52.2.2.2.1 8)
  exact {
    prior := incoming
    width_ten := hw10
    entry := entry
    seventh52 := by simpa only [prior.zval] using choicesZ
    eighth52 := choicesR
    ninth52 := choicesN
    cut52eight := link8
    cut52nine := link9
    image_ninth := cell8
    lower53 := by rw [image9]; exact lower }

theorem caps_phase53_six_four_ten_ninth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (incoming : Terminal53FiveSixSevenIncoming.ActualProfile rows base)
    (entry : (rows.getD (base+53) []).take 8=[12,10,5,6,7,6,4,10]) :
    7≤(rows.getD (base+53) []).getD 8 0 :=
  (caps_phase53_six_four_ten_ninth_source_profile width rows hc base hb hw10
    incoming entry).lower53

#print axioms caps_phase53_six_four_ten_ninth_source_profile
#print axioms caps_phase53_six_four_ten_ninth_lower
end W20ScalarT240.Terminal53SixFourTenNinthSource
