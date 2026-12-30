import Lean
import P196.W20ScalarT240.Terminal61EightTwelveElevenTenClosedAlgebra
import P196.W20ScalarT240.Terminal65SeventeenThreeClosedActual
import P196.W20ScalarT240.Terminal61EightTwelveElevenTenFutureActual

namespace W20ScalarT240.Terminal61EightTwelveElevenTenClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal65SeventeenSevenSmallFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtyOneTenActualEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_edge)
private abbrev actual_edge := p196SixtyOneTenActualEdge

elab "p196SixtyOneTenPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.phase_lt)
private abbrev phase_lt := p196SixtyOneTenPhaseLt

elab "p196SixtyOneTenActualForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_forward)
private abbrev actual_forward := p196SixtyOneTenActualForward

elab "p196SixtyOneTenActualCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.actual_cut)
private abbrev actual_cut := p196SixtyOneTenActualCut

elab "p196SixtyOneTenTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.take_value)
private abbrev take_value := p196SixtyOneTenTakeValue

elab "p196SixtyOneTenGetDBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.getD_bound)
private abbrev getD_bound := p196SixtyOneTenGetDBound

elab "p196SixtyOneTenImageValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.image_value)
private abbrev image_value := p196SixtyOneTenImageValue

elab "p196SixtyOneTenExtendFive" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthActual
    `W20ScalarT240.Terminal65SeventeenSevenSmallFifth.extend_five)
private abbrev extend_five := p196SixtyOneTenExtendFive

theorem caps_phase62_one_five_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry62 : (Q rows base 62).take 5=[15,17,5,4,1])
    (entry63 : (Q rows base 63).take 5=[7,14,13,9,5])
    (entry64 : (Q rows base 64).take 5=[15,9,7,9,12])
    (cut63five : H rows base 63 5=1)
    (cut65four : H rows base 65 4=1) : False := by
  let t := (Q rows base 62).getD 5 0
  let z := (Q rows base 63).getD 5 0
  let w := (Q rows base 64).getD 5 0
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc _ (phase_lt base 62 hb (by decide)))
  have tb : t≤18 := getD_bound _ ports62.2.2.1 5
  have raw62 : (Q rows base 62).take 6=[15,17,5,4,1,t] :=
    extend_five width rows hc base hb 62 (by decide) hw _ entry62
  have raw63 : (Q rows base 63).take 6=[7,14,13,9,5,z] :=
    extend_five width rows hc base hb 63 (by decide) hw _ entry63
  have raw64 : (Q rows base 64).take 6=[15,9,7,9,12,w] :=
    extend_five width rows hc base hb 64 (by decide) hw _ entry64
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 63).take 6=
    (step 62 ((Q rows base 62).take 6) b.val).take 6 at out62
  have zeq : z=t%10+(1+(t+b.val)/10)%10 := by
    have image := image_value _ _ 6 5 (by decide) out62
    rw [raw62,sixth63_image] at image
    exact image
  have zb : z≤11 := by
    rw [zeq]
    exact sixth63_bound t b.val tb (Nat.le_of_lt_succ b.isLt)
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw 6 (by decide)
  change (Q rows base 64).take 6=
    (step 63 ((Q rows base 63).take 6) c.val).take 6 at out63
  have weq : w=z%10+(z+c.val)%10 := by
    have image := image_value _ _ 6 5 (by decide) out63
    rw [raw63,sixth64_image] at image
    exact image
  have cut63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw _ raw63 c ccut
  change H rows base 63 5=(z+c.val)/10 at cut63
  have middle : (z+c.val)/10=1 := cut63.symm.trans cut63five
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw 5 (by decide)
  change (Q rows base 65).take 5=
    (step 64 ((Q rows base 64).take 6) d.val).take 5 at out64
  have output : (Q rows base 65).getD 4 0=
      (w+1)%10+(12+(w+d.val)/10)%10 := by
    have image := image_value _ _ 5 4 (by decide) out64
    rw [raw64,fifth65_image] at image
    exact image
  have fifthBound : (Q rows base 65).getD 4 0≤6 := by
    rw [output,weq]
    exact fifth65_bound z c.val d.val zb
      (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) middle
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have nextBound : H rows base 65 5≤1 := ports65.2.2.2.2.1 5
  have hi : 4<(Q rows base 65).length := by
    change 4<(rows.getD (base+65) []).length
    rw [ports65.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw
  have link : H rows base 65 4=
      ((Q rows base 65).getD 4 0+H rows base 65 5)/10 :=
    highCarryAt_eq _ _ 4 hi
  have small : (Q rows base 65).getD 4 0+H rows base 65 5<10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add fifthBound nextBound) (by decide : 6+1<10)
  have zero : H rows base 65 4=0 := link.trans (Nat.div_eq_of_lt small)
  exact Nat.zero_ne_one (zero.symm.trans cut65four)

theorem profile_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (future : Terminal61EightTwelveElevenTenFuture.ActualProfile width rows base) :
    False := by
  obtain ⟨X,A,B,C,D,old⟩ := future.prior61
  have Xten : X.val=10 := old.xval.trans
    (take_value _ _ 5 4 (by decide) future.q61)
  have selected := old.selected (by omega)
  rcases selected with bad | good
  · have cases := bad.1
    omega
  · rcases good.2 with two | three
    · have Azero : A=(0 : Fin 2) := Fin.ext two.1
      have literal := two_rows B
      have entry62 : (Q rows base 62).take 5=[15,17,5,4,1] :=
        old.q62.trans (by simpa only [Xten,Azero] using literal.1)
      have entry63 : (Q rows base 63).take 5=[7,14,13,9,5] :=
        old.q63.trans (by simpa only [Xten,Azero] using literal.2)
      have entry64 : (Q rows base 64).take 5=[15,9,7,9,12] :=
        old.q64.trans two.2.2.1
      have entry65 : (Q rows base 65).take 4=[5,17,17,2] :=
        old.q65.trans two.2.2.2
      have entry65three : (Q rows base 65).take 3=[5,17,17] := by
        simpa only [List.take_take] using congrArg (List.take 3) entry65
      obtain ⟨r,a,b,c,d,clean⟩ :=
        Terminal65SeventeenClean.caps_phase65_seventeen_seventeen_clean_profile
          width rows hc base hb entry65three
      have rTwo : r.val=2 := clean.prior.trace.wval.trans
        (take_value _ _ 4 3 (by decide) entry65)
      have cleanPorts := Terminal65SeventeenTwoThreeFuture.clean_ports
        (0 : Fin 2) r.val a.val c.val _ rTwo clean.selected
      have cut65 : H rows base 65 4=1 := clean.prior.trace.acut.symm.trans cleanPorts.1
      exact caps_phase62_one_five_twelve_excluded width rows hc base hb hw
        entry62 entry63 entry64 (old.ccut.symm.trans two.2.1) cut65
    · have entry65 : (Q rows base 65).take 4=[5,17,17,3] :=
        old.q65.trans three.2.2.2
      exact Terminal65SeventeenThreeClosed.caps_phase65_seventeen_seventeen_three_excluded
        width rows hc base hb hw entry65

theorem caps_phase61_eight_twelve_eleven_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry : (Q rows base 61).take 5=[7,8,12,11,10]) : False := by
  have future := Terminal61EightTwelveElevenTenFuture.caps_phase61_eight_twelve_eleven_ten_profile
    width rows hc base hb entry
  exact profile_ten_excluded width rows hc base hb hw future

#print axioms caps_phase62_one_five_twelve_excluded
#print axioms profile_ten_excluded
#print axioms caps_phase61_eight_twelve_eleven_ten_excluded
end W20ScalarT240.Terminal61EightTwelveElevenTenClosed
