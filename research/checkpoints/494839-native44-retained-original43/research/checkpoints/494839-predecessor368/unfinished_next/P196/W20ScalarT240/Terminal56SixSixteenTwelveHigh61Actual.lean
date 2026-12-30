import Lean
import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Algebra
import P196.W20ScalarT240.Terminal61EightHighSmallInletActual
import P196.W20ScalarT240.Terminal57EightHighCarryProjectionActual
import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceActual
import P196.W20ScalarT240.Terminal56SixSixteenElevenClosedActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveHigh61
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwelveHelper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196TwelveHelper0

elab "p196TwelveHelper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.phase_lt)
private abbrev phase_lt := p196TwelveHelper1

elab "p196TwelveHelper2" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.phase_facts)
private abbrev phase_facts := p196TwelveHelper2

elab "p196TwelveHelper3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
private abbrev actual_forward := p196TwelveHelper3

elab "p196TwelveHelper4" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196TwelveHelper4

elab "p196TwelveHelper5" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196TwelveHelper5

elab "p196TwelveHelper6" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_cut := p196TwelveHelper6

elab "p196TwelveHelper7" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenElevenClosedActual
    `W20ScalarT240.Terminal56SixSixteenElevenClosed.getD_bound)
private abbrev getD_bound := p196TwelveHelper7

private theorem no_move60
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q : List Nat) (hq : (rows.getD (base+60) []).take 6=q)
    (b c : Fin 2)
    (hbcut : b.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6)
    (hccut : c.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5) :
    NoDual60 q b.val c.val := by
  intro lo hb0 hc0 previous
  have before := phase_facts base 59 hb (by decide)
  have after := phase_facts base 60 hb (by decide)
  have edgeBefore := actual_edge width rows hc (base+59) before.1
  have edgeAfter := actual_edge width rows hc (base+60) after.1
  rw [before.2.1] at edgeBefore
  rw [after.2.1] at edgeAfter
  have previousPhase : base+60-1=base+59 := by omega
  have edgeA : edgeB width (base+60-1) (rows.getD (base+59) [])
      (rows.getD (base+60) [])=true := by
    simpa only [previousPhase] using edgeBefore
  have inlet : leftLow (base+60) (cut (base+60))=leftLow 60 (cut 60) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low : lowCarryAt (rows.getD (base+60) [])
      (leftLow (base+60) (cut (base+60))) 6=1 := by
    simpa only [lowCarryAt,hq,inlet] using lo
  have ports := edge_ports width (base+60) _ _ edgeAfter
  have i5 : 5<(rows.getD (base+60) []).length := by rw [ports.1]; omega
  have high : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0 :=
    hbcut.symm.trans hb0
  have target : highCarryAt (rows.getD (base+61) [])
      (scalarCarry ((base+60+1)%240)) 5=0 := by
    simpa only [after.2.1] using hccut.symm.trans hc0
  have previousActual : highDigitAt (rows.getD (base+60) [])
      (scalarCarry (base+60)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 i5,take_value _ _ 6 5 (by decide) hq,←hbcut]
    exact previous
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+60)
    (rows.getD (base+59) []) (rows.getD (base+60) []) (rows.getD (base+61) [])
    edgeA edgeAfter
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw6 low high target previousActual

private theorem phase55_preimage
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (five55 : (rows.getD (base+55) []).take 5=[7,6,3,5,8])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0)
    (twelve : (rows.getD (base+56) []).getD 5 0=12) :
    (rows.getD (base+55) []).getD 5 0=6 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 := by
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  let v : Fin 19 := ⟨(rows.getD (base+55) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports55.2.2.1)⟩
  have q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,8,v.val] := by
    simpa only [five55] using
      (take_succ_getD (rows.getD (base+55) []) 5
        (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6))
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+56) []).take 6=
    (step 55 ((rows.getD (base+55) []).take 6) c.val).take 6 at out55
  rw [q55] at out55
  have cell56 := take_value _ _ 6 5 (by decide) out55
  have image : v.val%10+(v.val+c.val)%10=12 :=
    (Terminal56SixSixteenElevenClosed.source56_sixth_image v.val c.val).symm.trans (cell56.symm.trans twelve)
  have link55 := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 5 hw6 _ q55 c ccut
  have gate : (v.val+c.val)/10=0 := link55.symm.trans cut55
  have chosen := twelve_preimage v.val c.val
    (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ c.isLt) gate image
  exact ⟨chosen.1,ccut.symm.trans chosen.2⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e f k : Fin 2) : Prop where
  source : ∃ (j : Fin 3) (x : Fin 19) (A B C : Fin 2),
    Terminal56SixSixteenSixthSource.ActualProfile width rows base j x A B C
  carry : ∃ (u y : Fin 19) (t A B C D E F G H : Fin 2),
    Terminal57EightHighCarryProjection.ActualProfile width rows base u y t A B C D E F G H
  high61 : ∃ (w x : Fin 19) (l m n o : Fin 2),
    Terminal61EightHighFifth.ActualProfile width rows base w x k l m n o
  width_seven : 7≤width
  zval : z.val=(rows.getD (base+55) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  ccut : c.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  dcut : d.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  ecut : e.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  fcut : f.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  kcut : k.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,6,z.val]
  q56 : (rows.getD (base+56) []).take 7=row56 z a
  q57 : (rows.getD (base+57) []).take 6=row57 z a b
  q58 : (rows.getD (base+58) []).take 6=row58 z a b c
  q59 : (rows.getD (base+59) []).take 6=row59 z a b c d
  q60 : (rows.getD (base+60) []).take 6=row60 z a b c d e
  q61 : (rows.getD (base+61) []).take 5=row61 z a b c d e f
  sixth55 : (rows.getD (base+55) []).getD 5 0=6
  cut55_six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0
  cut61_four : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1
  third65 : (rows.getD (base+65) []).getD 2 0=8
  q65 : (rows.getD (base+65) []).take 3=[5,13,8]

theorem caps_phase56_six_sixteen_twelve_high61_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ∃ (z : Fin 19) (a b c d e f k : Fin 2),
      ActualProfile width rows base z a b c d e f k := by
  obtain ⟨j,x53,A53,B54,C55,source⟩ :=
    Terminal56SixSixteenSixthSource.caps_phase56_six_sixteen_source_sixth_profile
      width rows hc base hb h56 h16
  obtain ⟨u,y,t,A,B,C,D,E,F,G,H,carry⟩ :=
    Terminal57EightHighCarryProjection.caps_phase56_six_sixteen_high_carry_profile
      width rows hc base hb h56 h16
  have cuts := carry.twelve h12
  obtain ⟨w61,x61,k,l,m,n,o,high⟩ := carry.high_history
  have hw7 := carry.prior.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  have preimage := phase55_preimage width rows hc base hb hw6
    source.five55 source.cut55_zero h12
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let z : Fin 19 := ⟨(rows.getD (base+55) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports55.2.2.1)⟩
  have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,8,6] := by
    simpa only [source.five55,preimage.1] using
      (take_succ_getD (rows.getD (base+55) []) 5
        (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7))
  have q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,6,z.val] := by
    simpa only [q55six] using
      (take_succ_getD (rows.getD (base+55) []) 6
        (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7))
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  have q56 : (rows.getD (base+56) []).take 7=row56 z a := by
    change (rows.getD (base+56) []).take 7=
      (step 55 ((rows.getD (base+55) []).take 7) a.val).take 7 at out55
    simpa only [q55,row56] using out55
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57 : (rows.getD (base+57) []).take 6=row57 z a b := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) b.val).take 6 at out56
    simpa only [q56,row57] using out56
  obtain ⟨c,ccut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58 : (rows.getD (base+58) []).take 6=row58 z a b c := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) c.val).take 6 at out57
    simpa only [q57,row58] using out57
  obtain ⟨d,dcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 z a b c d := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) d.val).take 6 at out58
    simpa only [q58,row59] using out58
  obtain ⟨e,ecut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60 : (rows.getD (base+60) []).take 6=row60 z a b c d e := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) e.val).take 6 at out59
    simpa only [q59,row60] using out59
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=row61 z a b c d e f := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) f.val).take 5 at out60
    simpa only [q60,row61] using out60
  have kcut := high.acut
  have gate55 : (z.val+a.val)/10=0 :=
    (actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      6 hw7 _ q55 a acut).symm.trans preimage.2
  have reduced56 : (rows.getD (base+56) []).take 6=(row56 z a).take 6 := by
    simpa only [List.take_take] using congrArg (List.take 6) q56
  have actual56 : (rows.getD (base+56) []).take 6=[14,12,6,10,16,12] := by
    simpa only [carry.prior.uval,h12] using carry.prior.q56
  have gate56 : (row56 z a).take 6=[14,12,6,10,16,12] :=
    reduced56.symm.trans actual56
  have y10 := Terminal57EightHighCarryProjection.source_twelve _ _ _ _
    carry.prior.sixth_port (carry.prior.uval.trans h12)
  have actual57 : (rows.getD (base+57) []).take 5=[8,9,7,8,10] := by
    simpa only [y10] using carry.prior.q57
  have reduced57 : (rows.getD (base+57) []).take 5=(row57 z a b).take 5 := by
    simpa only [List.take_take] using congrArg (List.take 5) q57
  have gate57 : (row57 z a b).take 5=[8,9,7,8,10] :=
    reduced57.symm.trans actual57
  have w16 : w61.val=16 := high.wval.trans cuts.2.1
  have actual61 : (rows.getD (base+61) []).take 4=[7,6,8,16] := by
    simpa only [List.take_take,w16] using congrArg (List.take 4) high.q61
  have reduced61 : (rows.getD (base+61) []).take 4=
      (row61 z a b c d e f).take 4 := by
    simpa only [List.take_take] using congrArg (List.take 4) q61
  have gate61 : (row61 z a b c d e f).take 4=[7,6,8,16] :=
    reduced61.symm.trans actual61
  have cut57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ q57 c ccut
  have cut59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 e ecut
  have cut60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 5 hw6 _ q60 f fcut
  have sum : ((row57 z a b).getD 5 0+c.val)/10+
      ((row59 z a b c d).getD 5 0+e.val)/10=1 := by
    simpa only [cut57,cut59] using cuts.1
  have corner : ((row57 z a b).getD 5 0+c.val)/10=0 ∨
      ((row60 z a b c d e).getD 5 0+f.val)/10=0 := by
    simpa only [cut57,cut60] using cuts.2.2
  have no60 := no_move60 width rows hc base hb hw6 _ q60 f k fcut kcut
  have possibilities := certificate z a b c d e f k
    gate55 gate56 gate57 gate61 sum corner no60
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 4 hw5 _ q61 k kcut
  have cut61four : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 := by
    rcases possibilities with one | eight | nine
    · exact rec61.trans one
    · have bad :
          ((rows.getD (base+61) []).getD 4 0=8 ∧
            highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1) ∨
          ((rows.getD (base+61) []).getD 4 0=9 ∧
            highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0) :=
        Or.inl ⟨(take_value _ _ 5 4 (by decide) q61).trans eight.1,kcut.symm.trans eight.2⟩
      exact (Terminal61EightHighSmallInlet.caps_phase56_six_sixteen_small_inlets
        width rows hc base hb h56 h16 cuts.2.1 bad).elim
    · have bad :
          ((rows.getD (base+61) []).getD 4 0=8 ∧
            highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1) ∨
          ((rows.getD (base+61) []).getD 4 0=9 ∧
            highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0) :=
        Or.inr ⟨(take_value _ _ 5 4 (by decide) q61).trans nine.1,kcut.symm.trans nine.2⟩
      exact (Terminal61EightHighSmallInlet.caps_phase56_six_sixteen_small_inlets
        width rows hc base hb h56 h16 cuts.2.1 bad).elim
  have third65 := high61_third _ _ _ high.selected cuts.2.1 cut61four
  have q65 : (rows.getD (base+65) []).take 3=[5,13,8] := by
    simpa only [third65] using high.later65.entry
  exact ⟨z,a,b,c,d,e,f,k,{
    source := ⟨j,x53,A53,B54,C55,source⟩
    carry := ⟨u,y,t,A,B,C,D,E,F,G,H,carry⟩
    high61 := ⟨w61,x61,l,m,n,o,high⟩
    width_seven := hw7
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    kcut := kcut
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    sixth55 := preimage.1
    cut55_six := preimage.2
    cut61_four := cut61four
    third65 := third65
    q65 := q65 }⟩

theorem caps_phase56_six_sixteen_twelve_high61_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 ∧
    (rows.getD (base+65) []).take 3=[5,13,8] := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  exact ⟨p.cut61_four,p.q65⟩

#print axioms caps_phase56_six_sixteen_twelve_high61_profile
#print axioms caps_phase56_six_sixteen_twelve_high61_ports
end W20ScalarT240.Terminal56SixSixteenTwelveHigh61
