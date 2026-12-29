import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixNineFutureAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenFifthActual
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal65ThirteenEightFourteenSixNineFuture
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtyFiveSixNineTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)
private abbrev take_value := p196SixtyFiveSixNineTakeValue
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

private theorem phase_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤78) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have he := actual_edge width rows hc (base+s) (by omega)
  have hn : base+s+1<240 := by omega
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

theorem caps_phase68_sixth_high_dead_forces69_low
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width)
    (q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,4,4])
    (q68 : (rows.getD (base+68) []).take 6=[3,18,10,9,9,9])
    (h67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6=1)
    (h68 : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 6=1) :
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=0 := by
  have e67 := phase_edge width rows hc base 67 hb (by decide)
  have e68 := phase_edge width rows hc base 68 hb (by decide)
  have e69 := phase_edge width rows hc base 69 hb (by decide)
  have ports68 := edge_ports width (base+68) _ _ e68
  have ports69 := edge_ports width (base+69) _ _ e69
  have bound69 := ports69.2.2.2.2.1 5
  by_cases hz : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=0
  · exact hz
  · have h69 : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=1 := by
      omega
    have low67 : lowCarryAt (rows.getD (base+67) [])
        (leftLow (base+67) (cut (base+67))) 6=0 := by
      change (norm ((rows.getD (base+67) []).take 6)
        (leftLow (base+67) (cut (base+67)))).2=0
      rw [q67]
      exact (zero_low_ports _ 0 (leftLow_le_one _ _) (by decide)).1
    have low68 : lowCarryAt (rows.getD (base+68) [])
        (leftLow (base+68) (cut (base+68))) 6=1 := by
      change (norm ((rows.getD (base+68) []).take 6)
        (leftLow (base+68) (cut (base+68)))).2=1
      rw [q68]
      exact (zero_low_ports 0 _ (by decide) (leftLow_le_one _ _)).2
    have index68 : 5<(rows.getD (base+68) []).length := by
      rw [ports68.1]
      omega
    have prev := highDigitAt_eq (rows.getD (base+68) [])
      (scalarCarry (base+68)) 5 index68
    change highDigitAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=
      ((rows.getD (base+68) []).getD 5 0+
        highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 6)%10 at prev
    rw [take_value _ [3,18,10,9,9,9] 6 5 (by decide) q68,h68] at prev
    have prev0 : highDigitAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=0 :=
      prev
    have priorPhase : base+68-1=base+67 := by omega
    have nextPhase : (base+68+1)%240=base+69 := by omega
    exact False.elim (MovingColumnDeadEnds.moving_no_high_dead_end width (base+68)
      (rows.getD (base+67) []) (rows.getD (base+68) []) (rows.getD (base+69) [])
      (by simpa only [priorPhase] using e67) e68
      (by rcases hb with rfl | rfl | rfl <;> rfl)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> rfl)
      (by rcases hb with rfl | rfl | rfl <;> rfl)
      6 (by decide) hw6
      (by simpa only [priorPhase] using low67)
      (by simpa only [priorPhase] using h67)
      low68 h68
      (by simpa only [nextPhase] using h69) prev0)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f g h : Fin 2) : Prop where
  width6 : 6≤width
  prior65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenEightFourteenFifth.ActualProfile rows base w A B C D
  prior69 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal69OneFourth.ActualProfile rows base w A B C D
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 6
  ecut : e.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  fcut : f.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  gcut : g.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  hcut : h.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9]
  q66 : (rows.getD (base+66) []).take 6=row66 a
  q67 : (rows.getD (base+67) []).take 6=row67 a b
  q68 : (rows.getD (base+68) []).take 6=row68 a b c
  q69 : (rows.getD (base+69) []).take 5=LateSource a c
  q70 : (rows.getD (base+70) []).take 5=row70 a c e
  q71 : (rows.getD (base+71) []).take 5=row71 a c e f
  q72 : (rows.getD (base+72) []).take 5=row72 a c e f g
  q73 : (rows.getD (base+73) []).take 4=row73 a c e f g h
  selected : Early a b c d
  zero69 : a.val=0 → e.val=0
  cut65five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=a.val
  cut69four : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 4=0
  cut71four : highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 4=a.val
  q73three : (rows.getD (base+73) []).take 3=[11,12,14]
  fourth73_lower : 5≤(rows.getD (base+73) []).getD 3 0
  fourth73_upper : (rows.getD (base+73) []).getD 3 0≤14

theorem caps_phase65_thirteen_eight_fourteen_six_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9]) :
    ∃ a b c d e f g h : Fin 2, ActualProfile width rows base a b c d e f g h := by
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have hw6 : 6≤width := by
    have lengths := congrArg List.length entry
    simp only [List.length_take,List.length_cons,List.length_nil] at lengths
    rw [ports65.1] at lengths
    omega
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have entry4 : (rows.getD (base+65) []).take 4=[5,13,8,14] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤6)] using cropped
  obtain ⟨w,A,B,C,D,prior65⟩ :=
    Terminal65ThirteenEightFourteenFifth.caps_phase65_thirteen_eight_fourteen_fifth_profile
      width rows hc base hb entry4
  obtain ⟨v,A0,B0,C0,D0,old65⟩ := prior65.prior
  have old69 : (rows.getD (base+69) []).take 3=[12,10,1] :=
    old65.trace.q69.trans old65.selected.2.2.2.2.2
  obtain ⟨w69,A69,B70,C71,D72,prior69⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb old69
  obtain ⟨a,acut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q66 : (rows.getD (base+66) []).take 6=row66 a := by
    simpa only [entry,row66] using out65
  obtain ⟨b,bcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q67 : (rows.getD (base+67) []).take 6=row67 a b := by
    simpa only [q66,row67] using out66
  obtain ⟨c,ccut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q68 : (rows.getD (base+68) []).take 6=row68 a b c := by
    simpa only [q67,row68] using out67
  obtain ⟨d,dcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have q69raw : (rows.getD (base+69) []).take 5=row69 a b c d := by
    simpa only [q68,row69] using out68
  have future : (row69 a b c d).take 3=[12,10,1] := by
    have cropped := congrArg (List.take 3) q69raw
    have crop : (rows.getD (base+69) []).take 3=(row69 a b c d).take 3 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤5)] using cropped
    exact crop.symm.trans old69
  have selected := early_selection a b c d future
  have q69 : (rows.getD (base+69) []).take 5=LateSource a c :=
    q69raw.trans selected.2
  obtain ⟨e,ecut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q70 : (rows.getD (base+70) []).take 5=row70 a c e := by
    simpa only [q69,row70] using out69
  obtain ⟨f,fcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q71 : (rows.getD (base+71) []).take 5=row71 a c e f := by
    simpa only [q70,row71] using out70
  obtain ⟨g,gcut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q72 : (rows.getD (base+72) []).take 5=row72 a c e f g := by
    simpa only [q71,row72] using out71
  obtain ⟨h,hcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q73 : (rows.getD (base+73) []).take 4=row73 a c e f g h := by
    simpa only [q72,row73] using out72
  have zero69 : a.val=0 → e.val=0 := by
    intro azero
    rcases selected.1 with z | o
    · rcases z with ⟨_a0,_b1,c1,d1,_r66,r67,r68⟩
      have h67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6=1 :=
        ccut.symm.trans c1
      have h68 : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 6=1 :=
        dcut.symm.trans d1
      exact ecut.trans (caps_phase68_sixth_high_dead_forces69_low width rows hc base hb
        hw6 (q67.trans r67) (q68.trans r68) h67 h68)
    · have aone := o.1
      omega
  have late := late_ports a c e f g h
  have rec65 := actual_cut width rows hc (base+65) (by omega) 5 hw6
    [5,13,8,14,16,9] entry a acut
  change highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=
    (9+a.val)/10 at rec65
  have cut65five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=a.val := by
    have ab := a.isLt
    omega
  have rec69 := actual_cut width rows hc (base+69) (by omega) 4 hw5
    (LateSource a c) q69 e ecut
  have cut69four : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 4=0 :=
    rec69.trans late.1
  have rec71 := actual_cut width rows hc (base+71) (by omega) 4 hw5
    (row71 a c e f) q71 g gcut
  have cut71four : highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 4=a.val :=
    rec71.trans late.2.1
  have q73three : (rows.getD (base+73) []).take 3=[11,12,14] := by
    have cropped := congrArg (List.take 3) q73
    have crop : (rows.getD (base+73) []).take 3=(row73 a c e f g h).take 3 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using cropped
    exact crop.trans late.2.2.1
  have value73 := take_value (rows.getD (base+73) []) (row73 a c e f g h)
    4 3 (by decide) q73
  have lower : 5≤(rows.getD (base+73) []).getD 3 0 := by
    rw [value73]
    exact late.2.2.2.1
  have upper : (rows.getD (base+73) []).getD 3 0≤14 := by
    rw [value73]
    exact late.2.2.2.2
  exact ⟨a,b,c,d,e,f,g,h,{
    width6 := hw6
    prior65 := ⟨w,A,B,C,D,prior65⟩
    prior69 := ⟨w69,A69,B70,C71,D72,prior69⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    q65 := entry
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    selected := selected.1
    zero69 := zero69
    cut65five := cut65five
    cut69four := cut69four
    cut71four := cut71four
    q73three := q73three
    fourth73_lower := lower
    fourth73_upper := upper }⟩

theorem caps_phase65_thirteen_eight_fourteen_six_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9]) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 4=0 ∧
    highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 4=
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6 ∧
    (rows.getD (base+73) []).take 3=[11,12,14] ∧
    5≤(rows.getD (base+73) []).getD 3 0 ∧
    (rows.getD (base+73) []).getD 3 0≤14 ∧
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6=0 →
      highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=0 ∧
      (rows.getD (base+69) []).take 5=[12,10,1,0,0] ∧
      (rows.getD (base+73) []).take 4=
        [11,12,14,6+highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5]) := by
  obtain ⟨a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase65_thirteen_eight_fourteen_six_nine_profile width rows hc base hb entry
  refine ⟨p.cut65five.trans p.acut,p.cut69four,p.cut71four.trans p.acut,
    p.q73three,p.fourth73_lower,p.fourth73_upper,?_⟩
  intro cut65zero
  have azero : a.val=0 := p.acut.trans cut65zero
  have ezero : e.val=0 := p.zero69 azero
  have ae : a=(0 : Fin 2) := Fin.ext azero
  have ee : e=(0 : Fin 2) := Fin.ext ezero
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,0] := by
    simpa only [LateSource,azero,if_pos] using p.q69
  have q73 : (rows.getD (base+73) []).take 4=[11,12,14,6+g.val] := by
    have observed : (rows.getD (base+73) []).take 4=row73 0 c 0 f g h := by
      simpa only [ae,ee] using p.q73
    exact observed.trans (zero_late c f g h)
  refine ⟨p.ecut.symm.trans ezero,q69,?_⟩
  simpa only [p.gcut] using q73

#print axioms caps_phase68_sixth_high_dead_forces69_low
#print axioms caps_phase65_thirteen_eight_fourteen_six_nine_profile
#print axioms caps_phase65_thirteen_eight_fourteen_six_nine_ports
end W20ScalarT240.Terminal65ThirteenEightFourteenSixNineFuture
