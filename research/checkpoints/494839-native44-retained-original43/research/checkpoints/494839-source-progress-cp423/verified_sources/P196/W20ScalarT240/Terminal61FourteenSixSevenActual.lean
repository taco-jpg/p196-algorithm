import Lean
import P196.W20ScalarT240.Terminal61FourteenSixSevenAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal61FourteenSixSeven
open ColumnNormalization Terminal76Boundary Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FourteenSixSevenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196FourteenSixSevenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev actual_forward := p196FourteenSixSevenForward
private abbrev take_value := p196FourteenSixSevenValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  width_five : 5≤width
  source : x.val=6 ∨ x.val=7
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,x.val]
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5
  model62 : (rows.getD (base+62) []).take 5=row62 14 x a
  model63 : (rows.getD (base+63) []).take 5=row63 14 x a b
  model64 : (rows.getD (base+64) []).take 5=row64 14 x a b c
  model65 : (rows.getD (base+65) []).take 4=row65 14 x a b c d
  later65 : ∃ v : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenNext.EightActualProfile rows base v A B C D
  xsix : x.val=6
  azero : a.val=0
  czero : c.val=0
  q62 : (rows.getD (base+62) []).take 5=[15,12,17,8,13]
  q63 : (rows.getD (base+63) []).take 5=[7,9,11,16,12]
  q64 : (rows.getD (base+64) []).take 5=[15,9,3,14,5]
  q65 : (rows.getD (base+65) []).take 4=[5,13,8,10]
  cut65_four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0

/-- Generic same-row61 caller. No original55 or56 condition is required. -/
theorem caps_phase61_fourteen_six_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (hx : x.val=6 ∨ x.val=7)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,14,x.val]) :
    ∃ a b c d : Fin 2, ActualProfile width rows base x a b c d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62raw : (rows.getD (base+62) []).take 5=row62 14 x a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    rw [entry] at out61
    exact out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63raw : (rows.getD (base+63) []).take 5=row63 14 x a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    rw [q62raw] at out62
    exact out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64raw : (rows.getD (base+64) []).take 5=row64 14 x a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    rw [q63raw] at out63
    exact out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65raw : (rows.getD (base+65) []).take 4=row65 14 x a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    rw [q64raw] at out64
    exact out64
  have prefix65 : (rows.getD (base+65) []).take 3=[5,13,8] := by
    have crop : (rows.getD (base+65) []).take 3=
        (row65 14 x a b c d).take 3 := by
      simpa only [List.take_take] using congrArg (List.take 3) q65raw
    exact crop.trans (third_eight 14 x a b c d rfl hx)
  obtain ⟨v,A,B,C,D,late⟩ :=
    Terminal65ThirteenNext.caps_phase65_thirteen_eight_profile
      width rows hc base hb prefix65
  have port := Terminal65ThirteenNext.eight_source_ports _ _ _ _ late.selected.1
  have vrow : v.val=(row65 14 x a b c d).getD 3 0 :=
    late.trace.wval.trans (take_value _ _ 4 3 (by decide) q65raw)
  have future : (row65 14 x a b c d).getD 3 0∈[9,10,14] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases port with ⟨values,_,_⟩ | ⟨value,_⟩ <;> omega
  obtain ⟨xsix,azero,czero,r62,r63,r64,r65⟩ :=
    selected_future 14 x a b c d rfl hx future
  have q65 : (rows.getD (base+65) []).take 4=[5,13,8,10] := q65raw.trans r65
  have vten : v.val=10 := by
    have value : (rows.getD (base+65) []).getD 3 0=10 := by
      simpa using take_value _ _ 4 3 (by decide) q65
    exact late.trace.wval.trans value
  have Azero : A.val=0 := by
    rcases port with ⟨values,_,_⟩ | ⟨_,value⟩
    · omega
    · exact value
  exact ⟨a,b,c,d,{
    width_five := hw5
    source := hx
    q61 := entry
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    model62 := q62raw
    model63 := q63raw
    model64 := q64raw
    model65 := q65raw
    later65 := ⟨v,A,B,C,D,late⟩
    xsix := xsix
    azero := azero
    czero := czero
    q62 := q62raw.trans r62
    q63 := q63raw.trans r63
    q64 := q64raw.trans r64
    q65 := q65
    cut65_four := late.trace.acut.symm.trans Azero }⟩

theorem caps_phase61_fourteen_six_seven_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (hx : x.val=6 ∨ x.val=7)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,14,x.val]) :
    (rows.getD (base+61) []).take 5=[7,6,8,14,6] ∧
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 ∧
      (rows.getD (base+65) []).take 4=[5,13,8,10] ∧
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase61_fourteen_six_seven_profile
    width rows hc base hb x hx entry
  have q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,6] := by
    simpa only [p.xsix] using p.q61
  exact ⟨q61,p.acut.symm.trans p.azero,p.ccut.symm.trans p.czero,
    p.q65,p.cut65_four⟩

theorem caps_phase61_fourteen_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,14,7]) : False := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase61_fourteen_six_seven_profile
    width rows hc base hb (7 : Fin 19) (Or.inr rfl) entry
  have impossible := p.xsix
  change (7 : Nat)=6 at impossible
  omega

#print axioms caps_phase61_fourteen_six_seven_profile
#print axioms caps_phase61_fourteen_six_seven_values
#print axioms caps_phase61_fourteen_seven_excluded
end W20ScalarT240.Terminal61FourteenSixSeven
