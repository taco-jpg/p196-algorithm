import Lean
import P196.W20ScalarT240.Terminal69OneTwoSmallPositiveAlgebra
import P196.W20ScalarT240.Terminal69OneTwoNoSixteenActual

namespace W20ScalarT240.Terminal69OneTwoSmallPositive
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc
private abbrev actual_forward := p19669TwoNoSixteenForward

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 11) (a b c d : Fin 2) : Prop where
  prior : Terminal69OneTwoNoSixteen.ActualProfile rows base
  xval : x.val=(rows.getD (base+69) []).getD 4 0
  xpos : 1≤x.val
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,2,x.val]
  q70 : (rows.getD (base+70) []).take 5=row70 x a
  q71 : (rows.getD (base+71) []).take 5=row71 x a b
  q72 : (rows.getD (base+72) []).take 5=row72 x a b c
  q73 : (rows.getD (base+73) []).take 4=row73 x a b c d
  selected : Result x a b c d

theorem caps_phase69_one_two_small_positive_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,2])
    (range : 1≤(rows.getD (base+69) []).getD 4 0 ∧
      (rows.getD (base+69) []).getD 4 0≤10) :
    ∃ x : Fin 11, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have prior := Terminal69OneTwoNoSixteen.caps_phase69_one_two_profile
    width rows hc base hb entry
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  let x0 := (rows.getD (base+69) []).getD 4 0
  have xr : 1≤x0 ∧ x0≤10 := range
  let x : Fin 11 := ⟨x0,by omega⟩
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,2,x.val] := by
    rw [take_succ_getD _ 4 (by rw [ports69.1]; omega),entry] <;> rfl
  obtain ⟨a,acut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+70) []).take 5=
    (step 69 ((rows.getD (base+69) []).take 5) a.val).take 5 at out69
  have q70raw : (rows.getD (base+70) []).take 5=row70 x a := by
    simpa only [q69,row70] using out69
  obtain ⟨b,bcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+71) []).take 5=
    (step 70 ((rows.getD (base+70) []).take 5) b.val).take 5 at out70
  have q71raw : (rows.getD (base+71) []).take 5=row71 x a b := by
    simpa only [q70raw,row71] using out70
  obtain ⟨c,ccut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+72) []).take 5=
    (step 71 ((rows.getD (base+71) []).take 5) c.val).take 5 at out71
  have q72raw : (rows.getD (base+72) []).take 5=row72 x a b c := by
    simpa only [q71raw,row72] using out71
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 5 (by decide) hw5 4 (by decide)
  change (rows.getD (base+73) []).take 4=
    (step 72 ((rows.getD (base+72) []).take 5) d.val).take 4 at out72
  have q73raw : (rows.getD (base+73) []).take 4=row73 x a b c d := by
    simpa only [q72raw,row73] using out72
  have model : (row73 x a b c d).getD 2 0∈[13,15] := by
    have h := prior.third73
    rw [take_value _ _ 4 2 (by decide) q73raw] at h
    exact h
  exact ⟨x,a,b,c,d,{
    prior := prior
    xval := rfl
    xpos := xr.1
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := q69
    q70 := q70raw
    q71 := q71raw
    q72 := q72raw
    q73 := q73raw
    selected := certificate x a b c d xr.1 model }⟩

theorem caps_phase69_one_two_small_positive_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,2])
    (range : 1≤(rows.getD (base+69) []).getD 4 0 ∧
      (rows.getD (base+69) []).getD 4 0≤10) :
    Ports ((rows.getD (base+73) []).getD 2 0)
      ((rows.getD (base+73) []).getD 3 0) := by
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase69_one_two_small_positive_profile width rows hc base hb entry range
  have h := p.selected
  change Ports ((row73 x a b c d).getD 2 0) ((row73 x a b c d).getD 3 0) at h
  rw [←take_value _ _ 4 2 (by decide) p.q73,
    ←take_value _ _ 4 3 (by decide) p.q73] at h
  exact h

#print axioms caps_phase69_one_two_small_positive_profile
#print axioms caps_phase69_one_two_small_positive_ports
end W20ScalarT240.Terminal69OneTwoSmallPositive
