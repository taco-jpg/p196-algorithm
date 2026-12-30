import Lean
import P196.W20ScalarT240.Terminal69OneTwoTwoAlgebra
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual

namespace W20ScalarT240.Terminal69OneTwoTwo
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196SeventyThreeFourteenTakeValue
elab "p19669TwoTwoForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_forward)
private abbrev actual_forward := p19669TwoTwoForward

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  prior : ∃ v : Fin 19, ∃ A B C D : Fin 2,
    Terminal69OneFourth.ActualProfile rows base v A B C D
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,2,2]
  q70 : (rows.getD (base+70) []).take 5=row70 a
  q71 : (rows.getD (base+71) []).take 5=row71 a b
  q72 : (rows.getD (base+72) []).take 5=row72 a b c
  q73 : (rows.getD (base+73) []).take 4=row73 a b c d
  not14 : (rows.getD (base+73) []).getD 2 0≠14
  selected : Result a b c d

theorem caps_phase69_one_two_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,2,2]) :
    ∃ a b c d : Fin 2, ActualProfile rows base a b c d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have head69 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤5)]
      using congrArg (List.take 3) entry
  obtain ⟨v,A,B,C,D,prior⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb head69
  obtain ⟨a,acut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+70) []).take 5=
    (step 69 ((rows.getD (base+69) []).take 5) a.val).take 5 at out69
  have q70raw : (rows.getD (base+70) []).take 5=row70 a := by
    simpa only [entry,row70] using out69
  obtain ⟨b,bcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+71) []).take 5=
    (step 70 ((rows.getD (base+70) []).take 5) b.val).take 5 at out70
  have q71raw : (rows.getD (base+71) []).take 5=row71 a b := by
    simpa only [q70raw,row71] using out70
  obtain ⟨c,ccut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+72) []).take 5=
    (step 71 ((rows.getD (base+71) []).take 5) c.val).take 5 at out71
  have q72raw : (rows.getD (base+72) []).take 5=row72 a b c := by
    simpa only [q71raw,row72] using out71
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 5 (by decide) hw5 4 (by decide)
  change (rows.getD (base+73) []).take 4=
    (step 72 ((rows.getD (base+72) []).take 5) d.val).take 4 at out72
  have q73raw : (rows.getD (base+73) []).take 4=row73 a b c d := by
    simpa only [q72raw,row73] using out72
  have no14 := Terminal73FourteenClosed.caps_phase73_third_ne_fourteen
    width rows hc base hb
  have modelNo14 : (row73 a b c d).getD 2 0≠14 := by
    intro h
    exact no14 ((take_value _ _ 4 2 (by decide) q73raw).trans h)
  exact ⟨a,b,c,d,{
    prior := ⟨v,A,B,C,D,prior⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := entry
    q70 := q70raw
    q71 := q71raw
    q72 := q72raw
    q73 := q73raw
    not14 := no14
    selected := certificate a b c d modelNo14 }⟩

theorem caps_phase69_one_two_two_seventy_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,2,2]) :
    (rows.getD (base+73) []).take 3=[11,12,13] ∧
      (rows.getD (base+73) []).getD 3 0∈[12,13,14] := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase69_one_two_two_profile width rows hc base hb entry
  have q73 : (rows.getD (base+73) []).take 4=
      [11,12,13,12+2*a.val+c.val] := p.q73.trans p.selected.2.2.2.2
  have sum := p.selected.1
  have ha : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have hc' : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have possibilities : 12+2*a.val+c.val=12 ∨
      12+2*a.val+c.val=13 ∨ 12+2*a.val+c.val=14 := by omega
  constructor
  · simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) q73
  · rw [take_value _ _ 4 3 (by decide) q73]
    change 12+2*a.val+c.val∈[12,13,14]
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using possibilities

#print axioms caps_phase69_one_two_two_profile
#print axioms caps_phase69_one_two_two_seventy_three
end W20ScalarT240.Terminal69OneTwoTwo
