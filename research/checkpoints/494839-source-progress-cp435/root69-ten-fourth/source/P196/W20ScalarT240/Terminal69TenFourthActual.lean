import Lean
import P196.W20ScalarT240.Terminal69TenFourthAlgebra
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.Terminal73SeventeenEighteenClosedActual

namespace W20ScalarT240.Terminal69TenFourth
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196TenFourthEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_edge)
private abbrev actual_edge := p196TenFourthEdge

elab "p196TenFourthForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_forward)
private abbrev actual_forward := p196TenFourthForward

elab "p196TenFourthPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.phase_lt)
private abbrev phase_lt := p196TenFourthPhase

elab "p196TenFourthValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)
private abbrev take_value := p196TenFourthValue

elab "p196TenFourthExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_succ_getD)
private abbrev take_succ_getD := p196TenFourthExtend

elab "p196TenFourthCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_cut)
private abbrev actual_cut := p196TenFourthCut

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base z : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior69 : ∃ u : Fin 2, ∃ z0 : Fin 19, ∃ A B C D : Fin 2,
    Terminal69Third.ActualProfile rows base u z0 A B C D
  later73 : ∃ z73 : Fin 19, ∃ A B C : Fin 2,
    Terminal73ThirdLower.ActualProfile width rows base z73 A B C
  zval : z=(Q rows base 69).getD 2 0
  wval : w.val=(Q rows base 69).getD 3 0
  source : z=3 ∨ z=5 ∨ z=7
  source_cut : H rows base 69 3=(if z=3 then 0 else 1)
  middle_cut : H rows base 71 3=(if z=5 then 0 else 1)
  acut : a.val=H rows base 69 4
  bcut : b.val=H rows base 70 4
  ccut : c.val=H rows base 71 4
  dcut : d.val=H rows base 72 4
  q69 : (Q rows base 69).take 4=[12,10,z,w.val]
  q70 : (Q rows base 70).take 4=row70 z w a
  q71 : (Q rows base 71).take 4=row71 z w a b
  q72 : (Q rows base 72).take 4=row72 z w a b c
  q73 : (Q rows base 73).take 3=row73 z w a b c d
  source_link : (w.val+a.val)/10=(if z=3 then 0 else 1)
  middle_link : ((row71 z w a b).getD 3 0+c.val)/10=(if z=5 then 0 else 1)
  lower73 : 11≤(Q rows base 73).getD 2 0
  upper73 : (Q rows base 73).getD 2 0≤16
  selected : Selected z w.val ((Q rows base 73).getD 2 0)

theorem caps_phase69_ten_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (source : z=3 ∨ z=5 ∨ z=7)
    (entry : (Q rows base 69).take 3=[12,10,z]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base z w a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide) (caps_width_five width rows hc)
  obtain ⟨u,z0,A,B,C,D,prior⟩ :=
    Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have z0eq : z0.val=z := prior.zval.trans (take_value _ _ 3 2 (by decide) entry)
  have modes : u.val=0 ∧ A.val=(if z=3 then 0 else 1) ∧
      C.val=(if z=5 then 0 else 1) := by
    have formula := prior.selected.1
    rw [z0eq] at formula
    have ab := A.isLt
    have cb := C.isLt
    rcases source with rfl | rfl | rfl
    · change u.val=0 ∧ A.val=0 ∧ C.val=1
      omega
    · change u.val=0 ∧ A.val=1 ∧ C.val=0
      omega
    · change u.val=0 ∧ A.val=1 ∧ C.val=1
      omega
  have cut69 : H rows base 69 3=(if z=3 then 0 else 1) :=
    prior.acut.symm.trans modes.2.1
  have cut71 : H rows base 71 3=(if z=5 then 0 else 1) :=
    prior.ccut.symm.trans modes.2.2
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  let w0 := (Q rows base 69).getD 3 0
  have raw69 : (Q rows base 69).take 4=[12,10,z,w0] := by
    calc
      _ = (Q rows base 69).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [ports69.1]; omega)
      _ = [12,10,z,w0] := by rw [entry]; rfl
  have wb : w0≤18 := ports69.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw69]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q69 : (Q rows base 69).take 4=[12,10,z,w.val] := raw69
  obtain ⟨a,acut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 4 (by decide) hw4 4 (by decide)
  have q70 : (Q rows base 70).take 4=row70 z w a := by
    change (Q rows base 70).take 4=
      (step 69 ((Q rows base 69).take 4) a.val).take 4 at out69
    simpa only [q69,row70] using out69
  obtain ⟨b,bcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 4 (by decide) hw4 4 (by decide)
  have q71 : (Q rows base 71).take 4=row71 z w a b := by
    change (Q rows base 71).take 4=
      (step 70 ((Q rows base 70).take 4) b.val).take 4 at out70
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 4 (by decide) hw4 4 (by decide)
  have q72 : (Q rows base 72).take 4=row72 z w a b c := by
    change (Q rows base 72).take 4=
      (step 71 ((Q rows base 71).take 4) c.val).take 4 at out71
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 4 (by decide) hw4 3 (by decide)
  have q73 : (Q rows base 73).take 3=row73 z w a b c d := by
    change (Q rows base 73).take 3=
      (step 72 ((Q rows base 72).take 4) d.val).take 3 at out72
    simpa only [q72,row73] using out72
  have rec69 := actual_cut width rows hc (base+69)
    (phase_lt base 69 hb (by decide)) 3 hw4 _ q69 a acut
  have first : (w.val+a.val)/10=(if z=3 then 0 else 1) :=
    rec69.symm.trans cut69
  have rec71 := actual_cut width rows hc (base+71)
    (phase_lt base 71 hb (by decide)) 3 hw4 _ q71 c ccut
  have middle : ((row71 z w a b).getD 3 0+c.val)/10=(if z=5 then 0 else 1) :=
    rec71.symm.trans cut71
  have cropped : (Q rows base 73).take 2=(row73 z w a b c d).take 2 := by
    have q := congrArg (List.take 2) q73
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using q
  have future : (row73 z w a b c d).take 2=[11,12] :=
    cropped.symm.trans prior.actual73
  obtain ⟨z73,A73,B73,C73,later⟩ :=
    Terminal73ThirdLower.caps_phase73_third_lower_profile width rows hc base hb
  have lower : 11≤(Q rows base 73).getD 2 0 := by
    simpa only [later.zval] using later.lower
  have rawUpper : (Q rows base 73).getD 2 0≤18 := by
    have bound := z73.isLt
    rw [later.zval] at bound
    omega
  have banned := Terminal73SeventeenEighteenClosed.caps_phase73_third_not_seventeen_eighteen
    width rows hc base hb
  have not17 : (Q rows base 73).getD 2 0≠17 := by
    intro h17
    exact banned (by simp only [h17,List.mem_cons,List.not_mem_nil,or_false])
  have not18 : (Q rows base 73).getD 2 0≠18 := by
    intro h18
    exact banned (by simp only [h18,List.mem_cons,List.not_mem_nil,or_false])
  have upper : (Q rows base 73).getD 2 0≤16 := by omega
  have value73 : (Q rows base 73).getD 2 0=(row73 z w a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q73
  have modelLower : 11≤(row73 z w a b c d).getD 2 0 := by
    simpa only [value73] using lower
  have modelUpper : (row73 z w a b c d).getD 2 0≤16 := by
    simpa only [value73] using upper
  have modelSelection := certificate z w a b c d source first middle future modelLower modelUpper
  have selected : Selected z w.val ((Q rows base 73).getD 2 0) := by
    simpa only [value73] using modelSelection
  exact ⟨w,a,b,c,d,{
    prior69 := ⟨u,z0,A,B,C,D,prior⟩
    later73 := ⟨z73,A73,B73,C73,later⟩
    zval := (take_value _ _ 3 2 (by decide) entry).symm
    wval := rfl
    source := source
    source_cut := cut69
    middle_cut := cut71
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    source_link := first
    middle_link := middle
    lower73 := lower
    upper73 := upper
    selected := selected }⟩

theorem caps_phase69_ten_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (source : z=3 ∨ z=5 ∨ z=7)
    (entry : (Q rows base 69).take 3=[12,10,z]) :
    Allowed z ((Q rows base 69).getD 3 0) := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase69_ten_fourth_profile width rows hc base hb z source entry
  have h := source_values _ _ _ p.selected
  simpa only [p.wval] using h

theorem caps_phase69_ten_fourth_destination
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (source : z=3 ∨ z=5 ∨ z=7)
    (entry : (Q rows base 69).take 3=[12,10,z]) :
    Selected z ((Q rows base 69).getD 3 0) ((Q rows base 73).getD 2 0) := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase69_ten_fourth_profile width rows hc base hb z source entry
  simpa only [p.wval] using p.selected

#print axioms caps_phase69_ten_fourth_profile
#print axioms caps_phase69_ten_fourth_values
#print axioms caps_phase69_ten_fourth_destination
end W20ScalarT240.Terminal69TenFourth
