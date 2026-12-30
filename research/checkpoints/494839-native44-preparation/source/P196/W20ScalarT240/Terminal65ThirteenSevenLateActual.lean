import Lean
import P196.W20ScalarT240.Terminal65SeventeenTwoThreeFutureActual
import P196.W20ScalarT240.Terminal65ThirteenSevenFourthActual

namespace W20ScalarT240.Terminal65ThirteenSevenLate
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196ThirteenSevenLateEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196ThirteenSevenLateEdge
elab "p196ThirteenSevenLatePhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.phase_lt)
private abbrev phase_lt := p196ThirteenSevenLatePhase
elab "p196ThirteenSevenLateValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196ThirteenSevenLateValue
elab "p196ThirteenSevenLateTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196ThirteenSevenLateTakeSucc
elab "p196ThirteenSevenLateCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196ThirteenSevenLateCut

def SourceCase (m w a : Nat) : Prop :=
  (m=0 ∧ ((w=3 ∧ a=0) ∨ (w=7 ∧ a=1))) ∨
  (m=1 ∧ ((w=3 ∧ a=1) ∨ (w=8 ∧ a=0)))

theorem profile_mode (w a c : Nat) (q66 q67 q68 q69 : List Nat)
    (p : Terminal65ThirteenSevenFourth.Profile w a c q66 q67 q68 q69) :
    ∃ m : Fin 2, SourceCase m.val w a ∧ c=1 ∧
      q68=[3,18,5,6+2*m.val] ∧ q69=[12,14,11+2*m.val] := by
  rcases p with ⟨source,one,h66,h67,h68,h69⟩ |
    ⟨source,one,h66,h67,h68,h69⟩
  · exact ⟨0,Or.inl ⟨rfl,source⟩,one,h68,h69⟩
  · exact ⟨1,Or.inr ⟨rfl,source⟩,one,h68,h69⟩

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (p : Fin 19) (A B C D : Fin 2) (x : Fin 19) : Prop where
  prior65 : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenSevenFourth.ActualProfile rows base w a b c d
  width_five : 5≤width
  source_case : SourceCase m.val ((Q rows base 65).getD 3 0) (H rows base 65 4)
  pval : p.val=(Q rows base 65).getD 4 0
  acut : A.val=H rows base 65 5
  bcut : B.val=H rows base 66 5
  ccut : C.val=H rows base 67 5
  dcut : D.val=H rows base 68 5
  q65 : (Q rows base 65).take 5=(Q rows base 65).take 4 ++ [p.val]
  image66 : (Q rows base 66).take 5=
    (step 65 ((Q rows base 65).take 5) A.val).take 5
  image67 : (Q rows base 67).take 5=
    (step 66 ((Q rows base 66).take 5) B.val).take 5
  image68 : (Q rows base 68).take 5=
    (step 67 ((Q rows base 67).take 5) C.val).take 5
  image69 : (Q rows base 69).take 4=
    (step 68 ((Q rows base 68).take 5) D.val).take 4
  source65_link : H rows base 65 4=(p.val+A.val)/10
  middle67_link : H rows base 67 4=
    (((Q rows base 67).take 5).getD 4 0+C.val)/10
  cut67_four : H rows base 67 4=1
  q68four : (Q rows base 68).take 4=[3,18,5,6+2*m.val]
  q68 : (Q rows base 68).take 5=
    [3,18,5,6+2*m.val,(Q rows base 68).getD 4 0]
  fifth68_bound : (Q rows base 68).getD 4 0≤18
  cut68_link : H rows base 68 4=
    ((Q rows base 68).getD 4 0+D.val)/10
  xval : x.val=(Q rows base 69).getD 3 0
  q69 : (Q rows base 69).take 4=[12,14,11+2*m.val,x.val]
  cut69_three : H rows base 69 3=0
  cut69_link : H rows base 69 3=(x.val+H rows base 69 4)/10
  fourth_lower : 6+2*m.val≤x.val
  fourth_upper : x.val≤9
  source_port : Terminal65SeventeenTwoThreeFuture.SourcePort m.val x.val

theorem caps_phase65_thirteen_seven_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 3=[5,13,7]) :
    ∃ m : Fin 2, ∃ p : Fin 19, ∃ A B C D : Fin 2, ∃ x : Fin 19,
      ColumnProfile width rows base m p A B C D x := by
  obtain ⟨w,a,b,c,d,prior⟩ :=
    Terminal65ThirteenSevenFourth.caps_phase65_thirteen_seven_fourth_profile
      width rows hc base hb entry
  obtain ⟨m,sourceCase,cone,model68,model69⟩ :=
    profile_mode _ _ _ _ _ _ _ prior.selected
  have q68four : (Q rows base 68).take 4=[3,18,5,6+2*m.val] :=
    prior.trace.q68.trans model68
  have q69three : (Q rows base 69).take 3=[12,14,11+2*m.val] :=
    prior.trace.q69.trans model69
  have sourceCaseActual :
      SourceCase m.val ((Q rows base 65).getD 3 0) (H rows base 65 4) := by
    simpa only [prior.trace.wval,prior.trace.acut] using sourceCase
  have hw5 := caps_width_five width rows hc
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have i65 : 4<(Q rows base 65).length := by
    rw [ports65.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  let p0 := (Q rows base 65).getD 4 0
  have wide65 : (Q rows base 65).take 5=[5,13,7,w.val,p0] := by
    rw [take_succ_getD _ 4 i65,prior.trace.q65]
    rfl
  have pb : p0≤18 := ports65.2.2.1 p0
    (List.mem_of_mem_take (by rw [wide65]; simp))
  let p : Fin 19 := ⟨p0,Nat.lt_succ_of_le pb⟩
  have q65 : (Q rows base 65).take 5=(Q rows base 65).take 4 ++ [p.val] :=
    take_succ_getD _ 4 i65
  have q65literal : (Q rows base 65).take 5=[5,13,7,w.val,p.val] := wide65
  obtain ⟨A,acut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide)
    5 (by decide) hw5 5 (by decide)
  obtain ⟨B,bcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide)
    5 (by decide) hw5 5 (by decide)
  obtain ⟨C,ccut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide)
    5 (by decide) hw5 5 (by decide)
  obtain ⟨D,dcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide)
    5 (by decide) hw5 4 (by decide)
  have source65 : H rows base 65 4=(p.val+A.val)/10 :=
    actual_cut width rows hc (base+65) (phase_lt base 65 hb (by decide))
      4 hw5 _ q65literal A acut
  have middle67 : H rows base 67 4=
      (((Q rows base 67).take 5).getD 4 0+C.val)/10 :=
    actual_cut width rows hc (base+67) (phase_lt base 67 hb (by decide))
      4 hw5 _ rfl C ccut
  have cut67 : H rows base 67 4=1 := prior.trace.ccut.symm.trans cone
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc _ (phase_lt base 68 hb (by decide)))
  have i68 : 4<(Q rows base 68).length := by
    rw [ports68.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have q68 : (Q rows base 68).take 5=
      [3,18,5,6+2*m.val,(Q rows base 68).getD 4 0] := by
    rw [take_succ_getD _ 4 i68,q68four]
  have wb : (Q rows base 68).getD 4 0≤18 := ports68.2.2.1 _
    (List.mem_of_mem_take (by rw [q68]; simp))
  have cut68 : H rows base 68 4=
      ((Q rows base 68).getD 4 0+D.val)/10 :=
    actual_cut width rows hc (base+68) (phase_lt base 68 hb (by decide))
      4 hw5 _ q68 D dcut
  have image69 : (Q rows base 69).take 4=
      (step 68 [3,18,5,6+2*m.val,(Q rows base 68).getD 4 0] D.val).take 4 := by
    simpa only [q68] using out68
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  have i69 : 3<(Q rows base 69).length := by
    rw [ports69.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5
  let x0 := (Q rows base 69).getD 3 0
  have q69wide : (Q rows base 69).take 4=[12,14,11+2*m.val,x0] := by
    rw [take_succ_getD _ 3 i69,q69three]
    rfl
  have xb : x0≤18 := ports69.2.2.1 x0
    (List.mem_of_mem_take (by rw [q69wide]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q69 : (Q rows base 69).take 4=[12,14,11+2*m.val,x.val] := q69wide
  have cut69 : H rows base 69 3=(x.val+H rows base 69 4)/10 :=
    highCarryAt_eq (Q rows base 69) (scalarCarry (base+69)) 3 i69
  have upper : x.val≤9 := by
    have zero := prior.cut69_three_zero
    change H rows base 69 3=0 at zero
    omega
  have value69 := take_value _ _ 4 3 (by decide) image69
  have lower : 6+2*m.val≤x.val := by
    change 6+2*m.val≤(Q rows base 69).getD 3 0
    rw [value69]
    exact Terminal65SeventeenTwoThreeFuture.moving68_lower
      m _ D.val wb (Nat.le_of_lt_succ D.isLt)
  exact ⟨m,p,A,B,C,D,x,{
    prior65 := ⟨w,a,b,c,d,prior⟩
    width_five := hw5
    source_case := sourceCaseActual
    pval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q65 := q65
    image66 := out65
    image67 := out66
    image68 := out67
    image69 := out68
    source65_link := source65
    middle67_link := middle67
    cut67_four := cut67
    q68four := q68four
    q68 := q68
    fifth68_bound := wb
    cut68_link := cut68
    xval := rfl
    q69 := q69
    cut69_three := prior.cut69_three_zero
    cut69_link := cut69
    fourth_lower := lower
    fourth_upper := upper
    source_port := Terminal65SeventeenTwoThreeFuture.source_ports m x.val lower upper }⟩

structure LateProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (p : Fin 19) (A B C D : Fin 2) (x : Fin 19) : Prop where
  prior : ColumnProfile width rows base m p A B C D x
  late69 : ∃ E F G H : Fin 2,
    Terminal65SeventeenTwoThreeFuture.Late69Profile width rows base m x.val E F G H

theorem caps_phase65_thirteen_seven_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 3=[5,13,7]) :
    ∃ m : Fin 2, ∃ p : Fin 19, ∃ A B C D : Fin 2, ∃ x : Fin 19,
      LateProfile width rows base m p A B C D x := by
  obtain ⟨m,p,A,B,C,D,x,column⟩ :=
    caps_phase65_thirteen_seven_column_profile width rows hc base hb entry
  have late := Terminal65SeventeenTwoThreeFuture.caps_phase69_fourteen_small_late_profile
    width rows hc base hb m x.val column.q69 column.source_port
  exact ⟨m,p,A,B,C,D,x,⟨column,late⟩⟩

#print axioms profile_mode
#print axioms caps_phase65_thirteen_seven_column_profile
#print axioms caps_phase65_thirteen_seven_late_profile
end W20ScalarT240.Terminal65ThirteenSevenLate
