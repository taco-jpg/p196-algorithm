import Lean
import P196.W20ScalarT240.Terminal65SeventeenTwoThreeFutureAlgebra
import P196.W20ScalarT240.Terminal61SixFourFourthActual
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.Terminal73SeventeenEighteenClosedActual

namespace W20ScalarT240.Terminal65SeventeenTwoThreeFuture
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196SeventeenTwoThreeEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196SeventeenTwoThreeEdge
elab "p196SeventeenTwoThreePhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.phase_lt)
private abbrev phase_lt := p196SeventeenTwoThreePhase
elab "p196SeventeenTwoThreeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196SeventeenTwoThreeValue
elab "p196SeventeenTwoThreeTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196SeventeenTwoThreeTakeSucc
elab "p196SeventeenTwoThreeCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196SeventeenTwoThreeCut

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (w : Fin 19) (e : Fin 2) (x : Fin 19) : Prop where
  prior65 : ∃ r : Fin 19, ∃ a b c d : Fin 2,
    Terminal65SeventeenClean.ActualProfile rows base r a b c d
  prior69 : ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
    Terminal69Third.ActualProfile rows base u z a b c d
  width_five : 5≤width
  q65 : (Q rows base 65).take 4=[5,17,17,2+m.val]
  q68four : (Q rows base 68).take 4=[3,18,5,6+2*m.val]
  wval : w.val=(Q rows base 68).getD 4 0
  ecut : e.val=H rows base 68 5
  q68 : (Q rows base 68).take 5=[3,18,5,6+2*m.val,w.val]
  image69 : (Q rows base 69).take 4=
    (step 68 [3,18,5,6+2*m.val,w.val] e.val).take 4
  cut68_link : H rows base 68 4=(w.val+e.val)/10
  xval : x.val=(Q rows base 69).getD 3 0
  q69 : (Q rows base 69).take 4=[12,14,11+2*m.val,x.val]
  cut69_three : H rows base 69 3=0
  cut71_three : H rows base 71 3=m.val
  cut69_link : H rows base 69 3=(x.val+H rows base 69 4)/10
  fourth_lower : 6+2*m.val≤x.val
  fourth_upper : x.val≤9
  selected : SourcePort m.val x.val

theorem caps_phase65_seventeen_two_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m : Fin 2) (entry : (Q rows base 65).take 4=[5,17,17,2+m.val]) :
    ∃ w : Fin 19, ∃ e : Fin 2, ∃ x : Fin 19,
      ActualProfile width rows base m w e x := by
  have entry3 : (Q rows base 65).take 3=[5,17,17] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨r,a,b,c,d,prior⟩ :=
    Terminal65SeventeenClean.caps_phase65_seventeen_seventeen_clean_profile
      width rows hc base hb entry3
  have rval : r.val=2+m.val :=
    prior.prior.trace.wval.trans (take_value _ _ 4 3 (by decide) entry)
  have selected := clean_ports m r.val a.val c.val _ rval prior.selected
  have cone : c=(1 : Fin 2) := Fin.ext selected.2.1
  have q68four : (Q rows base 68).take 4=[3,18,5,6+2*m.val] := by
    have cases : m.val=0 ∨ m.val=1 := by have bound := m.isLt; omega
    rcases cases with h0 | h1
    · have rtwo : r=(2 : Fin 19) := Fin.ext (by omega)
      have aone : a=(1 : Fin 2) := Fin.ext (by omega)
      have fixed : (Q rows base 68).take 4=[3,18,5,6] :=
        prior.prior.trace.q68.trans
          (by simpa only [rtwo,aone,cone] using clean_row68_two b)
      simpa only [h0] using fixed
    · have rthree : r=(3 : Fin 19) := Fin.ext (by omega)
      have azero : a=(0 : Fin 2) := Fin.ext (by omega)
      have fixed : (Q rows base 68).take 4=[3,18,5,8] :=
        prior.prior.trace.q68.trans
          (by simpa only [rthree,azero,cone] using clean_row68_three b)
      simpa only [h1] using fixed
  obtain ⟨u,z,A,B,C,D,later⟩ := prior.prior.later69
  have mode : u.val=1 := later.ucut.trans prior.prior.cut69two
  have zmodel : (Q rows base 69).getD 2 0=
      (Terminal65SeventeenFourth.row69 17 r a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) prior.prior.trace.q69
  have zval : z.val=11+2*m.val :=
    later.zval.trans (zmodel.trans selected.2.2)
  have azero : A.val=0 := later.acut.trans prior.cut69_three_zero
  have cval : C.val=m.val :=
    third_ports m u.val z.val A.val C.val mode zval azero later.selected.1
  have cut71 : H rows base 71 3=m.val := later.ccut.symm.trans cval
  have q69three : (Q rows base 69).take 3=[12,14,11+2*m.val] := by
    simpa only [mode,zval] using later.q69
  have hw5 := caps_width_five width rows hc
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc _ (phase_lt base 68 hb (by decide)))
  have index4 : 4<(Q rows base 68).length := by
    rw [ports68.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  let w0 := (Q rows base 68).getD 4 0
  have q68wide : (Q rows base 68).take 5=[3,18,5,6+2*m.val,w0] := by
    rw [take_succ_getD _ 4 index4,q68four]
    rfl
  have wb : w0≤18 := ports68.2.2.1 w0
    (List.mem_of_mem_take (by rw [q68wide]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q68 : (Q rows base 68).take 5=[3,18,5,6+2*m.val,w.val] := q68wide
  obtain ⟨e,ecut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide)
    5 (by decide) hw5 4 (by decide)
  have image69 : (Q rows base 69).take 4=
      (step 68 [3,18,5,6+2*m.val,w.val] e.val).take 4 := by
    simpa only [q68] using out68
  have cut68 : H rows base 68 4=(w.val+e.val)/10 :=
    actual_cut width rows hc (base+68) (phase_lt base 68 hb (by decide))
      4 hw5 _ q68 e ecut
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  have index3 : 3<(Q rows base 69).length := by
    rw [ports69.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5
  let x0 := (Q rows base 69).getD 3 0
  have q69wide : (Q rows base 69).take 4=[12,14,11+2*m.val,x0] := by
    rw [take_succ_getD _ 3 index3,q69three]
    rfl
  have xb : x0≤18 := ports69.2.2.1 x0
    (List.mem_of_mem_take (by rw [q69wide]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q69 : (Q rows base 69).take 4=[12,14,11+2*m.val,x.val] := q69wide
  have cut69 : H rows base 69 3=(x.val+H rows base 69 4)/10 :=
    highCarryAt_eq (Q rows base 69) (scalarCarry (base+69)) 3 index3
  have upper : x.val≤9 := by
    have zero := prior.cut69_three_zero
    change H rows base 69 3=0 at zero
    omega
  have imageValue : (Q rows base 69).getD 3 0=
      ((step 68 [3,18,5,6+2*m.val,w.val] e.val).take 4).getD 3 0 :=
    take_value _ _ 4 3 (by decide) image69
  have lower : 6+2*m.val≤x.val := by
    change 6+2*m.val≤(Q rows base 69).getD 3 0
    rw [imageValue]
    exact moving68_lower m w.val e.val (Nat.le_of_lt_succ w.isLt)
      (Nat.le_of_lt_succ e.isLt)
  exact ⟨w,e,x,{
    prior65 := ⟨r,a,b,c,d,prior⟩
    prior69 := ⟨u,z,A,B,C,D,later⟩
    width_five := hw5
    q65 := entry
    q68four := q68four
    wval := rfl
    ecut := ecut
    q68 := q68
    image69 := image69
    cut68_link := cut68
    xval := rfl
    q69 := q69
    cut69_three := prior.cut69_three_zero
    cut71_three := cut71
    cut69_link := cut69
    fourth_lower := lower
    fourth_upper := upper
    selected := source_ports m x.val lower upper }⟩

structure Late69Profile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (x : Nat) (a b c d : Fin 2) : Prop where
  prior69 : ∃ u : Fin 2, ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal69Third.ActualProfile rows base u z A B C D
  later73 : ∃ z : Fin 19, ∃ A B C : Fin 2,
    Terminal73ThirdLower.ActualProfile width rows base z A B C
  width_four : 4≤width
  q69 : (Q rows base 69).take 4=[12,14,11+2*m.val,x]
  source_port : SourcePort m.val x
  cut69_three : H rows base 69 3=0
  cut71_three : H rows base 71 3=m.val
  acut : a.val=H rows base 69 4
  bcut : b.val=H rows base 70 4
  ccut : c.val=H rows base 71 4
  dcut : d.val=H rows base 72 4
  q70 : (Q rows base 70).take 4=row70 m.val x a
  q71 : (Q rows base 71).take 4=row71 m.val x a b
  q72 : (Q rows base 72).take 4=row72 m.val x a b c
  q73 : (Q rows base 73).take 3=row73 m.val x a b c d
  source_link : (x+a.val)/10=0
  middle_link : ((row71 m.val x a b).getD 3 0+c.val)/10=m.val
  lower73 : 11≤(Q rows base 73).getD 2 0
  not_seventeen : (Q rows base 73).getD 2 0≠17
  selected : FinalPort m.val x a.val ((Q rows base 73).getD 2 0)

theorem caps_phase69_fourteen_small_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m : Fin 2) (x : Nat)
    (entry : (Q rows base 69).take 4=[12,14,11+2*m.val,x])
    (sourcePort : SourcePort m.val x) :
    ∃ a b c d : Fin 2, Late69Profile width rows base m x a b c d := by
  obtain ⟨u,z,A0,B0,C0,D0,old⟩ :=
    Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have second : (Q rows base 69).getD 1 0=14 :=
    take_value _ _ 4 1 (by decide) entry
  have oldSecond : (Q rows base 69).getD 1 0=10+4*u.val :=
    take_value _ _ 3 1 (by decide) old.q69
  have mode : u.val=1 := by omega
  have zval : z.val=11+2*m.val :=
    old.zval.trans (take_value _ _ 4 2 (by decide) entry)
  have oldModes : A0.val=0 ∧ C0.val=m.val := by
    have hm := m.isLt
    have ha := A0.isLt
    have hc0 := C0.isLt
    have formula := old.selected.1
    omega
  have cut69zero : H rows base 69 3=0 := old.acut.symm.trans oldModes.1
  have cut71mode : H rows base 71 3=m.val := old.ccut.symm.trans oldModes.2
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨a,acut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide)
    4 (by decide) hw4 4 (by decide)
  have q70 : (Q rows base 70).take 4=row70 m.val x a := by
    simpa only [entry,row70] using out69
  obtain ⟨b,bcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide)
    4 (by decide) hw4 4 (by decide)
  have q71 : (Q rows base 71).take 4=row71 m.val x a b := by
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide)
    4 (by decide) hw4 4 (by decide)
  have q72 : (Q rows base 72).take 4=row72 m.val x a b c := by
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide)
    4 (by decide) hw4 3 (by decide)
  have q73 : (Q rows base 73).take 3=row73 m.val x a b c d := by
    simpa only [q72,row73] using out72
  have cut69 : H rows base 69 3=(x+a.val)/10 :=
    actual_cut width rows hc (base+69) (phase_lt base 69 hb (by decide))
      3 hw4 _ entry a acut
  have source : (x+a.val)/10=0 := cut69.symm.trans cut69zero
  have cut71 : H rows base 71 3=
      ((row71 m.val x a b).getD 3 0+c.val)/10 :=
    actual_cut width rows hc (base+71) (phase_lt base 71 hb (by decide))
      3 hw4 _ q71 c ccut
  have middle : ((row71 m.val x a b).getD 3 0+c.val)/10=m.val :=
    cut71.symm.trans cut71mode
  obtain ⟨z73,A73,B74,C75,lowerProfile⟩ :=
    Terminal73ThirdLower.caps_phase73_third_lower_profile width rows hc base hb
  have lower : 11≤(Q rows base 73).getD 2 0 := by
    simpa only [lowerProfile.zval] using lowerProfile.lower
  have banned := Terminal73SeventeenEighteenClosed.caps_phase73_third_not_seventeen_eighteen
    width rows hc base hb
  have not17 : (Q rows base 73).getD 2 0≠17 := by
    intro h17
    exact banned (by simp only [h17,List.mem_cons,List.not_mem_nil,or_false])
  have value73 : (Q rows base 73).getD 2 0=
      (row73 m.val x a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q73
  have modelLower : 11≤(row73 m.val x a b c d).getD 2 0 := by
    simpa only [value73] using lower
  have modelNot17 : (row73 m.val x a b c d).getD 2 0≠17 := by
    simpa only [value73] using not17
  have modelSelection := certificate69 m x a b c d sourcePort
    source middle modelLower modelNot17
  have selected : FinalPort m.val x a.val ((Q rows base 73).getD 2 0) := by
    simpa only [←value73] using modelSelection
  exact ⟨a,b,c,d,{
    prior69 := ⟨u,z,A0,B0,C0,D0,old⟩
    later73 := ⟨z73,A73,B74,C75,lowerProfile⟩
    width_four := hw4
    q69 := entry
    source_port := sourcePort
    cut69_three := cut69zero
    cut71_three := cut71mode
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    source_link := source
    middle_link := middle
    lower73 := lower
    not_seventeen := not17
    selected := selected }⟩

structure LateProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (w : Fin 19) (e : Fin 2) (x : Fin 19)
    (a b c d : Fin 2) : Prop where
  prior : ActualProfile width rows base m w e x
  late69 : Late69Profile width rows base m x.val a b c d

theorem caps_phase65_seventeen_two_three_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m : Fin 2) (entry : (Q rows base 65).take 4=[5,17,17,2+m.val]) :
    ∃ w : Fin 19, ∃ e : Fin 2, ∃ x : Fin 19, ∃ a b c d : Fin 2,
      LateProfile width rows base m w e x a b c d := by
  obtain ⟨w,e,x,p⟩ :=
    caps_phase65_seventeen_two_three_profile width rows hc base hb m entry
  obtain ⟨a,b,c,d,late⟩ := caps_phase69_fourteen_small_late_profile
    width rows hc base hb m x.val p.q69 p.selected
  exact ⟨w,e,x,a,b,c,d,⟨p,late⟩⟩

#print axioms caps_phase65_seventeen_two_three_profile
#print axioms caps_phase69_fourteen_small_late_profile
#print axioms caps_phase65_seventeen_two_three_late_profile
end W20ScalarT240.Terminal65SeventeenTwoThreeFuture
