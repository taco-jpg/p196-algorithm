import P196.W20ScalarT240.Terminal73FourteenFourthFutureAlgebra
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.Terminal73PairFrom72Actual
import P196.W20ScalarT240.Terminal0ThirdCover
import P196.W20ScalarT240.LatePrefixBoundary

namespace W20ScalarT240.Terminal73FourteenFourthFuture
open ColumnNormalization Terminal76Boundary ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SeventyThreeFourteenTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)
elab "p196SeventyThreeFourteenTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_succ_getD)
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

private theorem take_three_shape (q : List Nat) (hw : 3≤q.length) :
    q.take 3=[q.getD 0 0,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at hw
  | cons x xs =>
    cases xs with
    | nil => simp at hw
    | cons y ys =>
      cases ys with
      | nil => simp at hw
      | cons z zs => rfl

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f g : Fin 2) : Prop where
  width4 : 4≤width
  prior73 : ∃ z : Fin 19, ∃ d72 a73 b74 c75 e76 : Fin 2,
    Terminal73PairFrom72.ActualProfile rows base z d72 a73 b74 c75 e76
  acut : a.val=highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 4
  bcut : b.val=highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 4
  ccut : c.val=highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 4
  dcut : d.val=highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 4
  ecut : e.val=highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 3
  fcut : f.val=highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 3
  gcut : g.val=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3
  q73 : (rows.getD (base+73) []).take 4=[11,12,14,8]
  q74 : (rows.getD (base+74) []).take 4=[4,6,9,18]
  q75 : (rows.getD (base+75) []).take 4=[10,10,16,8]
  q76 : (rows.getD (base+76) []).take 4=[1,2,13,18]
  q77 : (rows.getD (base+77) []).take 3=[3,6,13]
  q78 : (rows.getD (base+78) []).take 3=[7,13,6]
  q79 : (rows.getD (base+79) []).take 3=[8,11,10]
  qnext : (rows.getD ((base+80)%240) []).take 3=[17,3,1]
  selected : a.val=1 ∧ c.val=1 ∧ e.val=0 ∧ g.val=0
  cut73three : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 3=0
  cut75three : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3=0
  cut77two : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 2=1
  cut79two : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 2=1

theorem caps_phase73_fourteen_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,14])
    (lower : 5≤(rows.getD (base+73) []).getD 3 0)
    (upper : (rows.getD (base+73) []).getD 3 0≤14) :
    ∃ a b c d e f g : Fin 2, ActualProfile width rows base a b c d e f g := by
  have hw4 : 4≤width :=
    Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤4) hw4
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤4) hw4
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  let w : Fin 19 := ⟨(rows.getD (base+73) []).getD 3 0,by omega⟩
  have q73w : (rows.getD (base+73) []).take 4=[11,12,14,w.val] := by
    calc
      _ = (rows.getD (base+73) []).take 3 ++ [w.val] :=
        take_succ_getD _ 3 (by rw [ports73.1]; omega)
      _ = [11,12,14,w.val] := by rw [entry]; rfl
  obtain ⟨z72,d72,a73,b74,c75,e76,prior73⟩ :=
    Terminal73PairFrom72.caps_phase73_pair_profile width rows hc base hb
  have old75 : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=1 :=
    prior73.ccut.symm.trans prior73.selected.2.2.2.2.2.2
  obtain ⟨a,acut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q74raw : (rows.getD (base+74) []).take 4=row74 w a := by
    simpa only [q73w,row74] using out73
  obtain ⟨b,bcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q75raw : (rows.getD (base+75) []).take 4=row75 w a b := by
    simpa only [q74raw,row75] using out74
  obtain ⟨c,ccut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q76raw : (rows.getD (base+76) []).take 4=row76 w a b c := by
    simpa only [q75raw,row76] using out75
  obtain ⟨d,dcut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 4 (by decide) hw4 3 (by decide)
  have q77raw : (rows.getD (base+77) []).take 3=row77 w a b c d := by
    simpa only [q76raw,row77] using out76
  obtain ⟨e,ecut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q78raw : (rows.getD (base+78) []).take 3=row78 w a b c d e := by
    simpa only [q77raw,row78] using out77
  obtain ⟨f,fcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 3 (by decide) hw3 3 (by decide)
  have q79raw : (rows.getD (base+79) []).take 3=row79 w a b c d e f := by
    simpa only [q78raw,row79] using out78
  obtain ⟨g,gactual,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 3 (by decide) hw3
  have gcut : g.val=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3 :=
    gactual
  have q80raw : (rows.getD ((base+80)%240) []).take 3=row80 w a b c d e f g := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g.val edge79).2
    change (rows.getD ((base+80)%240) []).take 3=
      step 79 ((rows.getD (base+79) []).take 3) g.val at image
    have cropped := congrArg (List.take 3) image
    simpa only [List.take_take,Nat.min_self,q79raw,row80] using cropped
  have rec75three := actual_cut width rows hc (base+75) (by omega) 3 hw4
    (row75 w a b) q75raw c ccut
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have idx75 : 2<(rows.getD (base+75) []).length := by rw [ports75.1]; omega
  have rec75two := highCarryAt_eq (rows.getD (base+75) [])
    (scalarCarry (base+75)) 2 idx75
  change highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 2=
    ((rows.getD (base+75) []).getD 2 0+
      highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3)/10 at rec75two
  rw [old75,take_value _ (row75 w a b) 4 2 (by decide) q75raw,rec75three] at rec75two
  have gate75 : ((row75 w a b).getD 2 0+
      ((row75 w a b).getD 3 0+c.val)/10)/10=1 := rec75two.symm
  have portsNext := edge_ports width ((base+80)%240) _ _
    (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
  have shape := take_three_shape (rows.getD ((base+80)%240) [])
    (by rw [portsNext.1]; omega)
  have head := LatePrefixBoundary.caps_next_base_head width rows hc base hb 3 (by decide)
  rw [shape] at head
  change (rows.getD ((base+80)%240) []).getD 0 0=17 at head
  rw [head] at shape
  have xb : (rows.getD ((base+80)%240) []).getD 1 0≤18 :=
    portsNext.2.2.1 _ (List.mem_of_mem_take (by rw [shape]; simp))
  have zb : (rows.getD ((base+80)%240) []).getD 2 0≤18 :=
    portsNext.2.2.1 _ (List.mem_of_mem_take (by rw [shape]; simp))
  have pairActual : (rows.getD ((base+80)%240) []).take 2=
      [17,(rows.getD ((base+80)%240) []).getD 1 0] := by
    have cropped := congrArg (List.take 2) shape
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
  have nextPair := Terminal76Boundary.caps_next_base_second width rows hc base hb hw2
    ((rows.getD ((base+80)%240) []).getD 1 0) xb pairActual
  have nextThird := Terminal0ThirdCover.caps_next_base_pair_third_cover
    width rows hc base hb hw3
    ((rows.getD ((base+80)%240) []).getD 1 0)
    ((rows.getD ((base+80)%240) []).getD 2 0) nextPair zb shape
  have pairModel : (row80 w a b c d e f g).take 2=[17,3] ∨
      (row80 w a b c d e f g).take 2=[17,12] := by
    have cropped := congrArg (List.take 2) q80raw
    have crop : (rows.getD ((base+80)%240) []).take 2=(row80 w a b c d e f g).take 2 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
    rcases nextPair with p3 | p12
    · left
      exact crop.symm.trans (by simpa only [p3] using pairActual)
    · right
      exact crop.symm.trans (by simpa only [p12] using pairActual)
  have thirdModel : (row80 w a b c d e f g).getD 2 0∈[1,6,10,15] := by
    have domain : (rows.getD ((base+80)%240) []).getD 2 0∈[1,6,10,15] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using nextThird
    rw [take_value _ (row80 w a b c d e f g) 3 2 (by decide) q80raw] at domain
    exact domain

  have selected := boundary_selection w a b c d e f g lower upper gate75 pairModel thirdModel
  rcases selected with ⟨w8,a1,c1,e0,g0,r74,r75,r76,r77,r78,r79,r80⟩
  have q73 : (rows.getD (base+73) []).take 4=[11,12,14,8] := by
    simpa only [w8] using q73w
  have rec73three := actual_cut width rows hc (base+73) (by omega) 3 hw4
    [11,12,14,w.val] q73w a acut
  change highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 3=
    (w.val+a.val)/10 at rec73three
  rw [w8,a1] at rec73three
  have cut73three : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 3=0 :=
    rec73three
  rw [r75,c1] at rec75three
  have cut75three : highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 3=0 :=
    rec75three
  have rec77two := actual_cut width rows hc (base+77) (by omega) 2 hw3
    (row77 w a b c d) q77raw e ecut
  rw [r77,e0] at rec77two
  have cut77two : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 2=1 :=
    rec77two
  have rec79two := actual_cut width rows hc (base+79) (by omega) 2 hw3
    (row79 w a b c d e f) q79raw g gcut
  rw [r79,g0] at rec79two
  have cut79two : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 2=1 :=
    rec79two
  exact ⟨a,b,c,d,e,f,g,{
    width4 := hw4
    prior73 := ⟨z72,d72,a73,b74,c75,e76,prior73⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    q73 := q73
    q74 := q74raw.trans r74
    q75 := q75raw.trans r75
    q76 := q76raw.trans r76
    q77 := q77raw.trans r77
    q78 := q78raw.trans r78
    q79 := q79raw.trans r79
    qnext := q80raw.trans r80
    selected := ⟨a1,c1,e0,g0⟩
    cut73three := cut73three
    cut75three := cut75three
    cut77two := cut77two
    cut79two := cut79two }⟩

theorem caps_phase73_fourteen_fourth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,14])
    (lower : 5≤(rows.getD (base+73) []).getD 3 0)
    (upper : (rows.getD (base+73) []).getD 3 0≤14) :
    (rows.getD (base+73) []).take 4=[11,12,14,8] ∧
    highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 4=1 ∧
    highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 4=1 ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 3=0 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3=0 ∧
    (rows.getD ((base+80)%240) []).take 3=[17,3,1] := by
  obtain ⟨a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_fourteen_fourth_profile width rows hc base hb entry lower upper
  exact ⟨p.q73,p.acut.symm.trans p.selected.1,p.ccut.symm.trans p.selected.2.1,
    p.ecut.symm.trans p.selected.2.2.1,p.gcut.symm.trans p.selected.2.2.2,p.qnext⟩

#print axioms caps_phase73_fourteen_fourth_profile
#print axioms caps_phase73_fourteen_fourth_ports
end W20ScalarT240.Terminal73FourteenFourthFuture
