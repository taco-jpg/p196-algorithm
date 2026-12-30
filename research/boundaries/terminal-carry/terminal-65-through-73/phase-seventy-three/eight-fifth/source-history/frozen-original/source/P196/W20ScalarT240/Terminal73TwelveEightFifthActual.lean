import Lean
import P196.W20ScalarT240.Terminal73TwelveEightFifthAlgebra
import P196.W20ScalarT240.Terminal73TwelveFourClosedActual
import P196.W20ScalarT240.Terminal73TwelveIncomingActual
import P196.W20ScalarT240.Terminal0SixFourthReturn

namespace W20ScalarT240.Terminal73TwelveEightFifth
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196TwelvePortsValue
private abbrev take_succ_getD := p196TwelvePortsTakeSucc
private abbrev actual_edge := p196TwelvePortsEdge
private abbrev actual_cut := p196TwelvePortsCut

private theorem crop (q p : List Nat) (n k : Nat) (hk : k≤n)
    (h : q.take n=p) : q.take k=p.take k := by
  simpa only [List.take_take,Nat.min_eq_left hk] using congrArg (List.take k) h

structure LateActualProfile (width : Nat) (rows : List (List Nat)) (base q : Nat)
    (c d e f g : Fin 2) : Prop where
  width5 : 5≤width
  ccut : c.val=H rows base 75 5
  dcut : d.val=H rows base 76 5
  ecut : e.val=H rows base 77 4
  fcut : f.val=H rows base 78 4
  gcut : g.val=H rows base 79 4
  q75 : (Q rows base 75).take 5=[10,10,11,14,q]
  q76 : (Q rows base 76).take 5=late76 q c
  q77 : (Q rows base 77).take 4=late77 q c d
  q78 : (Q rows base 78).take 4=late78 q c d e
  q79 : (Q rows base 79).take 4=late79 q c d e f
  qnext : (rows.getD ((base+80)%240) []).take 4=late80 q c d e f g
  cut75_four : H rows base 75 4=0
  cut76_four : H rows base 76 4=1
  cut77_three : H rows base 77 3=0
  cut79_three : H rows base 79 3=1
  gate : LateGate q c d e f g

/-- This actual tail begins at75. It assumes no invented73 prefix or carry. -/
theorem caps_phase75_twelve_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (q : Nat)
    (entry75 : (Q rows base 75).take 5=[10,10,11,14,q])
    (entry76 : (Q rows base 76).take 4=[1,2,4,9])
    (entry77 : (Q rows base 77).take 3=[3,6,14])
    (entry78 : (Q rows base 78).take 3=[7,13,8])
    (entry79 : (Q rows base 79).take 3=[8,11,12])
    (entryNext : (rows.getD ((base+80)%240) []).take 3=[17,3,6])
    (zero75 : H rows base 75 4=0) (one76 : H rows base 76 4=1)
    (zero77 : H rows base 77 3=0) (one79 : H rows base 79 3=1) :
    ∃ c d e f g : Fin 2, LateActualProfile width rows base q c d e f g := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  obtain ⟨c,ccut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q76 : (Q rows base 76).take 5=late76 q c := by
    simpa only [entry75,late76] using out75
  obtain ⟨d,dcut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q77 : (Q rows base 77).take 4=late77 q c d := by
    simpa only [q76,late77] using out76
  obtain ⟨e,ecut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q78 : (Q rows base 78).take 4=late78 q c d e := by
    simpa only [q77,late78] using out77
  obtain ⟨f,fcut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q79 : (Q rows base 79).take 4=late79 q c d e f := by
    simpa only [q78,late79] using out78
  obtain ⟨g,gcut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 4 (by decide) hw4
  have qnext : (rows.getD ((base+80)%240) []).take 4=late80 q c d e f g := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g.val edge79).2
    change (rows.getD ((base+80)%240) []).take 4=
      step 79 ((Q rows base 79).take 4) g.val at image
    have cropped := congrArg (List.take 4) image
    simpa only [List.take_take,Nat.min_self,q79,late80] using cropped
  have rec75 := actual_cut width rows hc (base+75) (by omega) 4 hw5 _ entry75 c ccut
  have rec76 := actual_cut width rows hc (base+76) (by omega) 4 hw5 _ q76 d dcut
  have rec77 := actual_cut width rows hc (base+77) (by omega) 3 hw4 _ q77 e ecut
  have rec79 := actual_cut width rows hc (base+79) (by omega) 3 hw4 _ q79 g gcut
  change H rows base 75 4=(q+c.val)/10 at rec75
  change H rows base 76 4=((late76 q c).getD 4 0+d.val)/10 at rec76
  change H rows base 77 3=((late77 q c d).getD 3 0+e.val)/10 at rec77
  change H rows base 79 3=((late79 q c d e f).getD 3 0+g.val)/10 at rec79
  have shape76 : (late76 q c).take 4=[1,2,4,9] :=
    (crop _ _ 5 4 (by decide) q76).symm.trans entry76
  have shape77 : (late77 q c d).take 3=[3,6,14] :=
    (crop _ _ 4 3 (by decide) q77).symm.trans entry77
  have shape78 : (late78 q c d e).take 3=[7,13,8] :=
    (crop _ _ 4 3 (by decide) q78).symm.trans entry78
  have shape79 : (late79 q c d e f).take 3=[8,11,12] :=
    (crop _ _ 4 3 (by decide) q79).symm.trans entry79
  have shapeNext : (late80 q c d e f g).take 3=[17,3,6] :=
    (crop _ _ 4 3 (by decide) qnext).symm.trans entryNext
  let nextValue := (rows.getD ((base+80)%240) []).getD 3 0
  have portsNext := edge_ports width ((base+80)%240) _ _
    (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
  have actualNext : (rows.getD ((base+80)%240) []).take 4=[17,3,6,nextValue] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 3 ++ [nextValue] :=
        take_succ_getD _ 3 (by rw [portsNext.1]; omega)
      _ = [17,3,6,nextValue] := by rw [entryNext]
  have nextBound : nextValue≤18 := portsNext.2.2.1 nextValue
    (List.mem_of_mem_take (by rw [actualNext]; simp))
  have cover := Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined
    width rows hc base hb hw4 nextValue nextBound actualNext
  have nextMember : nextValue∈[0,1,2,10,11] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact cover
  have nextEqual : nextValue=(late80 q c d e f g).getD 3 0 :=
    take_value _ _ 4 3 (by decide) qnext
  have allowed : (late80 q c d e f g).getD 3 0∈[0,1,2,10,11] := by
    rw [←nextEqual]
    exact nextMember
  have gate : LateGate q c d e f g :=
    ⟨rec75.symm.trans zero75,rec76.symm.trans one76,
      rec77.symm.trans zero77,rec79.symm.trans one79,
      shape76,shape77,shape78,shape79,shapeNext,allowed⟩
  exact ⟨c,d,e,f,g,{
    width5 := hw5
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    q75 := entry75
    q76 := q76
    q77 := q77
    q78 := q78
    q79 := q79
    qnext := qnext
    cut75_four := zero75
    cut76_four := one76
    cut77_three := zero77
    cut79_three := one79
    gate := gate }⟩

theorem caps_phase75_twelve_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry75 : (Q rows base 75).take 5=[10,10,11,14,9])
    (entry76 : (Q rows base 76).take 4=[1,2,4,9])
    (entry77 : (Q rows base 77).take 3=[3,6,14])
    (entry78 : (Q rows base 78).take 3=[7,13,8])
    (entry79 : (Q rows base 79).take 3=[8,11,12])
    (entryNext : (rows.getD ((base+80)%240) []).take 3=[17,3,6])
    (zero75 : H rows base 75 4=0) (one76 : H rows base 76 4=1)
    (zero77 : H rows base 77 3=0) (one79 : H rows base 79 3=1) : False := by
  obtain ⟨c,d,e,f,g,p⟩ := caps_phase75_twelve_late_profile
    width rows hc base hb 9 entry75 entry76 entry77 entry78 entry79 entryNext
    zero75 one76 zero77 one79
  exact late_nine_closed c d e f g p.gate

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e f g : Fin 2) : Prop where
  prior : Terminal73TwelveFourClosed.ActualProfile width rows base
  incoming : ∃ u : Fin 2, ∃ z : Fin 19, ∃ a69 b70 c71 d72 : Fin 2,
    ∃ w72 x72 : Fin 19, ∃ a72 b72 : Fin 2,
      Terminal73TwelveIncoming.IncomingProfile
        width rows base u z a69 b70 c71 d72 w72 x72 a72 b72
  late : LateActualProfile width rows base 8 c d e f g
  xval : x.val=(Q rows base 73).getD 4 0
  acut : a.val=H rows base 73 5
  bcut : b.val=H rows base 74 5
  xvalues : x.val=9 ∨ x.val=14
  aone : a.val=1
  bzero : b.val=0
  czero : c.val=0
  cut73_five : H rows base 73 5=1
  cut74_four : H rows base 74 4=0
  cut74_five : H rows base 74 5=0
  cut75_five : H rows base 75 5=0
  q73 : (Q rows base 73).take 5=[11,12,12,8,x.val]
  q74 : (Q rows base 74).take 5=[4,6,5,18,9]
  q75 : (Q rows base 75).take 5=[10,10,11,14,8]
  q76 : (Q rows base 76).take 5=[1,2,4,9,17]
  q77 : (Q rows base 77).take 4=[3,6,14,7]
  q78 : (Q rows base 78).take 4=[7,13,8,15+e.val]
  q79 : (Q rows base 79).take 4=[8,11,12,14+e.val]
  qnext : (rows.getD ((base+80)%240) []).take 4=[17,3,6,10+e.val]
  paired : (e.val=0 ∧ g.val=1) ∨ (e.val=1 ∧ g.val=0)
  tail_selected : TailSelected c d e f g
  incoming72_fourth : (Q rows base 72).getD 3 0=4 ∨ (Q rows base 72).getD 3 0=13
  incoming72_fifth : (Q rows base 72).getD 4 0=4 ∨ (Q rows base 72).getD 4 0=13

theorem caps_phase73_twelve_eight_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,8]) :
    ∃ x : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base x a b c d e f g := by
  have triple : (Q rows base 73).take 3=[11,12,12] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using
      congrArg (List.take 3) entry
  have prior := Terminal73TwelveFourClosed.caps_phase73_twelve_eight_profile
    width rows hc base hb triple
  have incoming := Terminal73TwelveIncoming.caps_phase73_twelve_incoming_profile
    width rows hc base hb triple
  have actualEight : (Q rows base 73).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) entry
  have incomingRows :
      ((Q rows base 72).getD 3 0=4 ∨ (Q rows base 72).getD 3 0=13) ∧
      ((Q rows base 72).getD 4 0=4 ∨ (Q rows base 72).getD 4 0=13) := by
    obtain ⟨u,z,a69,b70,c71,d72,w72,x72,a72,b72,ip⟩ := incoming
    constructor
    · simpa only [ip.wval] using ip.fourth72
    · simpa only [ip.xval] using (ip.eight_inverse actualEight)
  obtain ⟨w,A,B,C,D,E,F,G,old⟩ := prior.prior.prior
  have wEight : w.val=8 := old.prior.wval.trans actualEight
  have aOne : A.val=1 := old.prior.acut.trans prior.cut73_four
  have ew : w=(8 : Fin 19) := Fin.ext wEight
  have ea : A=(1 : Fin 2) := Fin.ext aOne
  subst w A
  have old74 := old.prior.q74
  change (Q rows base 74).take 4=[4,6,5,18] at old74
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  have ports74 := edge_ports width (base+74) _ _
    (actual_edge width rows hc (base+74) (by omega))
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  let x0 := (Q rows base 73).getD 4 0
  let p := (Q rows base 74).getD 4 0
  let q := (Q rows base 75).getD 4 0
  have raw73 : (Q rows base 73).take 5=[11,12,12,8,x0] := by
    calc
      _ = (Q rows base 73).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports73.1]; omega)
      _ = [11,12,12,8,x0] := by rw [entry]
  have xb : x0≤18 := ports73.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw73]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q73 : (Q rows base 73).take 5=[11,12,12,8,x.val] := raw73
  have raw74 : (Q rows base 74).take 5=[4,6,5,18,p] := by
    calc
      _ = (Q rows base 74).take 4 ++ [p] :=
        take_succ_getD _ 4 (by rw [ports74.1]; omega)
      _ = [4,6,5,18,p] := by rw [old74]
  have pb : p≤18 := ports74.2.2.1 p
    (List.mem_of_mem_take (by rw [raw74]; simp))
  have raw75 : (Q rows base 75).take 5=[10,10,11,14,q] := by
    calc
      _ = (Q rows base 75).take 4 ++ [q] :=
        take_succ_getD _ 4 (by rw [ports75.1]; omega)
      _ = [10,10,11,14,q] := by rw [old.q75]
  obtain ⟨a,acut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have image73 : (Q rows base 74).take 5=
      (step 73 [11,12,12,8,x.val] a.val).take 5 := by
    simpa only [q73] using out73
  have image74 : p=x.val%10+(x.val+a.val)%10 := by
    calc
      p = ((step 73 [11,12,12,8,x.val] a.val).take 5).getD 4 0 :=
        take_value _ _ 5 4 (by decide) image73
      _ = x.val%10+(x.val+a.val)%10 := source73_coordinate x.val a.val
  obtain ⟨b,bcut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have image74Full : (Q rows base 75).take 5=
      (step 74 [4,6,5,18,p] b.val).take 5 := by
    simpa only [raw74] using out74
  have image75 : q=(p+1)%10+8+(p+b.val)/10 := by
    calc
      q = ((step 74 [4,6,5,18,p] b.val).take 5).getD 4 0 :=
        take_value _ _ 5 4 (by decide) image74Full
      _ = (p+1)%10+8+(p+b.val)/10 :=
        source74_coordinate p b.val pb (Nat.le_of_lt_succ b.isLt)
  have rec73 := actual_cut width rows hc (base+73) (by omega) 4 hw5 _ q73 a acut
  change H rows base 73 4=(x.val+a.val)/10 at rec73
  have source : (x.val+a.val)/10=1 := rec73.symm.trans prior.cut73_four
  have rec74 := actual_cut width rows hc (base+74) (by omega) 4 hw5 _ raw74 b bcut
  change H rows base 74 4=(p+b.val)/10 at rec74
  obtain ⟨c,d,e,f,g,late⟩ := caps_phase75_twelve_late_profile
    width rows hc base hb q raw75 old.q76 old.q77 old.q78 old.q79 old.qnext
    old.cut75_four old.cut76_four old.cut77_three old.cut79_three
  have notNine : q≠9 := by
    intro hq
    have gateNine : LateGate 9 c d e f g := by
      simpa only [hq] using late.gate
    exact late_nine_closed c d e f g gateNine
  have selected := early_selected x.val p q a.val b.val c.val
    (Nat.le_of_lt_succ x.isLt) pb
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    source image74 image75 late.gate.1 notNine
  rcases selected with ⟨values,a1,p9,b0,q8⟩
  have late8 : LateActualProfile width rows base 8 c d e f g := by
    simpa only [q8] using late
  have tail := tail_eight_selected c d e f g late8.gate
  rcases tail with ⟨c0,paired,r76,r77,r78,r79,rnext⟩
  have q74 : (Q rows base 74).take 5=[4,6,5,18,9] := by
    simpa only [p9] using raw74
  have cut74 : H rows base 74 4=0 := by
    rw [p9,b0] at rec74
    exact rec74
  exact ⟨x,a,b,c,d,e,f,g,{
    prior := prior
    incoming := incoming
    late := late8
    xval := rfl
    acut := acut
    bcut := bcut
    xvalues := values
    aone := a1
    bzero := b0
    czero := c0
    cut73_five := acut.symm.trans a1
    cut74_four := cut74
    cut74_five := bcut.symm.trans b0
    cut75_five := late8.ccut.symm.trans c0
    q73 := q73
    q74 := q74
    q75 := late8.q75
    q76 := late8.q76.trans r76
    q77 := late8.q77.trans r77
    q78 := late8.q78.trans r78
    q79 := late8.q79.trans r79
    qnext := late8.qnext.trans rnext
    paired := paired
    tail_selected := ⟨c0,paired,r76,r77,r78,r79,rnext⟩
    incoming72_fourth := incomingRows.1
    incoming72_fifth := incomingRows.2 }⟩

theorem caps_phase73_twelve_eight_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,8]) :
    (Q rows base 73).getD 4 0∈[9,14] := by
  obtain ⟨x,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_twelve_eight_fifth_profile width rows hc base hb entry
  rw [←p.xval]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact p.xvalues

theorem caps_phase73_twelve_eight_future_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,12,8]) :
    ∃ e g : Fin 2,
      H rows base 77 4=e.val ∧ H rows base 79 4=g.val ∧
      ((e.val=0 ∧ g.val=1) ∨ (e.val=1 ∧ g.val=0)) ∧
      (Q rows base 78).take 4=[7,13,8,15+e.val] ∧
      (Q rows base 79).take 4=[8,11,12,14+e.val] ∧
      (rows.getD ((base+80)%240) []).take 4=[17,3,6,10+e.val] := by
  obtain ⟨x,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_twelve_eight_fifth_profile width rows hc base hb entry
  exact ⟨e,g,p.late.ecut.symm,p.late.gcut.symm,p.paired,p.q78,p.q79,p.qnext⟩

theorem caps_phase73_twelve_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    (Q rows base 73).getD 4 0∈[9,14] := by
  have p := Terminal73TwelveFourClosed.caps_phase73_twelve_eight_profile
    width rows hc base hb entry
  exact caps_phase73_twelve_eight_fifth_values width rows hc base hb p.q73

#print axioms caps_phase75_twelve_late_profile
#print axioms caps_phase75_twelve_nine_excluded
#print axioms caps_phase73_twelve_eight_fifth_profile
#print axioms caps_phase73_twelve_eight_fifth_values
#print axioms caps_phase73_twelve_eight_future_ports
#print axioms caps_phase73_twelve_fifth_values
end W20ScalarT240.Terminal73TwelveEightFifth
