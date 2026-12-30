import P196.W20ScalarT240.Terminal73FifteenLateRefinedAlgebra
import P196.W20ScalarT240.Terminal73FifteenThirteenSixteenClosedActual

namespace W20ScalarT240.Terminal73FifteenLateRefined
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i
private abbrev take_value := p196FifteenEighteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
    intro hq i
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih (fun y hy => hq y (by simp [hy])) i

private theorem actual_bound (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) (i : Nat) :
    (rows.getD t []).getD i 0≤18 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  exact getD_bound _ ports.2.2.1 i

private theorem coefficient_transport (q model : List Nat) (r i : Nat)
    (hi : i<r) (image : q.take r=model.take r) :
    q.getD i 0=model.getD i 0 := by
  have actual := take_value q (model.take r) r i hi image
  have modeled := take_value model (model.take r) r i hi rfl
  exact actual.trans modeled.symm

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x u72 : Fin 19) (B C D E F G a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u v w r y z t : Nat) : Prop where
  prior : Terminal73FifteenThirteenSixteenClosed.ActualProfile
    width rows base x u72 B C D E F G a72 a73 b74 c75 d76 e77
  f78cut : f78.val=H rows base 78 4
  g79cut : g79.val=H rows base 79 4
  uval : u=(Q rows base 74).getD 4 0
  vval : v=(Q rows base 75).getD 4 0
  wval : w=(Q rows base 76).getD 4 0
  rval : r=(Q rows base 77).getD 3 0
  yval : y=(Q rows base 78).getD 3 0
  zval : z=(Q rows base 79).getD 3 0
  tval : t=(rows.getD ((base+80)%240) []).getD 3 0
  q74 : (Q rows base 74).take 5=[4,6,12,8,u]
  q75 : (Q rows base 75).take 5=[10,10,9,11,v]
  q76 : (Q rows base 76).take 5=[1,2,0,4,w]
  q77 : (Q rows base 77).take 4=[3,2,4,r]
  q78 : (Q rows base 78).take 4=[7,4,8,y]
  q79 : (Q rows base 79).take 4=[8,11,12,z]
  qnext : (rows.getD ((base+80)%240) []).take 4=[17,3,6,t]
  oldC : C.val=1
  oldE : E.val=0
  oldF : F.val=1
  oldG : G.val=1
  source_port : SourcePort x.val a73.val c75.val r
  late_port : LatePort r e77.val g79.val
  next_cover : t=0 ∨ t=1 ∨ t=2 ∨ t=10 ∨ t=11
  image73 : u=(x.val+1)%10+(x.val+a73.val)%10
  image74 : v=u%10+(8+(u+b74.val)/10)%10
  image75 : w=(v+1)%10+(v+c75.val)%10
  image76 : r=w%10+(4+(w+d76.val)/10)%10
  image77 : y=r%10+(r+e77.val)%10
  image78 : z=y%10+9
  image79 : t=(z+1)%10+(z+g79.val)%10
  link75 : (v+c75.val)/10=1
  link77 : (r+e77.val)/10=0
  link78 : (y+f78.val)/10=1
  link79 : (z+g79.val)/10=1

theorem caps_phase73_fifteen_late_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15]) :
    ∃ x u72 : Fin 19, ∃ B C D E F G a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u v w r y z t : Nat,
      ActualProfile width rows base x u72 B C D E F G a72 a73 b74 c75 d76 e77
        f78 g79 u v w r y z t := by
  obtain ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,prior⟩ :=
    Terminal73FifteenThirteenSixteenClosed.caps_phase73_fifteen_thirteen_refined_profile
      width rows hc base hb entry
  have p := prior.prior
  have hw6 := p.width6
  have hw5 : 5≤width := by omega
  have hw4 : 4≤width := by omega
  have ab : a73.val≤1 := Nat.le_of_lt_succ a73.isLt
  have bb : b74.val≤1 := Nat.le_of_lt_succ b74.isLt
  have cb : c75.val≤1 := Nat.le_of_lt_succ c75.isLt
  have db : d76.val≤1 := Nat.le_of_lt_succ d76.isLt
  have eb : e77.val≤1 := Nat.le_of_lt_succ e77.isLt
  have Cb : C.val≤1 := Nat.le_of_lt_succ C.isLt
  have Eb : E.val≤1 := Nat.le_of_lt_succ E.isLt
  have Fb : F.val≤1 := Nat.le_of_lt_succ F.isLt
  let u := (Q rows base 74).getD 4 0
  let v := (Q rows base 75).getD 4 0
  let w := (Q rows base 76).getD 4 0
  let r := (Q rows base 77).getD 3 0
  have wb : w≤18 := actual_bound width rows hc (base+76) (by omega) 4
  have rb : r≤18 := actual_bound width rows hc (base+77) (by omega) 3
  have ports74 := edge_ports width (base+74) _ _
    (actual_edge width rows hc (base+74) (by omega))
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have ports76 := edge_ports width (base+76) _ _
    (actual_edge width rows hc (base+76) (by omega))
  have ports77 := edge_ports width (base+77) _ _
    (actual_edge width rows hc (base+77) (by omega))
  have q74four : (Q rows base 74).take 4=[4,6,12,8] := p.prior.q74
  have q75four : (Q rows base 75).take 4=[10,10,9,11] :=
    p.prior.q75.trans p.prior.selected.2.1
  have q76four : (Q rows base 76).take 4=[1,2,0,3+C.val] :=
    p.prior.q76.trans p.prior.selected.2.2.1
  have q77three : (Q rows base 77).take 3=[3,2,3+C.val] :=
    p.prior.q77.trans p.prior.selected.2.2.2.1
  have q74 : (Q rows base 74).take 5=[4,6,12,8,u] := by
    calc
      _ = (Q rows base 74).take 4++[u] :=
        take_succ_getD _ 4 (by rw [ports74.1]; omega)
      _ = _ := by rw [q74four]
  have q75 : (Q rows base 75).take 5=[10,10,9,11,v] := by
    calc
      _ = (Q rows base 75).take 4++[v] :=
        take_succ_getD _ 4 (by rw [ports75.1]; omega)
      _ = _ := by rw [q75four]
  have q76raw : (Q rows base 76).take 5=[1,2,0,3+C.val,w] := by
    calc
      _ = (Q rows base 76).take 4++[w] :=
        take_succ_getD _ 4 (by rw [ports76.1]; omega)
      _ = _ := by rw [q76four]
  have q77raw : (Q rows base 77).take 4=[3,2,3+C.val,r] := by
    calc
      _ = (Q rows base 77).take 3++[r] :=
        take_succ_getD _ 3 (by rw [ports77.1]; omega)
      _ = _ := by rw [q77three]
  have image73 : u=(x.val+1)%10+(x.val+a73.val)%10 := by
    have out := p.q74
    unfold Terminal73FifteenThirteenFifth.row74 at out
    have value := coefficient_transport _ _ 5 4 (by decide) out
    exact value.trans (coordinate73 x.val a73.val)
  have image74 : v=u%10+(8+(u+b74.val)/10)%10 := by
    have out := p.q75
    unfold Terminal73FifteenThirteenFifth.row75 at out
    rw [←p.q74,q74] at out
    have value := coefficient_transport _ _ 5 4 (by decide) out
    exact value.trans (coordinate74 u b74.val)
  have image75 : w=(v+1)%10+(v+c75.val)%10 := by
    have out := p.q76
    unfold Terminal73FifteenThirteenFifth.row76 at out
    rw [←p.q75,q75] at out
    have value := coefficient_transport _ _ 5 4 (by decide) out
    exact value.trans (coordinate75 v c75.val)
  have image76raw : r=w%10+(3+C.val+(w+d76.val)/10)%10 := by
    have out := p.q77
    unfold Terminal73FifteenThirteenFifth.row77 at out
    rw [←p.q76,q76raw] at out
    have value := coefficient_transport _ _ 4 3 (by decide) out
    exact value.trans (coordinate76 C w d76.val)
  have middle := middle_bounds x.val a73.val b74.val u v
    p.fifth_lower prior.fifth_upper ab bb image73 image74
  have rec75 := actual_cut width rows hc (base+75) (by omega) 4 hw5
    _ q75 c75 p.c75cut
  have link75 : C.val=(v+c75.val)/10 := p.prior.ccut.trans rec75
  have rec77 := actual_cut width rows hc (base+77) (by omega) 3 hw4
    _ q77raw e77 p.e77cut
  have link77 : E.val=(r+e77.val)/10 := p.prior.ecut.trans rec77
  have oldC : C.val=1 := by
    by_cases C0 : C.val=0
    · have E0 := Terminal73FifteenThirteenFifth.later_zero C.val E.val F.val G.val
        p.prior.selected.2.2.2.2.1 C0
      have im76 : r=w%10+(3+(w+d76.val)/10)%10 := by
        simpa only [C0,Nat.add_zero] using image76raw
      exact False.elim (zero75_impossible v c75.val d76.val e77.val w r
        middle.2.2.1 middle.2.2.2 cb db eb (link75.symm.trans C0)
        image75 im76 (link77.symm.trans E0))
    · omega
  have later := Terminal73FifteenThirteenSixteenClosed.later_one
    C.val E.val F.val G.val p.prior.selected.2.2.2.2.1 oldC
  have oldG : G.val=1 := later.1
  have q76 : (Q rows base 76).take 5=[1,2,0,4,w] := by
    simpa only [oldC] using q76raw
  have q77 : (Q rows base 77).take 4=[3,2,4,r] := by
    simpa only [oldC] using q77raw
  have image76 : r=w%10+(4+(w+d76.val)/10)%10 := by
    simpa only [oldC] using image76raw
  have rlower : 4≤r := by
    rw [image76]
    exact fourth77_lower w d76.val wb db
  obtain ⟨eactual,eactualCut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have ee : eactual=e77 := Fin.ext (eactualCut.trans p.e77cut.symm)
  subst eactual
  let y := r%10+(r+e77.val)%10
  have q78raw : (Q rows base 78).take 4=[7,4,8+E.val,y] := by
    simpa only [q77,step77_literal r e77.val E.val Eb link77,y] using out77
  have yval : y=(Q rows base 78).getD 3 0 :=
    (take_value _ _ 4 3 (by decide) q78raw).symm
  have yb : y≤18 := by
    rw [yval]
    exact actual_bound width rows hc (base+78) (by omega) 3
  obtain ⟨f78,f78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have fb : f78.val≤1 := Nat.le_of_lt_succ f78.isLt
  have rec78 := actual_cut width rows hc (base+78) (by omega) 3 hw4
    _ q78raw f78 f78cut
  have link78 : F.val=(y+f78.val)/10 := p.prior.fcut.trans rec78
  let z := y%10+(8+E.val+F.val)%10
  have q79raw : (Q rows base 79).take 4=
      [8,11,12+E.val+(8+E.val+F.val)/10,z] := by
    simpa only [q78raw,step78_literal E.val y f78.val F.val Eb Fb link78,z] using out78
  have zval : z=(Q rows base 79).getD 3 0 :=
    (take_value _ _ 4 3 (by decide) q79raw).symm
  obtain ⟨g79,g79actual,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 4 (by decide) hw4
  have g79cut : g79.val=H rows base 79 4 := g79actual
  have gb : g79.val≤1 := Nat.le_of_lt_succ g79.isLt
  have rec79 := actual_cut width rows hc (base+79) (by omega) 3 hw4
    _ q79raw g79 g79cut
  have link79 : G.val=(z+g79.val)/10 := p.prior.gcut.trans rec79
  have oldE : E.val=0 := by
    by_cases E1 : E.val=1
    · have F1 : F.val=1 := later.2 E1
      have zimage : z=y%10 := by
        change y%10+(8+E.val+F.val)%10=y%10
        rw [E1,F1]
      have corner := one78_corner y z f78.val g79.val yb fb gb
        (link78.symm.trans F1) zimage (link79.symm.trans oldG)
      have literal78 : (Q rows base 78).take 4=[7,4,9,9] := by
        simpa only [E1,corner.1] using q78raw
      exact False.elim
        (Terminal73FifteenThirteenSixteenClosed.caps_shifted78_nine_nine_excluded
          width rows hc base hb hw4 literal78
          (f78cut.symm.trans corner.2.1) (g79cut.symm.trans corner.2.2))
    · omega
  have q78 : (Q rows base 78).take 4=[7,4,8,y] := by
    simpa only [oldE,Nat.add_zero] using q78raw
  have third79 : 12+E.val+(8+E.val+F.val)/10=12 := by omega
  have q79 : (Q rows base 79).take 4=[8,11,12,z] := by
    simpa only [third79] using q79raw
  have image78 : z=y%10+(8+F.val)%10 := by
    simpa only [oldE,Nat.add_zero] using
      (rfl : z=y%10+(8+E.val+F.val)%10)
  let t := (z+1)%10+(z+g79.val)%10
  have qnext : (rows.getD ((base+80)%240) []).take 4=[17,3,6,t] := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g79.val edge79).2
    change (rows.getD ((base+80)%240) []).take 4=
      step 79 ((Q rows base 79).take 4) g79.val at image
    simpa only [q79,step79_literal z g79.val (link79.symm.trans oldG),t] using image
  have tval : t=(rows.getD ((base+80)%240) []).getD 3 0 :=
    (take_value _ _ 4 3 (by decide) qnext).symm
  have tb : t≤18 := by
    rw [tval]
    exact actual_bound width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)) 3
  have cover := Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined
    width rows hc base hb hw4 t tb qnext
  have selected := late_selected r e77.val f78.val g79.val y z t F.val
    rlower rb eb fb gb Fb (link77.symm.trans oldE) rfl link78 image78
    (link79.symm.trans oldG) rfl cover
  have oldF : F.val=1 := selected.1
  have rcover : r=5 ∨ r=7 ∨ r=8 := by
    rcases selected.2 with ⟨r5,h⟩ | ⟨r7,h⟩ | ⟨r8,h⟩
    · exact Or.inl r5
    · exact Or.inr (Or.inl r7)
    · exact Or.inr (Or.inr r8)
  have source := source_selected x.val a73.val b74.val c75.val d76.val u v w r
    p.fifth_lower prior.fifth_upper ab bb cb db image73 image74
    (link75.symm.trans oldC) image75 image76 rcover
  have finalImage78 : z=y%10+9 := by simpa only [oldF] using image78
  exact ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,f78,g79,u,v,w,r,y,z,t,{
    prior := prior
    f78cut := f78cut
    g79cut := g79cut
    uval := rfl
    vval := rfl
    wval := rfl
    rval := rfl
    yval := yval
    zval := zval
    tval := tval
    q74 := q74
    q75 := q75
    q76 := q76
    q77 := q77
    q78 := q78
    q79 := q79
    qnext := qnext
    oldC := oldC
    oldE := oldE
    oldF := oldF
    oldG := oldG
    source_port := source
    late_port := selected.2
    next_cover := cover
    image73 := image73
    image74 := image74
    image75 := image75
    image76 := image76
    image77 := rfl
    image78 := finalImage78
    image79 := rfl
    link75 := link75.symm.trans oldC
    link77 := link77.symm.trans oldE
    link78 := link78.symm.trans oldF
    link79 := link79.symm.trans oldG }⟩

theorem caps_phase73_fifteen_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15]) :
    (Q rows base 73).getD 4 0=10 ∨ (Q rows base 73).getD 4 0=11 ∨
    (Q rows base 73).getD 4 0=12 ∨ (Q rows base 73).getD 4 0=13 ∨
    (Q rows base 73).getD 4 0=15 := by
  obtain ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,f78,g79,u,v,w,r,y,z,t,p⟩ :=
    caps_phase73_fifteen_late_refined_profile width rows hc base hb entry
  have values := source_values x.val a73.val c75.val r p.source_port
  simpa only [p.prior.prior.xval] using values

theorem caps_phase73_fifteen_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15])
    (fourteen : (Q rows base 73).getD 4 0=14) : False := by
  have values := caps_phase73_fifteen_fifth_values width rows hc base hb entry
  rcases values with x10 | x11 | x12 | x13 | x15 <;> omega

theorem caps_phase73_fifteen_late_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15]) :
    H rows base 75 4=1 ∧ H rows base 77 3=0 ∧ H rows base 78 3=1 ∧
    H rows base 79 3=1 ∧ (rows.getD ((base+80)%240) []).take 3=[17,3,6] := by
  obtain ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,f78,g79,u,v,w,r,y,z,t,p⟩ :=
    caps_phase73_fifteen_late_refined_profile width rows hc base hb entry
  refine ⟨p.prior.prior.prior.ccut.symm.trans p.oldC,
    p.prior.prior.prior.ecut.symm.trans p.oldE,
    p.prior.prior.prior.fcut.symm.trans p.oldF,
    p.prior.prior.prior.gcut.symm.trans p.oldG,?_⟩
  have cropped := congrArg (List.take 3) p.qnext
  simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using cropped

#print axioms caps_phase73_fifteen_late_refined_profile
#print axioms caps_phase73_fifteen_fifth_values
#print axioms caps_phase73_fifteen_fourteen_excluded
#print axioms caps_phase73_fifteen_late_cuts
end W20ScalarT240.Terminal73FifteenLateRefined
