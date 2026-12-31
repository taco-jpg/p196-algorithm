import P196.W20ScalarT240.Terminal69FiveSeventhThirteenReturnAlgebra
import P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedActual
import P196.W20ScalarT240.Terminal76OneSixthNextFifthElevenClosedActual

namespace W20ScalarT240.Terminal69FiveSeventhThirteenReturn
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveThirteenImageValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedActual
    `W20ScalarT240.Terminal69FiveSeventhColumnRefined.image_value)

abbrev Q := Terminal69FiveSeventhColumnRefined.Q
abbrev H := Terminal69FiveSeventhColumnRefined.H
abbrev LateProfile := Terminal69FiveSeventhColumnRefined.LateColumnProfile
private abbrev image_value := p196FiveThirteenImageValue
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink
private abbrev actual_edge := p196SeventySixOneNextEdge

/-- The prior late and early objects share z0, p2, and all their original
carry witnesses. The six new cuts are 76cut7,77cut6,78cut6,79cut6 and the
wrapped 0cut6,1cut5. No source or inlet is selected independently. -/
structure ReturnColumns (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (w72e t73 p74 z75 : Nat) (J72 J73 J74 J75 : Fin 2)
    (p2 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (u76 r77 s78 t79 n0 w1 : Nat) (J76 J77 J78 J79 K0 L1 : Fin 2) : Prop where
  prior : LateProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
    A73 U74 V75 A76 B77 C78 D79 D72 C72
    w72e t73 p74 z75 J72 J73 J74 J75
  early : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
    p2 z0 y1 J0 J1 J2 J3 J4 A0 A1
  width_nine : 9≤width
  source72_nine : w72e=9
  late_shape : t73=15+J72.val ∧ A73.val=1 ∧ u74s=2 ∧ v75s=4 ∧
    V75.val=0 ∧ n76=9 ∧ p74=11+2*J72.val+J73.val ∧
    z75=4+2*J72.val+J73.val
  future_shape : A76.val=1 ∧ v77=11 ∧ B77.val=0 ∧ v78=2 ∧
    v79=4 ∧ D79.val=1 ∧ z0=10
  uvalue : u76=(Q rows base 76).getD 6 0
  rvalue : r77=(Q rows base 77).getD 5 0
  svalue : s78=(Q rows base 78).getD 5 0
  tvalue : t79=(Q rows base 79).getD 5 0
  nvalue : n0=(Q rows (nextBase base) 0).getD 5 0
  wvalue : w1=(Q rows (nextBase base) 1).getD 4 0
  bounds : u76≤18 ∧ r77≤18 ∧ s78≤18 ∧ t79≤18 ∧ n0≤18 ∧ w1≤18
  J76cut : J76.val=H rows base 76 7
  J77cut : J77.val=H rows base 77 6
  J78cut : J78.val=H rows base 78 6
  J79cut : J79.val=H rows base 79 6
  K0cut : K0.val=H rows (nextBase base) 0 6
  L1cut : L1.val=H rows (nextBase base) 1 5
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,4,z75]
  q76 : (Q rows base 76).take 7=[1,2,0,4,1,9,u76]
  q77 : (Q rows base 77).take 6=[3,2,4,5,11,r77]
  q78 : (Q rows base 78).take 6=[7,4,8,11,2,s78]
  q79 : (Q rows base 79).take 6=[8,11,12,10,4,t79]
  qnext : (Q rows (nextBase base) 0).take 6=[17,3,6,1,10,n0]
  q1 : (Q rows (nextBase base) 1).take 5=[11,9,7,2,w1]
  q2 : (Q rows (nextBase base) 2).take 4=[3,9,15,4]
  forward75 : (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) J75.val).take 7
  forward76 : (Q rows base 77).take 6=
    (step 76 ((Q rows base 76).take 7) J76.val).take 6
  forward77 : (Q rows base 78).take 6=
    (step 77 ((Q rows base 77).take 6) J77.val).take 6
  forward78 : (Q rows base 79).take 6=
    (step 78 ((Q rows base 78).take 6) J78.val).take 6
  forward79 : (Q rows (nextBase base) 0).take 6=
    step 79 ((Q rows base 79).take 6) J79.val
  forward0 : (Q rows (nextBase base) 1).take 5=
    (step 0 ((Q rows (nextBase base) 0).take 6) K0.val).take 5
  forward1 : (Q rows (nextBase base) 2).take 5=
    (step 1 ((Q rows (nextBase base) 1).take 5) L1.val).take 5
  link76 : A76.val=(u76+J76.val)/10
  link77 : B77.val=(r77+J77.val)/10
  link78 : C78.val=(s78+J78.val)/10
  link79 : D79.val=(t79+J79.val)/10
  link0 : A0.val=(n0+K0.val)/10
  link1 : A1.val=(w1+L1.val)/10
  image75 : u76=seventh76 z75 J75.val
  image76 : r77=sixth77 u76 J76.val
  image77 : s78=sixth78 r77 J77.val
  image78 : t79=sixth79 s78 J78.val
  image79 : n0=nextSixth t79 J79.val
  image0 : w1=firstFifth n0 K0.val
  seventh76_formula : u76=2*z75+J75.val
  seventh76_bounds : 8≤u76 ∧ u76≤15
  late_bounds : s78≤9 ∧ t79≤12
  next_sixth : n0≤5 ∨ n0=9
  first_fifth : w1≤6
  first_cut : A1.val=0
  early_selected : y1=2 ∧ p2=4

theorem profile_return_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (w72e t73 p74 z75 : Nat) (J72 J73 J74 J75 : Fin 2)
    (p2 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (old : LateProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      w72e t73 p74 z75 J72 J73 J74 J75)
    (early : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1)
    (w72nine : w72e=9) :
    ∃ u76 r77 s78 t79 n0 w1 : Nat, ∃ J76 J77 J78 J79 K0 L1 : Fin 2,
      ReturnColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        w72e t73 p74 z75 J72 J73 J74 J75
        p2 y1 J0 J1 J2 J3 J4 A0 A1
        u76 r77 s78 t79 n0 w1 J76 J77 J78 J79 K0 L1 := by
  have hw7 : 7≤width := by omega
  have hw6 : 6≤width := by omega
  have hw5 : 5≤width := by omega
  have image72 : t73=Terminal69FiveSeventhColumnRefined.seventh73 9 J72.val := by
    simpa only [w72nine] using old.image72
  obtain ⟨td,aone,u2,v4,vzero,n9,rformula,pformula,zformula⟩ :=
    late_thirteen J72.val J73.val J74.val t73 p74 z75
      u74s v75s n76 v77 A73.val V75.val A76.val
      (Nat.le_of_lt_succ J72.isLt) (Nat.le_of_lt_succ J73.isLt)
      (Nat.le_of_lt_succ J74.isLt)
      image72 old.image73 old.image74 old.link73 old.incoming
  have zb : 4≤z75 ∧ z75≤7 := by
    have db := J72.isLt
    have eb := J73.isLt
    omega
  have q75 : (Q rows base 75).take 7=[10,10,9,11,10,4,z75] := by
    simpa only [v4] using old.q75
  have flow := old.prior.prior.prior
  have q76six : (Q rows base 76).take 6=[1,2,0,4,1,9] := by
    simpa only [n9] using flow.q76
  let u76 := (Q rows base 76).getD 6 0
  have ext76 := actual_extend width rows hc base hb 76 6
    (by decide) hw7 [1,2,0,4,1,9] q76six
  have q76 : (Q rows base 76).take 7=[1,2,0,4,1,9,u76] := ext76.1
  have ub : u76≤18 := ext76.2
  have image75 : u76=seventh76 z75 J75.val := by
    have out := old.forward75
    rw [q75] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image75_seventh z75 J75.val)
  have selected76 := seventh76_bounds z75 J75.val u76 zb
    (Nat.le_of_lt_succ J75.isLt) image75
  let r77 := (Q rows base 77).getD 5 0
  have ext77 := actual_extend width rows hc base hb 77 5
    (by decide) hw6 [3,2,4,5,v77] flow.q77
  have q77raw : (Q rows base 77).take 6=[3,2,4,5,v77,r77] := ext77.1
  have rb : r77≤18 := ext77.2
  obtain ⟨J76,J76cut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide)
    7 (by decide) hw7 6 (by decide)
  change J76.val=H rows base 76 7 at J76cut
  change (Q rows base 77).take 6=
    (step 76 ((Q rows base 76).take 7) J76.val).take 6 at out76
  have image76 : r77=sixth77 u76 J76.val := by
    have out := out76
    rw [q76] at out
    exact (image_value _ _ 6 5 (by decide) out).trans
      (image76_sixth u76 J76.val)
  obtain ⟨J77,J77cut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide)
    6 (by decide) hw6 6 (by decide)
  change J77.val=H rows base 77 6 at J77cut
  change (Q rows base 78).take 6=
    (step 77 ((Q rows base 77).take 6) J77.val).take 6 at out77
  have rec76 := actual_link width rows hc base hb 76 6 (by decide) hw7
  change H rows base 76 6=(u76+H rows base 76 7)/10 at rec76
  rw [←J76cut] at rec76
  have link76 : A76.val=(u76+J76.val)/10 := flow.acut.trans rec76
  have rec77 := actual_link width rows hc base hb 77 5 (by decide) hw6
  change H rows base 77 5=(r77+H rows base 77 6)/10 at rec77
  rw [←J77cut] at rec77
  have link77 : B77.val=(r77+J77.val)/10 := flow.bcut.trans rec77
  have zero_low : A76.val=0 → B77.val=0 := by
    intro zero
    have ten : v77=10 := by rw [zero] at rformula; exact rformula
    exact flow_ten_low v77 v78 v79 z0 B77.val C78.val D79.val flow.selected ten
  have a76one : A76.val=1 := source76_high u76 J76.val r77 J77.val
    A76.val B77.val selected76.2 (Nat.le_of_lt_succ J76.isLt)
    (Nat.le_of_lt_succ J77.isLt) (Nat.le_of_lt_succ A76.isLt)
    link76 image76 link77 zero_low
  have v77eleven : v77=11 := by rw [a76one] at rformula; exact rformula
  have not_eleven := Terminal76OneSixthNextFifthElevenClosed.columns_not_eleven
    width rows hc base hb n76 v77 v78 v79 z0 A76 B77 C78 D79 flow
  obtain ⟨b77zero,v78two,v79four,d79one,z10⟩ :=
    flow_eleven_not_eleven v77 v78 v79 z0 B77.val C78.val D79.val
      flow.selected v77eleven not_eleven
  have q77 : (Q rows base 77).take 6=[3,2,4,5,11,r77] := by
    simpa only [v77eleven] using q77raw
  have q78five : (Q rows base 78).take 5=[7,4,8,11,2] := by
    simpa only [v78two] using flow.q78
  let s78 := (Q rows base 78).getD 5 0
  have ext78 := actual_extend width rows hc base hb 78 5
    (by decide) hw6 [7,4,8,11,2] q78five
  have q78 : (Q rows base 78).take 6=[7,4,8,11,2,s78] := ext78.1
  have sb : s78≤18 := ext78.2
  have image77 : s78=sixth78 r77 J77.val := by
    have out := out77
    rw [q77] at out
    exact (image_value _ _ 6 5 (by decide) out).trans
      (image77_sixth r77 J77.val)
  obtain ⟨J78,J78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide)
    6 (by decide) hw6 6 (by decide)
  change J78.val=H rows base 78 6 at J78cut
  change (Q rows base 79).take 6=
    (step 78 ((Q rows base 78).take 6) J78.val).take 6 at out78
  let t79 := (Q rows base 79).getD 5 0
  have image78 : t79=sixth79 s78 J78.val := by
    have out := out78
    rw [q78] at out
    exact (image_value _ _ 6 5 (by decide) out).trans
      (image78_sixth s78 J78.val sb (Nat.le_of_lt_succ J78.isLt))
  have rec78 := actual_link width rows hc base hb 78 5 (by decide) hw6
  change H rows base 78 5=(s78+H rows base 78 6)/10 at rec78
  rw [←J78cut] at rec78
  have link78 : C78.val=(s78+J78.val)/10 := flow.ccut.trans rec78
  have q79five : (Q rows base 79).take 5=[8,11,12,10,4] := by
    simpa only [v79four] using flow.q79
  have ht79 : base+79<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ports79 := edge_ports width (base+79) _ _ (actual_edge width rows hc _ ht79)
  have length79 : (Q rows base 79).length=width := ports79.1
  have q79 : (Q rows base 79).take 6=[8,11,12,10,4,t79] := by
    have raw : (Q rows base 79).take 6=(Q rows base 79).take 5++[t79] :=
      take_succ_getD (Q rows base 79) 5 (by rw [length79]; omega)
    exact raw.trans (congrArg (fun xs : List Nat => xs++[t79]) q79five)
  have tb : t79≤18 := ports79.2.2.1 t79
    (List.mem_of_mem_take (by rw [q79]; simp))
  obtain ⟨J79,J79cut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 6 (by decide) hw6
  change J79.val=H rows base 79 6 at J79cut
  have out79 := (ActualPrefixForward.partial_edge_forward 79 _ _ J79.val edge79).2
  change (Q rows (nextBase base) 0).take 6=
    step 79 ((Q rows base 79).take 6) J79.val at out79
  have rec79 : H rows base 79 5=
      ((Q rows base 79).getD 5 0+H rows base 79 6)/10 :=
    highCarryAt_eq (Q rows base 79) (scalarCarry (base+79)) 5
      (by rw [length79]; omega)
  change H rows base 79 5=(t79+H rows base 79 6)/10 at rec79
  rw [←J79cut] at rec79
  have link79 : D79.val=(t79+J79.val)/10 := flow.dcut.trans rec79
  have hbnext := nextBase_allowed base hb
  have qnextfive : (Q rows (nextBase base) 0).take 5=[17,3,6,1,10] := by
    simpa only [z10] using early.source5
  let n0 := (Q rows (nextBase base) 0).getD 5 0
  have ext0 := actual_extend width rows hc (nextBase base) hbnext 0 5
    (by decide) hw6 [17,3,6,1,10] qnextfive
  have qnext : (Q rows (nextBase base) 0).take 6=[17,3,6,1,10,n0] := ext0.1
  have nb : n0≤18 := ext0.2
  have image79 : n0=nextSixth t79 J79.val := by
    have out := out79
    rw [q79] at out
    exact (take_value _ _ 6 5 (by decide) out).trans
      (image79_sixth t79 J79.val)
  have selected_return := return_sixth_small_or_nine
    u76 J76.val r77 J77.val s78 J78.val t79 J79.val n0
    selected76.2 (Nat.le_of_lt_succ J76.isLt) (Nat.le_of_lt_succ J77.isLt)
    (Nat.le_of_lt_succ J78.isLt) (Nat.le_of_lt_succ J79.isLt)
    (link76.symm.trans a76one) image76 (link77.symm.trans b77zero)
    image77 image78 (link79.symm.trans d79one) image79
  let w1 := (Q rows (nextBase base) 1).getD 4 0
  have ext1 := actual_extend width rows hc (nextBase base) hbnext 1 4
    (by decide) hw5 [11,9,7,y1] early.q1
  have q1raw : (Q rows (nextBase base) 1).take 5=[11,9,7,y1,w1] := ext1.1
  have wb : w1≤18 := ext1.2
  obtain ⟨K0,K0cut,out0⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hbnext 0 (by decide)
    6 (by decide) hw6 5 (by decide)
  change K0.val=H rows (nextBase base) 0 6 at K0cut
  change (Q rows (nextBase base) 1).take 5=
    (step 0 ((Q rows (nextBase base) 0).take 6) K0.val).take 5 at out0
  have image0 : w1=firstFifth n0 K0.val := by
    have out := out0
    rw [qnext] at out
    exact (image_value _ _ 5 4 (by decide) out).trans
      (image0_fifth n0 K0.val)
  obtain ⟨L1,L1cut,out1⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hbnext 1 (by decide)
    5 (by decide) hw5 5 (by decide)
  change L1.val=H rows (nextBase base) 1 5 at L1cut
  change (Q rows (nextBase base) 2).take 5=
    (step 1 ((Q rows (nextBase base) 1).take 5) L1.val).take 5 at out1
  have rec0 := actual_link width rows hc (nextBase base) hbnext 0 5 (by decide) hw6
  change H rows (nextBase base) 0 5=(n0+H rows (nextBase base) 0 6)/10 at rec0
  rw [←K0cut] at rec0
  have link0 : A0.val=(n0+K0.val)/10 := early.A0cut.trans rec0
  have rec1 := actual_link width rows hc (nextBase base) hbnext 1 4 (by decide) hw5
  change H rows (nextBase base) 1 4=(w1+H rows (nextBase base) 1 5)/10 at rec1
  rw [←L1cut] at rec1
  have link1 : A1.val=(w1+L1.val)/10 := early.A1cut.trans rec1
  have wsmall := first_fifth_bound n0 K0.val w1 selected_return.2.2
    (Nat.le_of_lt_succ K0.isLt) image0
  have a1zero := first_cut_zero w1 L1.val A1.val wsmall
    (Nat.le_of_lt_succ L1.isLt) link1
  have early_selected := same_source_ten_four z0 y1 p2 A1.val early.selected z10 a1zero
  exact ⟨u76,r77,s78,t79,n0,w1,J76,J77,J78,J79,K0,L1,{
    prior := old, early := early, width_nine := hw9, source72_nine := w72nine
    late_shape := ⟨td,aone,u2,v4,vzero,n9,pformula,zformula⟩
    future_shape := ⟨a76one,v77eleven,b77zero,v78two,v79four,d79one,z10⟩
    uvalue := rfl, rvalue := rfl, svalue := rfl
    tvalue := rfl, nvalue := rfl, wvalue := rfl
    bounds := ⟨ub,rb,sb,tb,nb,wb⟩
    J76cut := J76cut, J77cut := J77cut, J78cut := J78cut, J79cut := J79cut
    K0cut := K0cut, L1cut := L1cut
    q75 := q75, q76 := q76, q77 := q77, q78 := q78, q79 := q79, qnext := qnext
    q1 := by simpa only [early_selected.1] using q1raw
    q2 := by simpa only [early_selected.2] using early.phase2
    forward75 := old.forward75, forward76 := out76, forward77 := out77
    forward78 := out78, forward79 := out79, forward0 := out0, forward1 := out1
    link76 := link76, link77 := link77, link78 := link78, link79 := link79
    link0 := link0, link1 := link1
    image75 := image75, image76 := image76, image77 := image77
    image78 := image78, image79 := image79, image0 := image0
    seventh76_formula := selected76.1, seventh76_bounds := selected76.2
    late_bounds := ⟨selected_return.1,selected_return.2.1⟩
    next_sixth := selected_return.2.2, first_fifth := wsmall
    first_cut := a1zero, early_selected := early_selected }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2)
    (n73 u74s v75s : Nat) (A73 U74 V75 : Fin 2)
    (p72 : Nat) (C72 : Fin 2)
    (p67 p68 : Nat) (K67 K68 : Fin 2)
    (p65 p66 : Nat) (K65 K66 : Fin 2) : Prop where
  prior : Terminal69FiveSeventhColumnRefined.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  thirteen_columns : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
    ∃ w72e t73 p74 z75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
    ∃ u76 r77new s78 t79 n0 w1 : Nat, ∃ J76 J77 J78 J79 K0 L1 : Fin 2,
      ReturnColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        w72e t73 p74 z75 J72 J73 J74 J75
        p2 y1 J0 J1 J2 J3 J4 A0 A1
        u76 r77new s78 t79 n0 w1 J76 J77 J78 J79 K0 L1
  thirteen_coupling : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
    n76=9 ∧ A76.val=1 ∧ v77=11 ∧ B77.val=0 ∧ v78=2 ∧
      v79=4 ∧ D79.val=1 ∧ z0=10 ∧ A1.val=0 ∧ y1=2 ∧ p2=4
  thirteen_actual : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
    (Q rows (nextBase base) 0).getD 4 0=10 ∧
      H rows (nextBase base) 1 4=0 ∧
      (Q rows (nextBase base) 2).take 4=[3,9,15,4] ∧
      ((Q rows (nextBase base) 0).getD 5 0≤5 ∨
        (Q rows (nextBase base) 0).getD 5 0=9)

theorem profile_original
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2)
    (n73 u74s v75s : Nat) (A73 U74 V75 : Fin 2)
    (p72 : Nat) (C72 : Fin 2)
    (p67 p68 : Nat) (K67 K68 : Fin 2)
    (p65 p66 : Nat) (K65 K66 : Fin 2)
    (old : Terminal69FiveSeventhColumnRefined.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have remaining := old.prior
  have no9 := remaining.prior.prior.prior
  have refined := no9.prior.prior
  have root := refined.prior
  have early : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1 :=
    root.prior.prior.prior.prior.prior.fifth
  have columns : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
      ∃ w72e t73 p74 z75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
    ∃ u76 r77new s78 t79 n0 w1 : Nat, ∃ J76 J77 J78 J79 K0 L1 : Fin 2,
      ReturnColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        w72e t73 p74 z75 J72 J73 J74 J75
        p2 y1 J0 J1 J2 J3 J4 A0 A1
        u76 r77new s78 t79 n0 w1 J76 J77 J78 J79 K0 L1 := by
    intro five thirteen
    have early_port := early_thirteen
      ((Q rows base 69).getD 7 0) (H rows base 69 8)
      ((Q rows base 70).getD 7 0) ((Q rows base 71).getD 7 0)
      (H rows base 71 8) ((Q rows base 72).getD 7 0)
      (old.five_early_port five) thirteen
    have same72nine : (Q rows base 72).getD 7 0=9 := early_port.2.2.2.2
    obtain ⟨w72e,t73,p74,z75,J72,J73,J74,J75,late⟩ := old.late_columns five
    have w72nine : w72e=9 := late.w72value.trans same72nine
    obtain ⟨u76,r77new,s78,t79,n0,w1,J76,J77,J78,J79,K0,L1,col⟩ :=
      profile_return_columns width rows hc base hb (old.five_width_nine five)
        n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        w72e t73 p74 z75 J72 J73 J74 J75
        p2 y1 J0 J1 J2 J3 J4 A0 A1 late early w72nine
    exact ⟨w72e,t73,p74,z75,J72,J73,J74,J75,
      u76,r77new,s78,t79,n0,w1,J76,J77,J78,J79,K0,L1,col⟩
  have coupling : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
      n76=9 ∧ A76.val=1 ∧ v77=11 ∧ B77.val=0 ∧ v78=2 ∧
      v79=4 ∧ D79.val=1 ∧ z0=10 ∧ A1.val=0 ∧ y1=2 ∧ p2=4 := by
    intro five thirteen
    obtain ⟨w72e,t73,p74,z75,J72,J73,J74,J75,
      u76,r77new,s78,t79,n0,w1,J76,J77,J78,J79,K0,L1,col⟩ :=
        columns five thirteen
    rcases col.late_shape with ⟨_,_,_,_,_,n9,_,_⟩
    rcases col.future_shape with ⟨aone,v11,bzero,v2,v4,done,z10⟩
    exact ⟨n9,aone,v11,bzero,v2,v4,done,z10,col.first_cut,
      col.early_selected.1,col.early_selected.2⟩
  have values : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
      (Q rows (nextBase base) 0).getD 4 0=10 ∧
      H rows (nextBase base) 1 4=0 ∧
      (Q rows (nextBase base) 2).take 4=[3,9,15,4] ∧
      ((Q rows (nextBase base) 0).getD 5 0≤5 ∨
        (Q rows (nextBase base) 0).getD 5 0=9) := by
    intro five thirteen
    obtain ⟨w72e,t73,p74,z75,J72,J73,J74,J75,
      u76,r77new,s78,t79,n0,w1,J76,J77,J78,J79,K0,L1,col⟩ :=
        columns five thirteen
    have z10 : z0=10 := col.future_shape.2.2.2.2.2.2
    exact ⟨col.early.zvalue.symm.trans z10,
      col.early.A1cut.symm.trans col.first_cut,col.q2,
      by simpa only [col.nvalue] using col.next_sixth⟩
  exact ⟨old,columns,coupling,values⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
    ∃ x73 u72 : Fin 19,
    ∃ B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u74 v75 w76 r77 y78 z79 t0 p2 : Nat,
    ∃ j0 j1 j2 j3 j4 : Fin 2,
    ∃ b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
    ∃ s69 u70 v71 w72 : Nat, ∃ A69 B70 C71 D72 : Fin 2,
    ∃ z0 y1 : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
    ∃ n76 v77 v78 v79 : Nat, ∃ A76 B77 C78 D79 : Fin 2,
    ∃ n73 u74s v75s : Nat, ∃ A73 U74 V75 : Fin 2,
    ∃ p72 : Nat, ∃ C72 : Fin 2,
    ∃ p67 p68 : Nat, ∃ K67 K68 : Fin 2,
    ∃ p65 p66 : Nat, ∃ K65 K66 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,old⟩ :=
    Terminal69FiveSeventhColumnRefined.caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
      (Q rows (nextBase base) 0).getD 4 0=10 ∧
      H rows (nextBase base) 1 4=0 ∧
      (Q rows (nextBase base) 2).take 4=[3,9,15,4] ∧
      ((Q rows (nextBase base) 0).getD 5 0≤5 ∨
        (Q rows (nextBase base) 0).getD 5 0=9) := by
  intro five thirteen
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.thirteen_actual five thirteen

#print axioms profile_return_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_values
end W20ScalarT240.Terminal69FiveSeventhThirteenReturn
