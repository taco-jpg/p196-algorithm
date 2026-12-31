import P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra
import P196.W20ScalarT240.Terminal0SixOneFifthActual

namespace W20ScalarT240.Terminal76OneSixthNextFifth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SeventySixOneNextTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOneActual
    `W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne.take_value)

elab "p196SeventySixOneNextExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOneActual
    `W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne.actual_extend)

elab "p196SeventySixOneNextEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOneActual
    `W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne.actual_edge)

elab "p196SeventySixOneNextLink" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOneActual
    `W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne.actual_link)

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_edge := p196SeventySixOneNextEdge
private abbrev actual_link := p196SeventySixOneNextLink

private theorem link79
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) :
    H rows base 79 4=((Q rows base 79).getD 4 0+H rows base 79 5)/10 := by
  have ht : base+79<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ports := edge_ports width (base+79) _ _ (actual_edge width rows hc _ ht)
  have length : (Q rows base 79).length=width := ports.1
  exact highCarryAt_eq (Q rows base 79) (scalarCarry (base+79)) 4
    (by rw [length]; omega)

/-- The four new inlets are actual76cut6,77cut5,78cut5,79cut5.
The wrapped coefficient z0 is shared with the incoming early profile. -/
structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n76 v77 v78 v79 z0 : Nat) (A76 B77 C78 D79 : Fin 2) : Prop where
  width_six : 6≤width
  nvalue : n76=(Q rows base 76).getD 5 0
  rvalue : v77=(Q rows base 77).getD 4 0
  svalue : v78=(Q rows base 78).getD 4 0
  tvalue : v79=(Q rows base 79).getD 4 0
  zvalue : z0=(rows.getD (nextBase base) []).getD 4 0
  bounds : n76≤18 ∧ v77≤18 ∧ v78≤18 ∧ v79≤18
  acut : A76.val=H rows base 76 6
  bcut : B77.val=H rows base 77 5
  ccut : C78.val=H rows base 78 5
  dcut : D79.val=H rows base 79 5
  old77_one : H rows base 77 4=1
  old79_zero : H rows base 79 4=0
  q76 : (Q rows base 76).take 6=[1,2,0,4,1,n76]
  q77 : (Q rows base 77).take 5=[3,2,4,5,v77]
  q78 : (Q rows base 78).take 5=[7,4,8,11,v78]
  q79 : (Q rows base 79).take 5=[8,11,12,10,v79]
  qnext : (rows.getD (nextBase base) []).take 5=[17,3,6,1,z0]
  forward76 : (Q rows base 77).take 5=
    (step 76 ((Q rows base 76).take 6) A76.val).take 5
  forward77 : (Q rows base 78).take 5=
    (step 77 ((Q rows base 77).take 5) B77.val).take 5
  forward78 : (Q rows base 79).take 5=
    (step 78 ((Q rows base 78).take 5) C78.val).take 5
  forward79 : (rows.getD (nextBase base) []).take 5=
    step 79 ((Q rows base 79).take 5) D79.val
  rimage : v77=fifth77 n76 A76.val
  simage : v78=fifth78 v77 B77.val
  timage : v79=fifth79 v78 C78.val
  zimage : z0=nextFifth v79 D79.val
  link77 : H rows base 77 4=(v77+B77.val)/10
  link79 : H rows base 79 4=(v79+D79.val)/10
  gate77 : (v77+B77.val)/10=1
  gate79 : (v79+D79.val)/10=0
  early_cover : z0∈[1,2,5,6,10,11,14,15]
  selected : Flow v77 v78 v79 z0 B77.val C78.val D79.val
  fifth_values : z0∈[5,6,10,11]

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (Q rows base 76).take 5=[1,2,0,4,1])
    (high77 : H rows base 77 4=1) (high79 : H rows base 79 4=0)
    (z0 : Nat) (zvalue : z0=(rows.getD (nextBase base) []).getD 4 0)
    (cover : z0∈[1,2,5,6,10,11,14,15]) :
    ∃ n76 v77 v78 v79 : Nat, ∃ A76 B77 C78 D79 : Fin 2,
      ColumnProfile width rows base n76 v77 v78 v79 z0 A76 B77 C78 D79 := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  let n76 := (Q rows base 76).getD 5 0
  have ext76 := actual_extend width rows hc base hb 76 5 (by decide) hw6
    [1,2,0,4,1] entry
  have q76 : (Q rows base 76).take 6=[1,2,0,4,1,n76] := ext76.1
  have nb : n76≤18 := ext76.2
  obtain ⟨A76,A76cut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  change A76.val=H rows base 76 6 at A76cut
  change (Q rows base 77).take 5=
    (step 76 ((Q rows base 76).take 6) A76.val).take 5 at out76
  let v77 := fifth77 n76 A76.val
  have q77 : (Q rows base 77).take 5=[3,2,4,5,v77] := by
    have model := out76
    rw [q76] at model
    exact model.trans (image76 ⟨n76,by omega⟩ A76)
  have rvalue : v77=(Q rows base 77).getD 4 0 :=
    (take_value _ _ 5 4 (by decide) q77).symm
  have ports77 := edge_ports width (base+77) _ _
    (actual_edge width rows hc (base+77) (by rcases hb with rfl | rfl | rfl <;> omega))
  have rb : v77≤18 := ports77.2.2.1 v77
    (List.mem_of_mem_take (by rw [q77]; simp))
  obtain ⟨B77,B77cut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  change B77.val=H rows base 77 5 at B77cut
  change (Q rows base 78).take 5=
    (step 77 ((Q rows base 77).take 5) B77.val).take 5 at out77
  have rec77 := actual_link width rows hc base hb 77 4 (by decide) hw5
  change H rows base 77 4=((Q rows base 77).getD 4 0+H rows base 77 5)/10 at rec77
  rw [←rvalue,←B77cut] at rec77
  have gate77 : (v77+B77.val)/10=1 := rec77.symm.trans high77
  let v78 := fifth78 v77 B77.val
  have q78 : (Q rows base 78).take 5=[7,4,8,11,v78] := by
    have model := out77
    rw [q77] at model
    exact model.trans (image77 ⟨v77,by omega⟩ B77 gate77)
  have svalue : v78=(Q rows base 78).getD 4 0 :=
    (take_value _ _ 5 4 (by decide) q78).symm
  have ports78 := edge_ports width (base+78) _ _
    (actual_edge width rows hc (base+78) (by rcases hb with rfl | rfl | rfl <;> omega))
  have sb : v78≤18 := ports78.2.2.1 v78
    (List.mem_of_mem_take (by rw [q78]; simp))
  obtain ⟨C78,C78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  change C78.val=H rows base 78 5 at C78cut
  change (Q rows base 79).take 5=
    (step 78 ((Q rows base 78).take 5) C78.val).take 5 at out78
  let v79 := fifth79 v78 C78.val
  have q79 : (Q rows base 79).take 5=[8,11,12,10,v79] := by
    have model := out78
    rw [q78] at model
    exact model.trans (image78 ⟨v78,by omega⟩ C78)
  have tvalue : v79=(Q rows base 79).getD 4 0 :=
    (take_value _ _ 5 4 (by decide) q79).symm
  have ports79 := edge_ports width (base+79) _ _
    (actual_edge width rows hc (base+79) (by rcases hb with rfl | rfl | rfl <;> omega))
  have tb : v79≤18 := ports79.2.2.1 v79
    (List.mem_of_mem_take (by rw [q79]; simp))
  obtain ⟨D79,D79cut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 5 (by decide) hw5
  change D79.val=H rows base 79 5 at D79cut
  have out79 := (ActualPrefixForward.partial_edge_forward 79 _ _ D79.val edge79).2
  change (rows.getD (nextBase base) []).take 5=
    step 79 ((Q rows base 79).take 5) D79.val at out79
  have rec79 := link79 width rows hc base hb hw5
  rw [←tvalue,←D79cut] at rec79
  have gate79 : (v79+D79.val)/10=0 := rec79.symm.trans high79
  have next_model : (rows.getD (nextBase base) []).take 5=
      [17,3,6,1,nextFifth v79 D79.val] := by
    have model := out79
    rw [q79] at model
    exact model.trans (image79 ⟨v79,by omega⟩ D79 gate79)
  have zimage : z0=nextFifth v79 D79.val :=
    zvalue.trans (take_value _ _ 5 4 (by decide) next_model)
  have nextrow : (rows.getD (nextBase base) []).take 5=[17,3,6,1,z0] := by
    rw [zimage]
    exact next_model
  have choice : nextFifth v79 D79.val∈[1,2,5,6,10,11,14,15] := by
    rw [←zimage]
    exact cover
  have gate : Gate n76 A76.val B77.val C78.val D79.val := ⟨gate77,gate79,choice⟩
  have picked := flow_certificate ⟨n76,by omega⟩ A76 B77 C78 D79 gate
  change Flow v77 v78 v79 (nextFifth v79 D79.val) B77.val C78.val D79.val at picked
  rw [←zimage] at picked
  exact ⟨n76,v77,v78,v79,A76,B77,C78,D79,{
    width_six:=hw6,nvalue:=rfl,rvalue:=rvalue,svalue:=svalue,tvalue:=tvalue,zvalue:=zvalue,
    bounds:=⟨nb,rb,sb,tb⟩,acut:=A76cut,bcut:=B77cut,ccut:=C78cut,dcut:=D79cut,
    old77_one:=high77,old79_zero:=high79,q76:=q76,q77:=q77,q78:=q78,q79:=q79,qnext:=nextrow,
    forward76:=out76,forward77:=out77,forward78:=out78,forward79:=out79,
    rimage:=rfl,simage:=rfl,timage:=rfl,zimage:=zimage,link77:=rec77,link79:=rec79,
    gate77:=gate77,gate79:=gate79,early_cover:=cover,selected:=picked,
    fifth_values:=next_values v77 v78 v79 z0 B77 C78 D79 picked }⟩

/-- The complete72-witness NextOne history and the complete81-witness
SixOneFifth history remain. The eight new witnesses are four actual late
coefficients and four distinct actual late inlets; z0 is not replaced. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2) : Prop where
  prior : Terminal0SixOneFifth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1
  late : ColumnProfile width rows base n76 v77 v78 v79 z0 A76 B77 C78 D79

theorem profile_next_fifth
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
    (old : Terminal0SixOneFifth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1) :
    ∃ n76 v77 v78 v79 : Nat, ∃ A76 B77 C78 D79 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) old.width_eight
  have u74two : u74=2 := by
    simpa only [old.prior.fifth73_ten,old.prior.a73_one] using old.prior.prior.late.image73
  have bitBound74 : b74.val≤1 := Nat.le_of_lt_succ b74.isLt
  have quotient74 : (2+b74.val)/10=0 := by omega
  have v75ten : v75=10 := by
    have image := old.prior.prior.late.image74
    rw [u74two,quotient74] at image
    exact image
  have w76one : w76=1 := by
    simpa only [v75ten,old.prior.c75_zero] using old.prior.prior.late.image75
  have entry : (Q rows base 76).take 5=[1,2,0,4,1] := by
    simpa only [w76one] using old.prior.prior.late.q76
  have high77 : H rows base 77 4=1 :=
    old.prior.prior.late.prior.prior.e77cut.symm.trans old.prior.e77_one
  have high79 : H rows base 79 4=0 :=
    old.prior.prior.late.g79cut.symm.trans old.prior.g79_zero
  have shared_z : z0=(rows.getD (nextBase base) []).getD 4 0 := old.fifth.zvalue
  obtain ⟨n76,v77,v78,v79,A76,B77,C78,D79,late⟩ :=
    profile_columns width rows hc base hb hw6 entry high77 high79
      z0 shared_z old.fifth.source_values
  exact ⟨n76,v77,v78,v79,A76,B77,C78,D79,⟨old,late⟩⟩

theorem profile_from_next_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineNextOne.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72) :
    ∃ z0 y1 : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
    ∃ n76 v77 v78 v79 : Nat, ∃ A76 B77 C78 D79 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 := by
  obtain ⟨z0,y1,J0,J1,J2,J3,J4,A0,A1,early⟩ :=
    Terminal0SixOneFifth.profile_next_one_fifth width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 old
  obtain ⟨n76,v77,v78,v79,A76,B77,C78,D79,full⟩ :=
    profile_next_fifth width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 early
  exact ⟨z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,full⟩

theorem caps_phase57_five_seventeen_four69two_next_fifth_profile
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
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,old⟩ :=
    Terminal65SeventeenElevenTwelveNineNextOne.caps_phase57_five_seventeen_four69two_next_one_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,full⟩ :=
    profile_from_next_one width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,full⟩

theorem caps_phase57_five_seventeen_four69two_next_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (rows.getD (nextBase base) []).getD 4 0∈[5,6,10,11] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,full⟩ :=
    caps_phase57_five_seventeen_four69two_next_fifth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  simpa only [full.late.zvalue] using full.late.fifth_values

#print axioms profile_columns
#print axioms profile_next_fifth
#print axioms profile_from_next_one
#print axioms caps_phase57_five_seventeen_four69two_next_fifth_profile
#print axioms caps_phase57_five_seventeen_four69two_next_fifth_values
end W20ScalarT240.Terminal76OneSixthNextFifth
