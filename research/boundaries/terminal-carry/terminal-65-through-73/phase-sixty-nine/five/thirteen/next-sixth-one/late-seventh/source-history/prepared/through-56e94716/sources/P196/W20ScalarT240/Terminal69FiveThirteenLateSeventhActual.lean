import P196.W20ScalarT240.Terminal69FiveThirteenLateSeventhAlgebra
import P196.W20ScalarT240.Terminal69FiveThirteenLateOneActual

namespace W20ScalarT240.Terminal69FiveThirteenLateSeventh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69FiveThirteenLateOne.Q
abbrev H := Terminal69FiveThirteenLateOne.H
private abbrev image_value := p196FiveThirteenImageValue
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink
private abbrev actual_edge := p196SeventySixOneNextEdge

/-- The old77 cut d is reused literally. Four new cuts attach phases78/79
at depth7 and wrapped0/1 at depths7/6. All five new values are actual getD
coordinates, and the last value is joined to the retained early cover. -/
structure OutgoingColumns (width : Nat) (rows : List (List Nat)) (base : Nat)
    (J74 J76 J78 K0 L1 : Fin 2) (u w s r : Nat) (a b c d : Fin 2)
    (v t n p x : Nat) (e f g h : Fin 2) : Prop where
  prior : Terminal69FiveThirteenLateOne.OneColumnProfile width rows base
    J74 J76 u w s r a b c d
  vvalue : v=(Q rows base 78).getD 6 0
  tvalue : t=(Q rows base 79).getD 6 0
  nvalue : n=(Q rows (nextBase base) 0).getD 6 0
  pvalue : p=(Q rows (nextBase base) 1).getD 5 0
  xvalue : x=(Q rows (nextBase base) 2).getD 5 0
  bounds : v≤18 ∧ t≤18 ∧ n≤18 ∧ p≤18 ∧ x≤18
  ecut : e.val=H rows base 78 7
  fcut : f.val=H rows base 79 7
  gcut : g.val=H rows (nextBase base) 0 7
  hcut : h.val=H rows (nextBase base) 1 6
  old78cut : J78.val=H rows base 78 6
  old0cut : K0.val=H rows (nextBase base) 0 6
  old1cut : L1.val=H rows (nextBase base) 1 5
  q78 : (Q rows base 78).take 7=[7,4,8,11,2,8,v]
  q79 : (Q rows base 79).take 7=[8,11,12,10,4,10,t]
  q0 : (Q rows (nextBase base) 0).take 7=[17,3,6,1,10,1,n]
  q1 : (Q rows (nextBase base) 1).take 6=[11,9,7,2,2,p]
  q2 : (Q rows (nextBase base) 2).take 6=[3,9,15,4,4,x]
  forward77 : (Q rows base 78).take 7=
    (step 77 ((Q rows base 77).take 7) d.val).take 7
  forward78 : (Q rows base 79).take 7=
    (step 78 ((Q rows base 78).take 7) e.val).take 7
  forward79 : (Q rows (nextBase base) 0).take 7=
    step 79 ((Q rows base 79).take 7) f.val
  forward0 : (Q rows (nextBase base) 1).take 6=
    (step 0 ((Q rows (nextBase base) 0).take 7) g.val).take 6
  forward1 : (Q rows (nextBase base) 2).take 6=
    (step 1 ((Q rows (nextBase base) 1).take 6) h.val).take 6
  link78 : J78.val=(v+e.val)/10
  link79 : 1=(t+f.val)/10
  link0 : K0.val=(n+g.val)/10
  link1 : L1.val=(p+h.val)/10
  low1 : L1.val=0
  image77 : v=seventh78 r d.val
  image78 : t=seventh79 v e.val
  image79 : n=nextSeventh t f.val
  image0 : p=firstSixth n g.val
  image1 : x=secondSixth p h.val
  same_source2 : x=6 ∨ x=7 ∨ x=8 ∨ x=15 ∨ x=16 ∨ x=17
  selected : OutgoingPort r d.val v e.val t f.val n p h.val x
  zero78 : J78.val=0
  seventh77_values : r=9 ∨ r=11
  next_values : (n=2 ∨ n=3 ∨ n=15 ∨ n=16) ∧
    (p=3 ∨ p=4 ∨ p=7 ∨ p=8)

theorem phase77_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (J74 J76 J78 K0 L1 : Fin 2) (u w s r : Nat) (a b c d : Fin 2)
    (old : Terminal69FiveThirteenLateOne.OneColumnProfile width rows base
      J74 J76 u w s r a b c d)
    (q78six : (Q rows base 78).take 6=[7,4,8,11,2,8])
    (q79six : (Q rows base 79).take 6=[8,11,12,10,4,10])
    (q0six : (Q rows (nextBase base) 0).take 6=[17,3,6,1,10,1])
    (q1five : (Q rows (nextBase base) 1).take 5=[11,9,7,2,2])
    (q2five : (Q rows (nextBase base) 2).take 5=[3,9,15,4,4])
    (old78cut : J78.val=H rows base 78 6)
    (old0cut : K0.val=H rows (nextBase base) 0 6)
    (old1cut : L1.val=H rows (nextBase base) 1 5)
    (high79 : H rows base 79 6=1) (low1 : L1.val=0)
    (source2 : (Q rows (nextBase base) 2).getD 5 0=6 ∨
      (Q rows (nextBase base) 2).getD 5 0=7 ∨
      (Q rows (nextBase base) 2).getD 5 0=8 ∨
      (Q rows (nextBase base) 2).getD 5 0=15 ∨
      (Q rows (nextBase base) 2).getD 5 0=16 ∨
      (Q rows (nextBase base) 2).getD 5 0=17) :
    ∃ v t n p x : Nat, ∃ e f g h : Fin 2,
      OutgoingColumns width rows base J74 J76 J78 K0 L1
        u w s r a b c d v t n p x e f g h := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) old.width_eight
  have hw6 : 6≤width := by omega
  have hbnext := nextBase_allowed base hb
  let v := (Q rows base 78).getD 6 0
  let t := (Q rows base 79).getD 6 0
  let n := (Q rows (nextBase base) 0).getD 6 0
  let p := (Q rows (nextBase base) 1).getD 5 0
  let x := (Q rows (nextBase base) 2).getD 5 0
  have ext78 := actual_extend width rows hc base hb 78 6 (by decide) hw7
    [7,4,8,11,2,8] q78six
  have q78 : (Q rows base 78).take 7=[7,4,8,11,2,8,v] := ext78.1
  have ht79 : base+79<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ports79 := edge_ports width (base+79) _ _ (actual_edge width rows hc _ ht79)
  have length79 : (Q rows base 79).length=width := ports79.1
  have q79 : (Q rows base 79).take 7=[8,11,12,10,4,10,t] := by
    have raw : (Q rows base 79).take 7=(Q rows base 79).take 6++[t] :=
      take_succ_getD (Q rows base 79) 6 (by rw [length79]; omega)
    exact raw.trans (congrArg (fun xs : List Nat => xs++[t]) q79six)
  have tb : t≤18 := ports79.2.2.1 t (List.mem_of_mem_take (by rw [q79]; simp))
  have ext0 := actual_extend width rows hc (nextBase base) hbnext 0 6 (by decide) hw7
    [17,3,6,1,10,1] q0six
  have ext1 := actual_extend width rows hc (nextBase base) hbnext 1 5 (by decide) hw6
    [11,9,7,2,2] q1five
  have ext2 := actual_extend width rows hc (nextBase base) hbnext 2 5 (by decide) hw6
    [3,9,15,4,4] q2five
  have q0 : (Q rows (nextBase base) 0).take 7=[17,3,6,1,10,1,n] := ext0.1
  have q1 : (Q rows (nextBase base) 1).take 6=[11,9,7,2,2,p] := ext1.1
  have q2 : (Q rows (nextBase base) 2).take 6=[3,9,15,4,4,x] := ext2.1
  obtain ⟨D,Dcut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change D.val=H rows base 77 7 at Dcut
  have sameD : D=d := Fin.ext (Dcut.trans old.dcut.symm)
  subst D
  change (Q rows base 78).take 7=
    (step 77 ((Q rows base 77).take 7) d.val).take 7 at out77
  have im77 : v=seventh78 r d.val := by
    have out := out77
    rw [old.q77] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image77_seventh r d.val)
  obtain ⟨e,ecut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change e.val=H rows base 78 7 at ecut
  change (Q rows base 79).take 7=
    (step 78 ((Q rows base 78).take 7) e.val).take 7 at out78
  have im78 : t=seventh79 v e.val := by
    have out := out78
    rw [q78] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image78_seventh v e.val)
  have rec78 := actual_link width rows hc base hb 78 6 (by decide) hw7
  change H rows base 78 6=(v+H rows base 78 7)/10 at rec78
  rw [←ecut] at rec78
  have link78 : J78.val=(v+e.val)/10 := old78cut.trans rec78
  obtain ⟨f,fcut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 7 (by decide) hw7
  change f.val=H rows base 79 7 at fcut
  have out79 := (ActualPrefixForward.partial_edge_forward 79 _ _ f.val edge79).2
  change (Q rows (nextBase base) 0).take 7=
    step 79 ((Q rows base 79).take 7) f.val at out79
  have im79 : n=nextSeventh t f.val := by
    have out := out79
    rw [q79] at out
    exact (take_value _ _ 7 6 (by decide) out).trans (image79_seventh t f.val)
  have rec79 : H rows base 79 6=(t+H rows base 79 7)/10 :=
    highCarryAt_eq (Q rows base 79) (scalarCarry (base+79)) 6
      (by rw [length79]; omega)
  rw [high79,←fcut] at rec79
  obtain ⟨g,gcut,out0⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hbnext 0 (by decide) 7 (by decide) hw7 6 (by decide)
  change g.val=H rows (nextBase base) 0 7 at gcut
  change (Q rows (nextBase base) 1).take 6=
    (step 0 ((Q rows (nextBase base) 0).take 7) g.val).take 6 at out0
  have im0 : p=firstSixth n g.val := by
    have out := out0
    rw [q0] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image0_sixth n g.val)
  have rec0 := actual_link width rows hc (nextBase base) hbnext 0 6 (by decide) hw7
  change H rows (nextBase base) 0 6=(n+H rows (nextBase base) 0 7)/10 at rec0
  rw [←gcut] at rec0
  have link0 : K0.val=(n+g.val)/10 := old0cut.trans rec0
  obtain ⟨h,hcut,out1⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hbnext 1 (by decide) 6 (by decide) hw6 6 (by decide)
  change h.val=H rows (nextBase base) 1 6 at hcut
  change (Q rows (nextBase base) 2).take 6=
    (step 1 ((Q rows (nextBase base) 1).take 6) h.val).take 6 at out1
  have im1 : x=secondSixth p h.val := by
    have out := out1
    rw [q1] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image1_sixth p h.val)
  have rec1 := actual_link width rows hc (nextBase base) hbnext 1 5 (by decide) hw6
  change H rows (nextBase base) 1 5=(p+H rows (nextBase base) 1 6)/10 at rec1
  rw [←hcut] at rec1
  have link1 : L1.val=(p+h.val)/10 := old1cut.trans rec1
  have oldPorts := one_column_ports w s r b.val c.val d.val
    old.upper75 old.upper76 (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
    old.link75.symm old.image75 (old.link76.symm.trans old.zero76)
    old.image76 old.link77.symm
  have rvalues : r=9 ∨ r=10 ∨ r=11 := by
    rcases oldPorts with first | second | third
    · exact Or.inl first.2.2.2.1
    · exact Or.inr (Or.inl second.2.2.2)
    · exact Or.inr (Or.inr third.2.2.2)
  have selected := outgoing_ports r d.val v e.val t f.val n g.val p h.val x
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ e.isLt)
    (Nat.le_of_lt_succ f.isLt) (Nat.le_of_lt_succ g.isLt)
    (Nat.le_of_lt_succ h.isLt) rvalues old.link77.symm rec79.symm
    (link1.symm.trans low1) im77 im78 im79 im0 im1 source2
  have values := outgoing_values r d.val v e.val t f.val n p h.val x
    (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ f.isLt) selected
  exact ⟨v,t,n,p,x,e,f,g,h,{
    prior:=old,vvalue:=rfl,tvalue:=rfl,nvalue:=rfl,pvalue:=rfl,xvalue:=rfl,
    bounds:=⟨ext78.2,tb,ext0.2,ext1.2,ext2.2⟩,
    ecut:=ecut,fcut:=fcut,gcut:=gcut,hcut:=hcut,
    old78cut:=old78cut,old0cut:=old0cut,old1cut:=old1cut,
    q78:=q78,q79:=q79,q0:=q0,q1:=q1,q2:=q2,
    forward77:=out77,forward78:=out78,forward79:=out79,forward0:=out0,forward1:=out1,
    link78:=link78,link79:=rec79,link0:=link0,link1:=link1,low1:=low1,
    image77:=im77,image78:=im78,image79:=im79,image0:=im0,image1:=im1,
    same_source2:=source2,selected:=selected,zero78:=link78.trans values.2.1,
    seventh77_values:=values.1,next_values:=values.2.2}⟩

/-- All105 original witnesses and the entire existing conditional history
remain in prior. The new outgoing witness tuple is conditional on the
unchanged actual69 seventh5/eighth13 arm. -/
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
  prior : Terminal69FiveThirteenLateOne.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
    ∃ w72e t73 p74 z75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
    ∃ u76 r77new s78 t79 n0 w1 : Nat, ∃ J76 J77 J78 J79 K0 L1 : Fin 2,
      Terminal69FiveThirteenLateOne.LateOneHistory width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        w72e t73 p74 z75 J72 J73 J74 J75
        p2 y1 J0 J1 J2 J3 J4 A0 A1
        u76 r77new s78 t79 n0 w1 J76 J77 J78 J79 K0 L1 ∧
      ∃ u8 w8 s8 r7 : Nat, ∃ a8 b8 c8 d7 : Fin 2,
      ∃ v7 t7 n7 p6 x6 : Nat, ∃ e7 f7 g7 h6 : Fin 2,
        OutgoingColumns width rows base J74 J76 J78 K0 L1
          u8 w8 s8 r7 a8 b8 c8 d7 v7 t7 n7 p6 x6 e7 f7 g7 h6
  actual : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
    ((Q rows base 77).getD 6 0=9 ∨ (Q rows base 77).getD 6 0=11) ∧
    H rows base 78 6=0 ∧
    ((Q rows (nextBase base) 0).getD 6 0=2 ∨
      (Q rows (nextBase base) 0).getD 6 0=3 ∨
      (Q rows (nextBase base) 0).getD 6 0=15 ∨
      (Q rows (nextBase base) 0).getD 6 0=16) ∧
    ((Q rows (nextBase base) 1).getD 5 0=3 ∨
      (Q rows (nextBase base) 1).getD 5 0=4 ∨
      (Q rows (nextBase base) 1).getD 5 0=7 ∨
      (Q rows (nextBase base) 1).getD 5 0=8)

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
    (old : Terminal69FiveThirteenLateOne.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have columns : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
    ∃ w72e t73 p74 z75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
    ∃ u76 r77new s78 t79 n0 w1 : Nat, ∃ J76 J77 J78 J79 K0 L1 : Fin 2,
      Terminal69FiveThirteenLateOne.LateOneHistory width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        w72e t73 p74 z75 J72 J73 J74 J75
        p2 y1 J0 J1 J2 J3 J4 A0 A1
        u76 r77new s78 t79 n0 w1 J76 J77 J78 J79 K0 L1 ∧
      ∃ u8 w8 s8 r7 : Nat, ∃ a8 b8 c8 d7 : Fin 2,
      ∃ v7 t7 n7 p6 x6 : Nat, ∃ e7 f7 g7 h6 : Fin 2,
        OutgoingColumns width rows base J74 J76 J78 K0 L1
          u8 w8 s8 r7 a8 b8 c8 d7 v7 t7 n7 p6 x6 e7 f7 g7 h6 := by
    intro five thirteen
    obtain ⟨w72e,t73,p74,z75,J72,J73,J74,J75,u76,r77new,s78,t79,n0,w1,
      J76,J77,J78,J79,K0,L1,flow⟩ := old.late_columns five thirteen
    obtain ⟨u8,w8,s8,r7,a8,b8,c8,d7,col⟩ := flow.columns
    obtain ⟨_q75,_q76,_q77,q78,q79,_cut75,_cut76,_cut77,high79⟩ :=
      old.actual five thirteen
    obtain ⟨q0,q1,q2,_q3,low1actual,_low4⟩ := old.prior.actual five thirteen
    have low1 : L1.val=0 := flow.prior.L1cut.trans low1actual
    obtain ⟨nEarly,wEarly,K0Early,L1Early,z2,x3,y4,u5,I2,I3,I4,I5,
      B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,Af,Bf,Cf,Df,Ef,Ff,
      x5,u6,v7early,w8early,y9,z10,t11f,early⟩ :=
      old.prior.thirteen_columns five thirteen
    obtain ⟨M2,M3,M4,s2,s3,s4,earlyCol⟩ := early.columns
    have source2 : (Q rows (nextBase base) 2).getD 5 0=6 ∨
        (Q rows (nextBase base) 2).getD 5 0=7 ∨
        (Q rows (nextBase base) 2).getD 5 0=8 ∨
        (Q rows (nextBase base) 2).getD 5 0=15 ∨
        (Q rows (nextBase base) 2).getD 5 0=16 ∨
        (Q rows (nextBase base) 2).getD 5 0=17 := by
      simpa only [earlyCol.s2value] using earlyCol.source_values
    obtain ⟨v7,t7new,n7,p6,x6,e7,f7,g7,h6,out⟩ := phase77_columns
      width rows hc base hb J74 J76 J78 K0 L1 u8 w8 s8 r7 a8 b8 c8 d7
      col q78 q79 q0 q1 q2 flow.prior.J78cut flow.prior.K0cut flow.prior.L1cut
      high79 low1 source2
    exact ⟨w72e,t73,p74,z75,J72,J73,J74,J75,u76,r77new,s78,t79,n0,w1,
      J76,J77,J78,J79,K0,L1,flow,u8,w8,s8,r7,a8,b8,c8,d7,
      v7,t7new,n7,p6,x6,e7,f7,g7,h6,out⟩
  have actual : (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →
    ((Q rows base 77).getD 6 0=9 ∨ (Q rows base 77).getD 6 0=11) ∧
    H rows base 78 6=0 ∧
    ((Q rows (nextBase base) 0).getD 6 0=2 ∨
      (Q rows (nextBase base) 0).getD 6 0=3 ∨
      (Q rows (nextBase base) 0).getD 6 0=15 ∨
      (Q rows (nextBase base) 0).getD 6 0=16) ∧
    ((Q rows (nextBase base) 1).getD 5 0=3 ∨
      (Q rows (nextBase base) 1).getD 5 0=4 ∨
      (Q rows (nextBase base) 1).getD 5 0=7 ∨
      (Q rows (nextBase base) 1).getD 5 0=8) := by
    intro five thirteen
    obtain ⟨w72e,t73,p74,z75,J72,J73,J74,J75,u76,r77new,s78,t79,n0,w1,
      J76,J77,J78,J79,K0,L1,flow,u8,w8,s8,r7,a8,b8,c8,d7,
      v7,t7new,n7,p6,x6,e7,f7,g7,h6,out⟩ := columns five thirteen
    have rvalues : (Q rows base 77).getD 6 0=9 ∨
        (Q rows base 77).getD 6 0=11 := by
      simpa only [out.prior.rvalue] using out.seventh77_values
    have nvalues : (Q rows (nextBase base) 0).getD 6 0=2 ∨
        (Q rows (nextBase base) 0).getD 6 0=3 ∨
        (Q rows (nextBase base) 0).getD 6 0=15 ∨
        (Q rows (nextBase base) 0).getD 6 0=16 := by
      simpa only [out.nvalue] using out.next_values.1
    have pvalues : (Q rows (nextBase base) 1).getD 5 0=3 ∨
        (Q rows (nextBase base) 1).getD 5 0=4 ∨
        (Q rows (nextBase base) 1).getD 5 0=7 ∨
        (Q rows (nextBase base) 1).getD 5 0=8 := by
      simpa only [out.pvalue] using out.next_values.2
    exact ⟨rvalues,out.old78cut.symm.trans out.zero78,nvalues,pvalues⟩
  exact {prior:=old,columns:=columns,actual:=actual}

theorem caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_late_seventh_profile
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
    Terminal69FiveThirteenLateOne.caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_late_one_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_late_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (five : (Q rows base 69).getD 6 0=5)
    (thirteen : (Q rows base 69).getD 7 0=13) :
    ((Q rows base 77).getD 6 0=9 ∨ (Q rows base 77).getD 6 0=11) ∧
    H rows base 78 6=0 ∧
    ((Q rows (nextBase base) 0).getD 6 0=2 ∨
      (Q rows (nextBase base) 0).getD 6 0=3 ∨
      (Q rows (nextBase base) 0).getD 6 0=15 ∨
      (Q rows (nextBase base) 0).getD 6 0=16) ∧
    ((Q rows (nextBase base) 1).getD 5 0=3 ∨
      (Q rows (nextBase base) 1).getD 5 0=4 ∨
      (Q rows (nextBase base) 1).getD 5 0=7 ∨
      (Q rows (nextBase base) 1).getD 5 0=8) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,full⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_late_seventh_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact full.actual five thirteen

#print axioms phase77_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_late_seventh_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_late_seventh_values
end W20ScalarT240.Terminal69FiveThirteenLateSeventh
