import P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenAlgebra
import P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedActual

namespace W20ScalarT240.Terminal69FiveFourteenNextThirteen
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
open ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_edge := p196SeventySixOneNextEdge
private abbrev actual_link := p196SeventySixOneNextLink
private abbrev take_succ_getD := p196LateLowerTakeSucc

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

private theorem extend79
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (v79 : Nat) (entry : (Q rows base 79).take 5=[8,11,12,10,v79]) :
    (Q rows base 79).take 6=[8,11,12,10,v79,(Q rows base 79).getD 5 0] ∧
      (Q rows base 79).getD 5 0≤18 := by
  have ht : base+79<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ports := edge_ports width (base+79) _ _ (actual_edge width rows hc _ ht)
  have len : (Q rows base 79).length=width := ports.1
  have raw : (Q rows base 79).take 6=
      [8,11,12,10,v79,(Q rows base 79).getD 5 0] :=
    (take_succ_getD (Q rows base 79) 5 (by rw [len]; omega)).trans
      (congrArg (fun xs : List Nat => xs++[(Q rows base 79).getD 5 0]) entry)
  exact ⟨raw,ports.2.2.1 _ (List.mem_of_mem_take (by rw [raw]; simp))⟩

private theorem link79
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) :
    H rows base 79 5=((Q rows base 79).getD 5 0+H rows base 79 6)/10 := by
  have ht : base+79<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ports := edge_ports width (base+79) _ _ (actual_edge width rows hc _ ht)
  have len : (Q rows base 79).length=width := ports.1
  exact highCarryAt_eq (Q rows base 79) (scalarCarry (base+79)) 5
    (by rw [len]; omega)

/-- Each trace field remains bound to its SAME original coordinate or carry.
The six new finite witnesses are actual76cut7,77/78/79cut6,next0cut6,next1cut5. -/
structure TailProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (t : Trace) (P76 P77 P78 P79 P0 P1 : Fin 2) : Prop where
  width_seven : 7≤width
  c71cut : t.c71=H rows base 71 8
  e73cut : t.e73=H rows base 73 7
  g75cut : t.g75=H rows base 75 7
  t73value : t.t73=(Q rows base 73).getD 6 0
  a73cut : t.a73=H rows base 73 6
  u74value : t.u74=(Q rows base 74).getD 5 0
  v75value : t.v75=(Q rows base 75).getD 5 0
  p74value : t.p74=(Q rows base 74).getD 6 0
  z75value : t.z75=(Q rows base 75).getD 6 0
  c75cut : t.c75=H rows base 75 6
  n76value : t.n76=(Q rows base 76).getD 5 0
  x76value : t.x76=(Q rows base 76).getD 6 0
  a76cut : t.a76=H rows base 76 6
  r77value : t.r77=(Q rows base 77).getD 4 0
  x77value : t.x77=(Q rows base 77).getD 5 0
  b77cut : t.b77=H rows base 77 5
  r78value : t.r78=(Q rows base 78).getD 4 0
  x78value : t.x78=(Q rows base 78).getD 5 0
  c78cut : t.c78=H rows base 78 5
  r79value : t.r79=(Q rows base 79).getD 4 0
  x79value : t.x79=(Q rows base 79).getD 5 0
  d79cut : t.d79=H rows base 79 5
  z0value : t.z0=(Q rows (nextBase base) 0).getD 4 0
  x0value : t.x0=(Q rows (nextBase base) 0).getD 5 0
  a0cut : t.a0=H rows (nextBase base) 0 5
  y1value : t.y1=(Q rows (nextBase base) 1).getD 3 0
  x1value : t.x1=(Q rows (nextBase base) 1).getD 4 0
  a1cut : t.a1=H rows (nextBase base) 1 4
  p2value : t.p2=(Q rows (nextBase base) 2).getD 3 0
  bounds : t.x76≤18 ∧ t.x77≤18 ∧ t.x78≤18 ∧ t.x79≤18 ∧ t.x0≤18 ∧ t.x1≤18
  P76cut : P76.val=H rows base 76 7
  P77cut : P77.val=H rows base 77 6
  P78cut : P78.val=H rows base 78 6
  P79cut : P79.val=H rows base 79 6
  P0cut : P0.val=H rows (nextBase base) 0 6
  P1cut : P1.val=H rows (nextBase base) 1 5
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,t.v75,t.z75]
  q76 : (Q rows base 76).take 7=[1,2,0,4,1,t.n76,t.x76]
  q77 : (Q rows base 77).take 6=[3,2,4,5,t.r77,t.x77]
  q78 : (Q rows base 78).take 6=[7,4,8,11,t.r78,t.x78]
  q79 : (Q rows base 79).take 6=[8,11,12,10,t.r79,t.x79]
  q0 : (Q rows (nextBase base) 0).take 6=[17,3,6,1,t.z0,t.x0]
  q1 : (Q rows (nextBase base) 1).take 5=[11,9,7,t.y1,t.x1]
  forward75 : (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) t.g75).take 7
  forward76 : (Q rows base 77).take 6=
    (step 76 ((Q rows base 76).take 7) P76.val).take 6
  forward77 : (Q rows base 78).take 6=
    (step 77 ((Q rows base 77).take 6) P77.val).take 6
  forward78 : (Q rows base 79).take 6=
    (step 78 ((Q rows base 78).take 6) P78.val).take 6
  forward79 : (Q rows (nextBase base) 0).take 6=
    step 79 ((Q rows base 79).take 6) P79.val
  forward0 : (Q rows (nextBase base) 1).take 5=
    (step 0 ((Q rows (nextBase base) 0).take 6) P0.val).take 5
  forward1 : (Q rows (nextBase base) 2).take 5=
    (step 1 ((Q rows (nextBase base) 1).take 5) P1.val).take 5
  link76 : t.a76=(t.x76+P76.val)/10
  link77 : t.b77=(t.x77+P77.val)/10
  link78 : t.c78=(t.x78+P78.val)/10
  link79 : t.d79=(t.x79+P79.val)/10
  link0 : t.a0=(t.x0+P0.val)/10
  link1 : t.a1=(t.x1+P1.val)/10
  image75 : t.x76=seventh76 t.z75 t.g75
  image76 : t.x77=sixth77 t.n76 t.x76 P76.val
  image77 : t.x78=sixth78 t.r77 t.x77 P77.val
  image78 : t.x79=sixth79 t.r78 t.x78 P78.val
  image79 : t.x0=nextSixth t.r79 t.x79 P79.val
  image0 : t.x1=nextFirstFifth t.z0 t.x0 P0.val
  incoming : Terminal73TenSixthIncoming.IncomingPort 10 t.u74 t.v75 t.n76 t.r77
    t.a73 t.c75 t.a76
  flow : Terminal76OneSixthNextFifth.Flow t.r77 t.r78 t.r79 t.z0
    t.b77 t.c78 t.d79
  source : Terminal0SixOneFifth.SourcePort t.z0 t.y1 t.p2 t.a1
  selected : Selected t

theorem profile_tail
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 y1 p2 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (w72e t73 p74 z75 : Nat) (J72 J73 J74 J75 : Fin 2)
    (J0 J1 J2 J3 J4 A0 A1 c71 : Fin 2)
    (late : Terminal69FiveSeventhColumnRefined.LateColumnProfile
      width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72 w72e t73 p74 z75 J72 J73 J74 J75)
    (sixone : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1)
    (c71cut : c71.val=H rows base 71 8) (ht : t73=8+c71.val) :
    ∃ t : Trace, ∃ P76 P77 P78 P79 P0 P1 : Fin 2,
      TailProfile width rows base t P76 P77 P78 P79 P0 P1 ∧
      t.p2=p2 ∧ t.z0=z0 ∧ t.y1=y1 ∧ t.a0=A0.val ∧ t.a1=A1.val := by
  have flow := late.prior.prior.prior
  have hw7 : 7≤width := by have := late.width_eight; omega
  have hw6 : 6≤width := by omega
  have hw5 : 5≤width := by omega
  have hbnext := nextBase_allowed base hb
  have linear := incoming_ten_linear u74s v75s n76 v77
    A73.val V75.val A76.val late.incoming
  have vvalues : v75s=3 ∨ v75s=4 := by
    have ab := Nat.le_of_lt_succ A73.isLt
    omega
  let x76 := (Q rows base 76).getD 6 0
  let x77 := (Q rows base 77).getD 5 0
  let x78 := (Q rows base 78).getD 5 0
  let x79 := (Q rows base 79).getD 5 0
  let x0 := (Q rows (nextBase base) 0).getD 5 0
  let x1 := (Q rows (nextBase base) 1).getD 4 0
  have ext76 := actual_extend width rows hc base hb 76 6 (by decide) hw7
    [1,2,0,4,1,n76] flow.q76
  have ext77 := actual_extend width rows hc base hb 77 5 (by decide) hw6
    [3,2,4,5,v77] flow.q77
  have ext78 := actual_extend width rows hc base hb 78 5 (by decide) hw6
    [7,4,8,11,v78] flow.q78
  have ext79 := extend79 width rows hc base hb hw6 v79 flow.q79
  have ext0 := actual_extend width rows hc (nextBase base) hbnext 0 5 (by decide) hw6
    [17,3,6,1,z0] sixone.source5
  have ext1 := actual_extend width rows hc (nextBase base) hbnext 1 4 (by decide) hw5
    [11,9,7,y1] sixone.q1
  have q76 : (Q rows base 76).take 7=[1,2,0,4,1,n76,x76] := ext76.1
  have q77 : (Q rows base 77).take 6=[3,2,4,5,v77,x77] := ext77.1
  have q78 : (Q rows base 78).take 6=[7,4,8,11,v78,x78] := ext78.1
  have q79 : (Q rows base 79).take 6=[8,11,12,10,v79,x79] := ext79.1
  have q0 : (Q rows (nextBase base) 0).take 6=[17,3,6,1,z0,x0] := ext0.1
  have q1 : (Q rows (nextBase base) 1).take 5=[11,9,7,y1,x1] := ext1.1
  obtain ⟨P76,P76cut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  obtain ⟨P77,P77cut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨P78,P78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨P79,P79cut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 6 (by decide) hw6
  have out79 := (partial_edge_forward 79 _ _ P79.val edge79).2
  obtain ⟨P0,P0cut,out0⟩ := caps_forward_prefix
    width rows hc (nextBase base) hbnext 0 (by decide) 6 (by decide) hw6 5 (by decide)
  obtain ⟨P1,P1cut,out1⟩ := caps_forward_prefix
    width rows hc (nextBase base) hbnext 1 (by decide) 5 (by decide) hw5 5 (by decide)
  change P76.val=H rows base 76 7 at P76cut
  change P77.val=H rows base 77 6 at P77cut
  change P78.val=H rows base 78 6 at P78cut
  change P79.val=H rows base 79 6 at P79cut
  change P0.val=H rows (nextBase base) 0 6 at P0cut
  change P1.val=H rows (nextBase base) 1 5 at P1cut
  change (Q rows base 77).take 6=
    (step 76 ((Q rows base 76).take 7) P76.val).take 6 at out76
  change (Q rows base 78).take 6=
    (step 77 ((Q rows base 77).take 6) P77.val).take 6 at out77
  change (Q rows base 79).take 6=
    (step 78 ((Q rows base 78).take 6) P78.val).take 6 at out78
  change (Q rows (nextBase base) 0).take 6=
    step 79 ((Q rows base 79).take 6) P79.val at out79
  change (Q rows (nextBase base) 1).take 5=
    (step 0 ((Q rows (nextBase base) 0).take 6) P0.val).take 5 at out0
  change (Q rows (nextBase base) 2).take 5=
    (step 1 ((Q rows (nextBase base) 1).take 5) P1.val).take 5 at out1
  have im75 : x76=seventh76 z75 J75.val := by
    have out := late.forward75
    rw [late.q75] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image75_seventh v75s z75 J75.val vvalues)
  have im76 : x77=sixth77 n76 x76 P76.val := by
    have out := out76
    rw [q76] at out
    exact (image_value _ _ 6 5 (by decide) out).trans
      (image76_sixth n76 x76 P76.val)
  have im77 : x78=sixth78 v77 x77 P77.val := by
    have out := out77
    rw [q77] at out
    exact (image_value _ _ 6 5 (by decide) out).trans
      (image77_sixth v77 x77 P77.val)
  have im78 : x79=sixth79 v78 x78 P78.val := by
    have out := out78
    rw [q78] at out
    exact (image_value _ _ 6 5 (by decide) out).trans
      (image78_sixth v78 x78 P78.val)
  have im79 : x0=nextSixth v79 x79 P79.val := by
    have out := out79
    rw [q79] at out
    exact (take_value _ _ 6 5 (by decide) out).trans
      (image79_sixth v79 x79 P79.val)
  have im0 : x1=nextFirstFifth z0 x0 P0.val := by
    have out := out0
    rw [q0] at out
    exact (image_value _ _ 5 4 (by decide) out).trans
      (image0_fifth z0 x0 P0.val)
  have rec76 := actual_link width rows hc base hb 76 6 (by decide) hw7
  change H rows base 76 6=(x76+H rows base 76 7)/10 at rec76
  rw [←flow.acut,←P76cut] at rec76
  have rec77 := actual_link width rows hc base hb 77 5 (by decide) hw6
  change H rows base 77 5=(x77+H rows base 77 6)/10 at rec77
  rw [←flow.bcut,←P77cut] at rec77
  have rec78 := actual_link width rows hc base hb 78 5 (by decide) hw6
  change H rows base 78 5=(x78+H rows base 78 6)/10 at rec78
  rw [←flow.ccut,←P78cut] at rec78
  have rec79 := link79 width rows hc base hb hw6
  change H rows base 79 5=(x79+H rows base 79 6)/10 at rec79
  rw [←flow.dcut,←P79cut] at rec79
  have rec0 := actual_link width rows hc (nextBase base) hbnext 0 5 (by decide) hw6
  change H rows (nextBase base) 0 5=(x0+H rows (nextBase base) 0 6)/10 at rec0
  rw [←sixone.A0cut,←P0cut] at rec0
  have rec1 := actual_link width rows hc (nextBase base) hbnext 1 4 (by decide) hw5
  change H rows (nextBase base) 1 4=(x1+H rows (nextBase base) 1 5)/10 at rec1
  rw [←sixone.A1cut,←P1cut] at rec1
  let t : Trace := {
    c71:=c71.val,e73:=J73.val,g75:=J75.val,t73:=t73,a73:=A73.val,
    u74:=u74s,v75:=v75s,p74:=p74,z75:=z75,c75:=V75.val,n76:=n76,
    x76:=x76,a76:=A76.val,r77:=v77,x77:=x77,b77:=B77.val,
    r78:=v78,x78:=x78,c78:=C78.val,r79:=v79,x79:=x79,d79:=D79.val,
    z0:=z0,x0:=x0,a0:=A0.val,y1:=y1,x1:=x1,a1:=A1.val,p2:=p2 }
  have chosen : Selected t := selected_of_equations
    c71 J73 J74 J75 P76 P77 P78 P79 P0 P1
    t73 A73.val u74s v75s p74 z75 V75.val n76 x76 A76.val v77 x77 B77.val
    v78 x78 C78.val v79 x79 D79.val z0 x0 A0.val y1 x1 A1.val p2
    ht late.link73 linear.1 linear.2.1 late.image73 late.image74 late.link75
    linear.2.2 im75 rec76 flow.rimage im76 rec77 flow.simage im77 rec78
    flow.timage im78 rec79 flow.zimage im79 rec0 sixone.yimage im0 rec1
    sixone.pimage late.incoming flow.selected sixone.selected
  refine ⟨t,P76,P77,P78,P79,P0,P1,?_,rfl,rfl,rfl,rfl,rfl⟩
  exact {
    width_seven := hw7
    c71cut := c71cut
    e73cut := late.J73cut
    g75cut := late.J75cut
    t73value := late.t73value
    a73cut := late.prior.prior.acut
    u74value := late.prior.prior.uvalue
    v75value := late.prior.prior.vvalue
    p74value := late.p74value
    z75value := late.z75value
    c75cut := late.prior.prior.ccut
    n76value := flow.nvalue
    x76value := rfl
    a76cut := flow.acut
    r77value := flow.rvalue
    x77value := rfl
    b77cut := flow.bcut
    r78value := flow.svalue
    x78value := rfl
    c78cut := flow.ccut
    r79value := flow.tvalue
    x79value := rfl
    d79cut := flow.dcut
    z0value := sixone.zvalue
    x0value := rfl
    a0cut := sixone.A0cut
    y1value := sixone.yvalue
    x1value := rfl
    a1cut := sixone.A1cut
    p2value := sixone.pvalue
    bounds := ⟨ext76.2,ext77.2,ext78.2,ext79.2,ext0.2,ext1.2⟩
    P76cut := P76cut
    P77cut := P77cut
    P78cut := P78cut
    P79cut := P79cut
    P0cut := P0cut
    P1cut := P1cut
    q75 := late.q75
    q76 := q76
    q77 := q77
    q78 := q78
    q79 := q79
    q0 := q0
    q1 := q1
    forward75 := late.forward75
    forward76 := out76
    forward77 := out77
    forward78 := out78
    forward79 := out79
    forward0 := out0
    forward1 := out1
    link76 := rec76
    link77 := rec77
    link78 := rec78
    link79 := rec79
    link0 := rec0
    link1 := rec1
    image75 := im75
    image76 := im76
    image77 := im77
    image78 := im78
    image79 := im79
    image0 := im0
    incoming := late.incoming
    flow := flow.selected
    source := sixone.selected
    selected := chosen }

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
  fourteen_trace : (Q rows base 69).getD 6 0=5 →
    (Q rows base 69).getD 7 0=14 →
    ∃ t : Trace, ∃ P76 P77 P78 P79 P0 P1 : Fin 2,
      TailProfile width rows base t P76 P77 P78 P79 P0 P1 ∧
      t.p2=p2 ∧ t.z0=z0 ∧ t.y1=y1 ∧ t.a0=A0.val ∧ t.a1=A1.val
  selected : (Q rows base 69).getD 6 0=5 →
    (Q rows base 69).getD 7 0=14 →
    p2=13 ∧ z0=5 ∧ y1=6 ∧ A0.val=1 ∧ A1.val=1
  next_row : (Q rows base 69).getD 6 0=5 →
    (Q rows base 69).getD 7 0=14 →
    (Q rows (nextBase base) 2).take 4=[3,9,15,13]

theorem profile_original (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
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
  have sixone : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1 :=
    root.prior.prior.prior.prior.prior.fifth
  have attached : (Q rows base 69).getD 6 0=5 →
      (Q rows base 69).getD 7 0=14 →
      ∃ t : Trace, ∃ P76 P77 P78 P79 P0 P1 : Fin 2,
        TailProfile width rows base t P76 P77 P78 P79 P0 P1 ∧
        t.p2=p2 ∧ t.z0=z0 ∧ t.y1=y1 ∧ t.a0=A0.val ∧ t.a1=A1.val := by
    intro five fourteen
    obtain ⟨s67,e68,n68,r69,e70,e71,w72e,J67,J68,I68,J69,J70,J71,early⟩ :=
      old.early_columns five
    obtain ⟨late72,t73,p74,z75,J72,J73,J74,J75,late⟩ := old.late_columns five
    have r14 : r69=14 := early.rvalue.trans fourteen
    have shape : w72e=2+J71.val := by
      have port := early.selected
      unfold Terminal69FiveSeventhColumnRefined.RawEarlyPort at port
      rw [r14] at port
      omega
    have same72 : late72=w72e := late.w72value.trans early.w72value.symm
    have ht : t73=8+J71.val := by
      have im := late.image72
      rw [same72,shape] at im
      exact im.trans (early_seventy_three J71.val J72.val
        (Nat.le_of_lt_succ J71.isLt) (Nat.le_of_lt_succ J72.isLt))
    exact profile_tail width rows hc base hb
      n73 u74s v75s n76 v77 v78 v79 z0 p72 y1 p2
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      late72 t73 p74 z75 J72 J73 J74 J75 J0 J1 J2 J3 J4 A0 A1 J71
      late sixone early.J71cut ht
  have selected : (Q rows base 69).getD 6 0=5 →
      (Q rows base 69).getD 7 0=14 →
      p2=13 ∧ z0=5 ∧ y1=6 ∧ A0.val=1 ∧ A1.val=1 := by
    intro five fourteen
    obtain ⟨t,P76,P77,P78,P79,P0,P1,tail,pt,zt,yt,a0t,a1t⟩ :=
      attached five fourteen
    have chosen := tail.selected
    unfold Selected at chosen
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  have nextrow : (Q rows base 69).getD 6 0=5 →
      (Q rows base 69).getD 7 0=14 →
      (Q rows (nextBase base) 2).take 4=[3,9,15,13] := by
    intro five fourteen
    have p13 := (selected five fourteen).1
    simpa only [p13] using sixone.phase2
  exact { prior:=old, fourteen_trace:=attached, selected:=selected, next_row:=nextrow }

theorem caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile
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

theorem caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_next_phase2
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=5 →
    (Q rows base 69).getD 7 0=14 →
    (Q rows (nextBase base) 2).take 4=[3,9,15,13] := by
  intro five fourteen
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.next_row five fourteen

#print axioms profile_tail
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_next_phase2
end W20ScalarT240.Terminal69FiveFourteenNextThirteen
