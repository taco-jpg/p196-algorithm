import P196.W20ScalarT240.Terminal69SixSeventhSevenNinthFutureAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhSevenNinthActual

namespace W20ScalarT240.Terminal69SixSeventhSevenNinthFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69SixSeventhColumnRefined.Q
abbrev H := Terminal69SixSeventhColumnRefined.H
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink
private abbrev actual_edge := p196SeventySixOneNextEdge

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

theorem actual_link79_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width) :
    H rows base 79 5=((Q rows base 79).getD 5 0+H rows base 79 6)/10 := by
  have ht : base+79<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ports := edge_ports width (base+79) _ _ (actual_edge width rows hc _ ht)
  have length : (Q rows base 79).length=width := ports.1
  exact highCarryAt_eq (Q rows base 79) (scalarCarry (base+79)) 5
    (by rw [length]; omega)

/-- The four fresh inlets are phase78cut6, phase79cut6,
wrapped phase0cut6 and wrapped phase1cut5. -/
structure SevenColumns (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s78 t79 n0 w1 : Nat) (I78 I79 K0 L1 : Fin 2) : Prop where
  width_six : 6≤width
  svalue : s78=(Q rows base 78).getD 5 0
  tvalue : t79=(Q rows base 79).getD 5 0
  nvalue : n0=(Q rows (nextBase base) 0).getD 5 0
  wvalue : w1=(Q rows (nextBase base) 1).getD 4 0
  bounds : s78≤18 ∧ t79≤18 ∧ n0≤18 ∧ w1≤18
  I78cut : I78.val=H rows base 78 6
  I79cut : I79.val=H rows base 79 6
  K0cut : K0.val=H rows (nextBase base) 0 6
  L1cut : L1.val=H rows (nextBase base) 1 5
  old75zero : H rows base 75 6=0
  old77one : H rows base 77 5=1
  old78one : H rows base 78 5=1
  old79zero : H rows base 79 5=0
  early1one : H rows (nextBase base) 1 4=1
  phase75cut7one : H rows base 75 7=1
  phase77cut6one : H rows base 77 6=1
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,8,7]
  q76 : (Q rows base 76).take 7=[1,2,0,4,1,17,15]
  q77 : (Q rows base 77).take 6=[3,2,4,5,9,14]
  q78 : (Q rows base 78).take 6=[7,4,8,11,9,s78]
  q79 : (Q rows base 79).take 6=[8,11,12,10,2,t79]
  qnext : (Q rows (nextBase base) 0).take 6=[17,3,6,1,5,n0]
  q1 : (Q rows (nextBase base) 1).take 5=[11,9,7,6,w1]
  forward78 : (Q rows base 79).take 6=
    (step 78 ((Q rows base 78).take 6) I78.val).take 6
  forward79 : (Q rows (nextBase base) 0).take 6=
    step 79 ((Q rows base 79).take 6) I79.val
  forward0 : (Q rows (nextBase base) 1).take 5=
    (step 0 ((Q rows (nextBase base) 0).take 6) K0.val).take 5
  forward1 : (Q rows (nextBase base) 2).take 5=
    (step 1 ((Q rows (nextBase base) 1).take 5) L1.val).take 5
  link78 : H rows base 78 5=(s78+I78.val)/10
  link79 : H rows base 79 5=(t79+I79.val)/10
  link0 : H rows (nextBase base) 0 5=(n0+K0.val)/10
  link1 : H rows (nextBase base) 1 4=(w1+L1.val)/10
  image78 : t79=sixth79 s78 I78.val
  image79 : n0=nextSixth t79 I79.val
  image0 : w1=firstFifth n0 K0.val
  selected : s78=9 ∧ t79=0 ∧ I78.val=1 ∧ n0=I79.val
  small_next : n0≤1
  small_early : w1≤6

theorem profile_seven_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (p2 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77)
    (early : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1)
    (seven : v75=7) :
    ∃ s78 t79 n0 w1 : Nat, ∃ I78 I79 K0 L1 : Fin 2,
      SevenColumns width rows base s78 t79 n0 w1 I78 I79 K0 L1 := by
  have hw6 : 6≤width := by have bound := old.width_eight; omega
  have vzero : V75.val=0 := seven_low_gate J75.val V75.val
    (Nat.le_of_lt_succ J75.isLt) (by simpa only [seven] using old.link75)
  have n17 : n76=17 := by
    simpa only [vzero,Nat.add_zero] using old.incoming.2.2.2.2.1
  have v9 : v77=9 := by
    simpa only [vzero,Nat.add_zero] using old.incoming.2.2.2.2.2
  have flow := low_fifth_flow v77 v78 v79 z0 B77.val C78.val D79.val
    old.prior.prior.prior.selected v9
  have v78nine : v78=9 := flow.1
  have b77one : B77.val=1 := flow.2.1
  have c78one : C78.val=1 := flow.2.2.1
  have v79two : v79=2 := flow.2.2.2.1
  have q76model : (Q rows base 76).take 7=[1,2,0,4,1,17,z76] := by
    simpa only [n17] using old.q76
  have q77model : (Q rows base 77).take 6=[3,2,4,5,9,r77] := by
    simpa only [v9] using old.q77
  have rimage : r77=lowSixth77 z76 J76.val := by
    have model := old.forward76
    rw [q76model] at model
    exact old.r77value.trans ((image_value _ _ 6 5 (by decide) model).trans
      (image76_low_sixth z76 J76.val))
  have q78five : (Q rows base 78).take 5=[7,4,8,11,9] := by
    simpa only [v78nine] using old.prior.prior.prior.q78
  let s78 := (Q rows base 78).getD 5 0
  have ext78 := actual_extend width rows hc base hb 78 5
    (by decide) hw6 [7,4,8,11,9] q78five
  have q78six := ext78.1
  change (Q rows base 78).take 6=[7,4,8,11,9,s78] at q78six
  have sb : s78≤18 := ext78.2
  have simage : s78=sixth78 r77 J77.val := by
    have model := old.forward77
    rw [q77model] at model
    exact (image_value _ _ 6 5 (by decide) model).trans
      (image77_sixth r77 J77.val)
  obtain ⟨I78,I78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide)
    6 (by decide) hw6 6 (by decide)
  change I78.val=H rows base 78 6 at I78cut
  change (Q rows base 79).take 6=
    (step 78 ((Q rows base 78).take 6) I78.val).take 6 at out78
  let t79 := (Q rows base 79).getD 5 0
  have timage : t79=sixth79 s78 I78.val := by
    have model := out78
    rw [q78six] at model
    exact (image_value _ _ 6 5 (by decide) model).trans
      (image78_sixth s78 I78.val)
  have rec78 := actual_link width rows hc base hb 78 5 (by decide) hw6
  change H rows base 78 5=(s78+H rows base 78 6)/10 at rec78
  rw [←I78cut] at rec78
  have high78 : H rows base 78 5=1 :=
    old.prior.prior.prior.ccut.symm.trans c78one
  have gate78 : (s78+I78.val)/10=1 := rec78.symm.trans high78
  have zimage : z76=Terminal69EightSeventhSeventeenFuture.seventh76 7 J75.val := by
    simpa only [seven] using old.image75
  have tail := seven_tail z76 r77 s78 t79 J75.val J76.val J77.val I78.val
    (Nat.le_of_lt_succ J75.isLt) (Nat.le_of_lt_succ J76.isLt)
    (Nat.le_of_lt_succ J77.isLt) (Nat.le_of_lt_succ I78.isLt)
    zimage rimage simage timage gate78
  rcases tail with ⟨j75one,j77one,i78one,z15,r14,s9,t0⟩
  have q79zero : (Q rows base 79).take 6=[8,11,12,10,2,0] := by
    have model := out78
    rw [q78six,s9,i78one] at model
    change (Q rows base 79).take 6=[8,11,12,10,2,0] at model
    exact model
  have q79six : (Q rows base 79).take 6=[8,11,12,10,2,t79] := by
    simpa only [t0] using q79zero
  have ht79 : base+79<240 := by rcases hb with rfl | rfl | rfl <;> omega
  have ports79 := edge_ports width (base+79) _ _ (actual_edge width rows hc _ ht79)
  have tb : t79≤18 := ports79.2.2.1 t79
    (List.mem_of_mem_take (by rw [q79six]; simp))
  obtain ⟨I79,I79cut,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 6 (by decide) hw6
  change I79.val=H rows base 79 6 at I79cut
  have out79 := (ActualPrefixForward.partial_edge_forward 79 _ _ I79.val edge79).2
  change (Q rows (nextBase base) 0).take 6=
    step 79 ((Q rows base 79).take 6) I79.val at out79
  have rec79 := actual_link79_six width rows hc base hb hw6
  change H rows base 79 5=(t79+H rows base 79 6)/10 at rec79
  rw [←I79cut] at rec79
  have d79zero : D79.val=0 := by
    have link : D79.val=(t79+I79.val)/10 :=
      old.prior.prior.prior.dcut.trans rec79
    have ib := I79.isLt
    rw [t0] at link
    omega
  have z5 : z0=5 := by
    have selected := flow.2.2.2.2
    omega
  have early_fields := source_five_high y1 p2 A1.val
    (by simpa only [z5] using early.selected)
  have y6 : y1=6 := early_fields.1
  have early1one : H rows (nextBase base) 1 4=1 :=
    early.A1cut.symm.trans early_fields.2.2
  have hbnext := nextBase_allowed base hb
  have qnextfive : (Q rows (nextBase base) 0).take 5=[17,3,6,1,5] := by
    simpa only [z5] using early.source5
  let n0 := (Q rows (nextBase base) 0).getD 5 0
  have ext0 := actual_extend width rows hc (nextBase base) hbnext 0 5
    (by decide) hw6 [17,3,6,1,5] qnextfive
  have qnextsix := ext0.1
  change (Q rows (nextBase base) 0).take 6=[17,3,6,1,5,n0] at qnextsix
  have nb : n0≤18 := ext0.2
  have nimage : n0=nextSixth t79 I79.val := by
    have model := out79
    rw [q79six] at model
    exact (take_value _ _ 6 5 (by decide) model).trans
      (image79_sixth t79 I79.val)
  have nsmall := zero_next_sixth t79 I79.val n0 t0
    (Nat.le_of_lt_succ I79.isLt) nimage
  have q1four : (Q rows (nextBase base) 1).take 4=[11,9,7,6] := by
    simpa only [y6] using early.q1
  let w1 := (Q rows (nextBase base) 1).getD 4 0
  have ext1 := actual_extend width rows hc (nextBase base) hbnext 1 4
    (by decide) (by omega) [11,9,7,6] q1four
  have q1five := ext1.1
  change (Q rows (nextBase base) 1).take 5=[11,9,7,6,w1] at q1five
  have wb : w1≤18 := ext1.2
  obtain ⟨K0,K0cut,out0⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hbnext 0 (by decide)
    6 (by decide) hw6 5 (by decide)
  change K0.val=H rows (nextBase base) 0 6 at K0cut
  change (Q rows (nextBase base) 1).take 5=
    (step 0 ((Q rows (nextBase base) 0).take 6) K0.val).take 5 at out0
  have wimage : w1=firstFifth n0 K0.val := by
    have model := out0
    rw [qnextsix] at model
    exact (image_value _ _ 5 4 (by decide) model).trans
      (image0_fifth n0 K0.val)
  obtain ⟨L1,L1cut,out1⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc (nextBase base) hbnext 1 (by decide)
    5 (by decide) (by omega) 5 (by decide)
  change L1.val=H rows (nextBase base) 1 5 at L1cut
  change (Q rows (nextBase base) 2).take 5=
    (step 1 ((Q rows (nextBase base) 1).take 5) L1.val).take 5 at out1
  have rec0 := actual_link width rows hc (nextBase base) hbnext 0 5 (by decide) hw6
  change H rows (nextBase base) 0 5=(n0+H rows (nextBase base) 0 6)/10 at rec0
  rw [←K0cut] at rec0
  have rec1 := actual_link width rows hc (nextBase base) hbnext 1 4
    (by decide) (by omega)
  change H rows (nextBase base) 1 4=(w1+H rows (nextBase base) 1 5)/10 at rec1
  rw [←L1cut] at rec1
  have wsmall := wrapped_fifth_upper n0 K0.val w1 nsmall.2
    (Nat.le_of_lt_succ K0.isLt) wimage
  exact ⟨s78,t79,n0,w1,I78,I79,K0,L1,{
    width_six := hw6, svalue := rfl, tvalue := rfl, nvalue := rfl, wvalue := rfl
    bounds := ⟨sb,tb,nb,wb⟩
    I78cut := I78cut, I79cut := I79cut, K0cut := K0cut, L1cut := L1cut
    old75zero := old.prior.prior.ccut.symm.trans vzero
    old77one := old.prior.prior.prior.bcut.symm.trans b77one
    old78one := high78
    old79zero := old.prior.prior.prior.dcut.symm.trans d79zero
    early1one := early1one
    phase75cut7one := old.J75cut.symm.trans j75one
    phase77cut6one := old.J77cut.symm.trans j77one
    q75 := by simpa only [seven] using old.q75
    q76 := by simpa only [z15] using q76model
    q77 := by simpa only [r14] using q77model
    q78 := q78six, q79 := q79six, qnext := qnextsix, q1 := q1five
    forward78 := out78, forward79 := out79, forward0 := out0, forward1 := out1
    link78 := rec78, link79 := rec79, link0 := rec0, link1 := rec1
    image78 := timage, image79 := nimage, image0 := wimage
    selected := ⟨s9,t0,i78one,nsmall.1⟩
    small_next := nsmall.2, small_early := wsmall }⟩

theorem seven_columns_impossible
    (width : Nat) (rows : List (List Nat)) (base s78 t79 n0 w1 : Nat)
    (I78 I79 K0 L1 : Fin 2)
    (col : SevenColumns width rows base s78 t79 n0 w1 I78 I79 K0 L1) : False := by
  exact wrapped_gate_impossible n0 K0.val w1 L1.val col.small_next
    (Nat.le_of_lt_succ K0.isLt) (Nat.le_of_lt_succ L1.isLt)
    col.image0 (col.link1.symm.trans col.early1one)

theorem profile_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (p2 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77)
    (early : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1)
    (seven : v75=7) : False := by
  obtain ⟨s78,t79,n0,w1,I78,I79,K0,L1,col⟩ := profile_seven_columns
    width rows hc base hb n73 u74s v75s n76 v77 v78 v79 z0 p72
    A73 U74 V75 A76 B77 C78 D79 D72 C72
    u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77
    p2 y1 J0 J1 J2 J3 J4 A0 A1 old early seven
  exact seven_columns_impossible width rows base s78 t79 n0 w1 I78 I79 K0 L1 col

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
  prior : Terminal69SixSeventhSevenNinth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  ancestor66 : (Q rows base 69).getD 6 0=6 →
    (Q rows base 67).getD 7 0=7 →
    (Q rows base 69).getD 7 0=8 →
    (Q rows base 66).getD 7 0=15 ∧
      (Q rows base 66).getD 8 0=9 ∧ H rows base 66 9=0
  seven_columns : (Q rows base 69).getD 6 0=6 →
    (Q rows base 75).getD 6 0=7 →
    ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
      Terminal69SixSeventhFuturePorts.FutureColumns width rows base
        n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        new70 new71 new72 new73 new74 new75 new76 new77
        j70 j71 j72 j73 j74 j75 j76 j77 ∧
      ∃ s78 t79 n0 w1 : Nat, ∃ I78 I79 K0 L1 : Fin 2,
        SevenColumns width rows base s78 t79 n0 w1 I78 I79 K0 L1
  phase75_not_seven : (Q rows base 69).getD 6 0=6 →
    (Q rows base 75).getD 6 0≠7
  seven_eight_values : (Q rows base 69).getD 6 0=6 →
    (Q rows base 67).getD 7 0=7 →
    (Q rows base 69).getD 7 0=8 →
    (Q rows base 75).getD 6 0∈[8,9,10]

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
    (old : Terminal69SixSeventhSevenNinth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have early : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)
      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1 :=
    old.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.fifth
  have ancestor66 : (Q rows base 69).getD 6 0=6 →
      (Q rows base 67).getD 7 0=7 →
      (Q rows base 69).getD 7 0=8 →
      (Q rows base 66).getD 7 0=15 ∧
        (Q rows base 66).getD 8 0=9 ∧ H rows base 66 9=0 := by
    intro six seven eight
    obtain ⟨s67,e68,n68,r69,t66,r66,m67,J66,I66,J67,I67,I68,col⟩ :=
      old.prior.columns six
    have s7 : s67=7 := col.svalue.trans seven
    have r8 : r69=8 := col.vvalue.trans eight
    have selected := Terminal69SixSeventhSevenNinth.source_seven_eight
      s67 m67 I67.val n68 r69 col.selected s7 r8
    have first : Terminal69SixSeventhNinthAncestry.FirstPort 7 t66 := by
      simpa only [s7] using col.source_port
    have image : 5=Terminal69SixSeventhNinthAncestry.ninth67 t66 r66 I66.val := by
      simpa only [selected.1] using col.image66
    have result := seven_five_ancestor t66 r66 I66.val first
      col.bounds.2.1 (Nat.le_of_lt_succ I66.isLt) image
    exact ⟨col.tvalue.symm.trans result.1,
      col.rvalue.symm.trans result.2.1,col.I66cut.symm.trans result.2.2⟩
  have columns : (Q rows base 69).getD 6 0=6 →
      (Q rows base 75).getD 6 0=7 →
      ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
      Terminal69SixSeventhFuturePorts.FutureColumns width rows base
        n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        new70 new71 new72 new73 new74 new75 new76 new77
        j70 j71 j72 j73 j74 j75 j76 j77 ∧
      ∃ s78 t79 n0 w1 : Nat, ∃ I78 I79 K0 L1 : Fin 2,
        SevenColumns width rows base s78 t79 n0 w1 I78 I79 K0 L1 := by
    intro six seven
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,
      j70,j71,j72,j73,j74,j75,j76,j77,futurecol⟩ :=
      old.future.future_columns six
    have v7 : new75=7 := futurecol.prior.v75value.trans seven
    have fresh := profile_seven_columns width rows hc base hb
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      new70 new71 new72 new73 new74 new75 new76 new77
      j70 j71 j72 j73 j74 j75 j76 j77
      p2 y1 J0 J1 J2 J3 J4 A0 A1 futurecol.prior early v7
    exact ⟨new70,new71,new72,new73,new74,new75,new76,new77,
      j70,j71,j72,j73,j74,j75,j76,j77,futurecol,fresh⟩
  have not_seven : (Q rows base 69).getD 6 0=6 →
      (Q rows base 75).getD 6 0≠7 := by
    intro six seven
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,
      j70,j71,j72,j73,j74,j75,j76,j77,futurecol,
      s78,t79,n0,w1,I78,I79,K0,L1,col⟩ := columns six seven
    exact seven_columns_impossible width rows base s78 t79 n0 w1 I78 I79 K0 L1 col
  have values : (Q rows base 69).getD 6 0=6 →
      (Q rows base 67).getD 7 0=7 →
      (Q rows base 69).getD 7 0=8 →
      (Q rows base 75).getD 6 0∈[8,9,10] := by
    intro six seven eight
    exact late_without_seven _ (old.seven_eight six seven eight).phase75_seventh_values
      (not_seven six)
  exact { prior := old, ancestor66 := ancestor66, seven_columns := columns,
    phase75_not_seven := not_seven, seven_eight_values := values }

theorem caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_profile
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
    Terminal69SixSeventhSevenNinth.caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩


theorem caps_phase57_five_seventeen_four69two_seventh69_six_phase75_not_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (six : (Q rows base 69).getD 6 0=6) :
    (Q rows base 75).getD 6 0≠7 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.phase75_not_seven six


theorem caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (six : (Q rows base 69).getD 6 0=6)
    (seven : (Q rows base 67).getD 7 0=7)
    (eight : (Q rows base 69).getD 7 0=8) : (Q rows base 75).getD 6 0∈[8,9,10] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.seven_eight_values six seven eight


#print axioms actual_link79_six
#print axioms profile_seven_columns
#print axioms seven_columns_impossible
#print axioms profile_seven_excluded
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_phase75_not_seven
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_future_values
end W20ScalarT240.Terminal69SixSeventhSevenNinthFuture
