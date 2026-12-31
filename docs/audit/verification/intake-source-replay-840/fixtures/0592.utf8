import P196.W20ScalarT240.Terminal69FiveSeventhReturnSixthAlgebra
import P196.W20ScalarT240.Terminal69FiveSeventhNextPhase2Actual
import P196.W20ScalarT240.Terminal2FifteenPortsActual

namespace W20ScalarT240.Terminal69FiveSeventhReturnSixth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69FiveSeventhColumnRefined.Q
abbrev H := Terminal69FiveSeventhColumnRefined.H
private abbrev image_value := p196FiveThirteenImageValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

/-- The same early ReturnProfile is retained, including all sixteen old
witnesses. Fresh cuts 2/3/4 at depth5 and 5 at depth4 remain distinct. -/
structure ForwardProfile (width : Nat) (rows : List (List Nat)) (base p y w : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (l : Fin 2) (z2 x3 y4 u5 : Nat) (I2 I3 I4 I5 : Fin 2) : Prop where
  prior : Terminal2FifteenPorts.ReturnProfile width rows base p
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  width_five : 5≤width
  source_values : p=4 ∨ p=13
  phase1_values : y=2 ∨ y=6
  source1 : (Q rows base 1).take 5=[11,9,7,y,w]
  lcut : l.val=H rows base 1 5
  zvalue : z2=(Q rows base 2).getD 4 0
  xvalue : x3=(Q rows base 3).getD 4 0
  yvalue : y4=(Q rows base 4).getD 4 0
  uvalue : u5=(Q rows base 5).getD 3 0
  bounds : z2≤18 ∧ x3≤18 ∧ y4≤18 ∧ u5≤18
  I2cut : I2.val=H rows base 2 5
  I3cut : I3.val=H rows base 3 5
  I4cut : I4.val=H rows base 4 5
  I5cut : I5.val=H rows base 5 4
  q2 : (Q rows base 2).take 5=[3,9,15,p,z2]
  q3 : (Q rows base 3).take 5=[9,13,5,10,x3]
  q4 : (Q rows base 4).take 5=[0,7,12,0,y4]
  q5 : (Q rows base 5).take 4=[7,10,3,u5]
  forward1 : (Q rows base 2).take 5=
    (step 1 ((Q rows base 1).take 5) l.val).take 5
  forward2 : (Q rows base 3).take 5=
    (step 2 ((Q rows base 2).take 5) I2.val).take 5
  forward3 : (Q rows base 4).take 5=
    (step 3 ((Q rows base 3).take 5) I3.val).take 5
  forward4 : (Q rows base 5).take 4=
    (step 4 ((Q rows base 4).take 5) I4.val).take 4
  forward5 : (Q rows base 6).take 4=
    (step 5 ((Q rows base 5).take 4) I5.val).take 4
  link2 : B.val=(z2+I2.val)/10
  link3 : C.val=(x3+I3.val)/10
  link4 : D.val=(y4+I4.val)/10
  link5 : a5.val=(u5+I5.val)/10
  phase3_cut4_zero : C.val=0
  phase5_cut3_one : a5.val=1
  gate3 : (x3+I3.val)/10=0
  gate5 : (u5+I5.val)/10=1
  image1 : z2=secondFifth w l.val
  image2 : x3=thirdFifth p z2 I2.val
  image3 : y4=fourthFifth x3 I3.val
  image4 : u5=fifthFourth y4 I4.val
  middle : MiddlePort x3 I3.val y4 I4.val u5 I5.val
  selected_values : (x3=4 ∨ x3=8 ∨ x3=9) ∧ (u5=9 ∨ u5=10)

theorem profile_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p y w : Nat) (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (l : Fin 2)
    (old : Terminal2FifteenPorts.ReturnProfile width rows base p
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10)
    (values : p=4 ∨ p=13) (yvalues : y=2 ∨ y=6)
    (q1 : (Q rows base 1).take 5=[11,9,7,y,w])
    (lcut : l.val=H rows base 1 5)
    (out1 : (Q rows base 2).take 5=
      (step 1 ((Q rows base 1).take 5) l.val).take 5) :
    ∃ z2 x3 y4 u5 : Nat, ∃ I2 I3 I4 I5 : Fin 2,
      ForwardProfile width rows base p y w
        b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        l z2 x3 y4 u5 I2 I3 I4 I5 := by
  have shape := incoming_four_thirteen p B.val C.val D.val values old.port
  have q3four : (Q rows base 3).take 4=[9,13,5,10] := by
    simpa only [shape.1] using old.incoming.q3
  have q4four : (Q rows base 4).take 4=[0,7,12,0] := by
    simpa only [shape.2.1] using old.incoming.q4
  have q5three : (Q rows base 5).take 3=[7,10,3] := by
    simpa only [shape.2.2.2] using old.incoming.q5
  let z2 := (Q rows base 2).getD 4 0
  let x3 := (Q rows base 3).getD 4 0
  let y4 := (Q rows base 4).getD 4 0
  let u5 := (Q rows base 5).getD 3 0
  have ext2 := actual_extend width rows hc base hb 2 4 (by decide) hw
    [3,9,15,p] old.incoming.source_four
  have ext3 := actual_extend width rows hc base hb 3 4 (by decide) hw
    [9,13,5,10] q3four
  have ext4 := actual_extend width rows hc base hb 4 4 (by decide) hw
    [0,7,12,0] q4four
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  have ext5 := actual_extend width rows hc base hb 5 3 (by decide) hw4
    [7,10,3] q5three
  have q2 : (Q rows base 2).take 5=[3,9,15,p,z2] := ext2.1
  have q3 : (Q rows base 3).take 5=[9,13,5,10,x3] := ext3.1
  have q4 : (Q rows base 4).take 5=[0,7,12,0,y4] := ext4.1
  have q5 : (Q rows base 5).take 4=[7,10,3,u5] := ext5.1
  obtain ⟨I2,I2cut,out2⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 2 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨I3,I3cut,out3⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 3 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨I4,I4cut,out4⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 4 (by decide) 5 (by decide) hw 4 (by decide)
  obtain ⟨I5,I5cut,out5⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 5 (by decide) 4 (by decide) hw4 4 (by decide)
  change I2.val=H rows base 2 5 at I2cut
  change I3.val=H rows base 3 5 at I3cut
  change I4.val=H rows base 4 5 at I4cut
  change I5.val=H rows base 5 4 at I5cut
  change (Q rows base 3).take 5=
    (step 2 ((Q rows base 2).take 5) I2.val).take 5 at out2
  change (Q rows base 4).take 5=
    (step 3 ((Q rows base 3).take 5) I3.val).take 5 at out3
  change (Q rows base 5).take 4=
    (step 4 ((Q rows base 4).take 5) I4.val).take 4 at out4
  change (Q rows base 6).take 4=
    (step 5 ((Q rows base 5).take 4) I5.val).take 4 at out5
  have I2b : I2.val≤1 := Nat.le_of_lt_succ I2.isLt
  have I3b : I3.val≤1 := Nat.le_of_lt_succ I3.isLt
  have I4b : I4.val≤1 := Nat.le_of_lt_succ I4.isLt
  have I5b : I5.val≤1 := Nat.le_of_lt_succ I5.isLt
  have rec2 := actual_link width rows hc base hb 2 4 (by decide) hw
  have rec3 := actual_link width rows hc base hb 3 4 (by decide) hw
  have rec4 := actual_link width rows hc base hb 4 4 (by decide) hw
  have rec5 := actual_link width rows hc base hb 5 3 (by decide) hw4
  change H rows base 2 4=(z2+H rows base 2 5)/10 at rec2
  change H rows base 3 4=(x3+H rows base 3 5)/10 at rec3
  change H rows base 4 4=(y4+H rows base 4 5)/10 at rec4
  change H rows base 5 3=(u5+H rows base 5 4)/10 at rec5
  rw [←I2cut] at rec2
  rw [←I3cut] at rec3
  rw [←I4cut] at rec4
  rw [←I5cut] at rec5
  have link2 : B.val=(z2+I2.val)/10 := old.incoming.Bcut.trans rec2
  have link3 : C.val=(x3+I3.val)/10 := old.incoming.Ccut.trans rec3
  have link4 : D.val=(y4+I4.val)/10 := old.incoming.Dcut.trans rec4
  have link5 : a5.val=(u5+I5.val)/10 := old.future.acut.trans rec5
  have Czero : C.val=0 := shape.2.2.1
  have ten_three : Terminal5TenThird.Selection 3 a5.val c7.val := by
    simpa only [shape.2.2.2] using old.future.selected
  have aone : a5.val=1 :=
    Terminal2FifteenFifth.selected_three_inlet a5.val c7.val ten_three
  have gate3 : (x3+I3.val)/10=0 := link3.symm.trans Czero
  have gate5 : (u5+I5.val)/10=1 := link5.symm.trans aone
  have im1 : z2=secondFifth w l.val := by
    have out := out1
    rw [q1] at out
    exact (image_value _ _ 5 4 (by decide) out).trans
      (image1_fifth y w l.val yvalues)
  have im2 : x3=thirdFifth p z2 I2.val := by
    have out := out2
    rw [q2] at out
    have value := image_value _ _ 5 4 (by decide) out
    rw [Terminal2FifteenFifth.image2_five p z2 I2.val
      old.incoming.p_bound ext2.2 I2b] at value
    exact value
  have im3 : y4=fourthFifth x3 I3.val := by
    have out := out3
    rw [q3] at out
    exact (image_value _ _ 5 4 (by decide) out).trans
      (image3_fifth x3 I3.val)
  have im4 : u5=fifthFourth y4 I4.val := by
    have out := out4
    rw [q4] at out
    exact (image_value _ _ 4 3 (by decide) out).trans
      (image4_fourth y4 I4.val ext4.2 I4b)
  have middle := middle_port x3 I3.val y4 I4.val u5 I5.val
    I3b I4b I5b gate3 im3 im4 gate5
  exact ⟨z2,x3,y4,u5,I2,I3,I4,I5,{
    prior:=old,width_five:=hw,source_values:=values,phase1_values:=yvalues,
    source1:=q1,lcut:=lcut,zvalue:=rfl,xvalue:=rfl,yvalue:=rfl,uvalue:=rfl,
    bounds:=⟨ext2.2,ext3.2,ext4.2,ext5.2⟩,
    I2cut:=I2cut,I3cut:=I3cut,I4cut:=I4cut,I5cut:=I5cut,
    q2:=q2,q3:=q3,q4:=q4,q5:=q5,
    forward1:=out1,forward2:=out2,forward3:=out3,forward4:=out4,forward5:=out5,
    link2:=link2,link3:=link3,link4:=link4,link5:=link5,
    phase3_cut4_zero:=Czero,phase5_cut3_one:=aone,gate3:=gate3,gate5:=gate5,
    image1:=im1,image2:=im2,image3:=im3,image4:=im4,middle:=middle,
    selected_values:=middle_values x3 I3.val y4 I4.val u5 I5.val I4b middle }⟩


/-- Branch information inherited from the complete R13 or R14 return trace. -/
def SeedPort (r p z y a0 a1 n : Nat) : Prop :=
  (r=13 ∧ p=4 ∧ z=10 ∧ y=2 ∧ a1=0 ∧ (n≤5 ∨ n=9)) ∨
  (r=14 ∧ p=13 ∧ z=5 ∧ y=6 ∧ a0=1 ∧ a1=1 ∧ 13≤n ∧ n≤17)

def ReturnSixthPort (r p z y a0 a1 n : Nat) : Prop :=
  (r=13 ∧ p=4 ∧ z=10 ∧ y=2 ∧ a0=0 ∧ a1=0 ∧ (n=1 ∨ n=5 ∨ n=9)) ∨
  (r=14 ∧ p=13 ∧ z=5 ∧ y=6 ∧ a0=1 ∧ a1=1 ∧ (n=13 ∨ n=14 ∨ n=16))

def Phase2FifthPort (p z b : Nat) : Prop :=
  (p=4 ∧ z≤13 ∧ (z=0 ∨ z=4 ∨ z=5 ∨ z=13)) ∨
  (p=13 ∧ z≤9 ∧ (z=0 ∨ z=4 ∨ z=5 ∨ z=9) ∧ (z=9 → b=1))

/-- The coordinates and cuts below are taken from the retained return trace,
including its two actual edges across the wrapped early base. -/
structure SeedProfile (width : Nat) (rows : List (List Nat)) (base r p z y : Nat)
    (A0 A1 : Fin 2) (n w : Nat) (K0 L1 : Fin 2) : Prop where
  width_nine : 9≤width
  port : SeedPort r p z y A0.val A1.val n
  nvalue : n=(Q rows (nextBase base) 0).getD 5 0
  wvalue : w=(Q rows (nextBase base) 1).getD 4 0
  A0cut : A0.val=H rows (nextBase base) 0 5
  A1cut : A1.val=H rows (nextBase base) 1 4
  K0cut : K0.val=H rows (nextBase base) 0 6
  L1cut : L1.val=H rows (nextBase base) 1 5
  q0 : (Q rows (nextBase base) 0).take 6=[17,3,6,1,z,n]
  q1 : (Q rows (nextBase base) 1).take 5=[11,9,7,y,w]
  forward0 : (Q rows (nextBase base) 1).take 5=
    (step 0 ((Q rows (nextBase base) 0).take 6) K0.val).take 5
  forward1 : (Q rows (nextBase base) 2).take 5=
    (step 1 ((Q rows (nextBase base) 1).take 5) L1.val).take 5
  link0 : A0.val=(n+K0.val)/10
  link1 : A1.val=(w+L1.val)/10
  image0 : w=firstFifth z n K0.val

structure ReturnColumns (width : Nat) (rows : List (List Nat)) (base r p z y : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (A0 A1 : Fin 2) (n w : Nat) (K0 L1 : Fin 2)
    (z2 x3 y4 u5 : Nat) (I2 I3 I4 I5 : Fin 2) : Prop where
  seed : SeedProfile width rows base r p z y A0 A1 n w K0 L1
  forward : ForwardProfile width rows (nextBase base) p y w
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
    L1 z2 x3 y4 u5 I2 I3 I4 I5
  selected : ReturnSixthPort r p z y A0.val A1.val n
  phase2 : Phase2FifthPort p z2 I2.val

theorem profile_return_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r p z y : Nat) (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (A0 A1 : Fin 2) (n w : Nat) (K0 L1 : Fin 2)
    (old : Terminal2FifteenPorts.ReturnProfile width rows (nextBase base) p
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10)
    (seed : SeedProfile width rows base r p z y A0 A1 n w K0 L1) :
    ∃ z2 x3 y4 u5 : Nat, ∃ I2 I3 I4 I5 : Fin 2,
      ReturnColumns width rows base r p z y
        b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A0 A1 n w K0 L1 z2 x3 y4 u5 I2 I3 I4 I5 := by
  have pvalues : p=4 ∨ p=13 := by
    rcases seed.port with first | second
    · exact Or.inl first.2.1
    · exact Or.inr second.2.1
  have yvalues : y=2 ∨ y=6 := by
    rcases seed.port with first | second
    · exact Or.inl first.2.2.2.1
    · exact Or.inr second.2.2.2.1
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤9) seed.width_nine
  obtain ⟨z2,x3,y4,u5,I2,I3,I4,I5,forward⟩ := profile_forward
    width rows hc (nextBase base) (nextBase_allowed base hb) hw5
    p y w b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
    L1 old pvalues yvalues seed.q1 seed.L1cut seed.forward1
  have K0b : K0.val≤1 := Nat.le_of_lt_succ K0.isLt
  have L1b : L1.val≤1 := Nat.le_of_lt_succ L1.isLt
  have I2b : I2.val≤1 := Nat.le_of_lt_succ I2.isLt
  have joined : ReturnSixthPort r p z y A0.val A1.val n ∧
      Phase2FifthPort p z2 I2.val := by
    rcases seed.port with
      ⟨r13,p4,z10,y2,a1zero,nb⟩ | ⟨r14,p13,z5,y6,a0one,a1one,nlo,nhi⟩
    · have im0 : w=firstFifth 10 n K0.val := by
        simpa only [z10] using seed.image0
      have bound := thirteen_second_bound n K0.val w L1.val z2
        nb K0b L1b im0 forward.image1
      have im2 : x3=thirdFifth 4 z2 I2.val := by
        simpa only [p4] using forward.image2
      have zs := phase2_four_source_values z2 I2.val x3 bound I2b
        im2 forward.selected_values.1
      have result := thirteen_return_values n K0.val w L1.val z2
        nb K0b L1b im0 forward.image1 zs
      have a0zero : A0.val=0 := seed.link0.trans result.2
      exact ⟨Or.inl ⟨r13,p4,z10,y2,a0zero,a1zero,result.1⟩,
        Or.inl ⟨p4,bound,zs⟩⟩
    · have im0 : w=firstFifth 5 n K0.val := by
        simpa only [z5] using seed.image0
      have gate1 : (w+L1.val)/10=1 := seed.link1.symm.trans a1one
      have bound := fourteen_second_bound n K0.val w L1.val z2
        ⟨nlo,nhi⟩ K0b L1b im0 gate1 forward.image1
      have im2 : x3=thirdFifth 13 z2 I2.val := by
        simpa only [p13] using forward.image2
      have zs := phase2_thirteen_source_values z2 I2.val x3 bound I2b
        im2 forward.selected_values.1
      have result := fourteen_return_values n K0.val w L1.val z2
        ⟨nlo,nhi⟩ K0b L1b im0 gate1 forward.image1 zs.1
      exact ⟨Or.inr ⟨r14,p13,z5,y6,a0one,a1one,result⟩,
        Or.inr ⟨p13,bound,zs.1,zs.2⟩⟩
  exact ⟨z2,x3,y4,u5,I2,I3,I4,I5,{
    seed:=seed,forward:=forward,selected:=joined.1,phase2:=joined.2 }⟩

/-- The complete combined105-witness profile remains the prior. New
forward columns are conditional on the existing source69-seventh5 arm. -/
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
  prior : Terminal69FiveSeventhNextPhase2.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  incoming : Terminal2FifteenPorts.ReturnProfile width rows (nextBase base) p2
    b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  columns : (Q rows base 69).getD 6 0=5 →
    ∃ n0 w1 : Nat, ∃ K0 L1 : Fin 2,
    ∃ z2 x3 y4 u5 : Nat, ∃ I2 I3 I4 I5 : Fin 2,
      ReturnColumns width rows base ((Q rows base 69).getD 7 0) p2 z0 y1
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5
  five_port : (Q rows base 69).getD 6 0=5 →
    ReturnSixthPort ((Q rows base 69).getD 7 0) p2 z0 y1 A0.val A1.val
      ((Q rows (nextBase base) 0).getD 5 0)
  phase3_fifth : (Q rows base 69).getD 6 0=5 →
    (Q rows (nextBase base) 3).getD 4 0=4 ∨
      (Q rows (nextBase base) 3).getD 4 0=8 ∨
      (Q rows (nextBase base) 3).getD 4 0=9
  phase5_fourth : (Q rows base 69).getD 6 0=5 →
    (Q rows (nextBase base) 5).getD 3 0=9 ∨
      (Q rows (nextBase base) 5).getD 3 0=10
  five_return : (Q rows base 69).getD 6 0=5 →
    (((Q rows base 69).getD 7 0=13 ∧
      (Q rows (nextBase base) 2).take 4=[3,9,15,4] ∧
      ((Q rows (nextBase base) 0).getD 5 0=1 ∨
        (Q rows (nextBase base) 0).getD 5 0=5 ∨
        (Q rows (nextBase base) 0).getD 5 0=9) ∧
      H rows (nextBase base) 0 5=0) ∨
     ((Q rows base 69).getD 7 0=14 ∧
      (Q rows (nextBase base) 2).take 4=[3,9,15,13] ∧
      ((Q rows (nextBase base) 0).getD 5 0=13 ∨
        (Q rows (nextBase base) 0).getD 5 0=14 ∨
        (Q rows (nextBase base) 0).getD 5 0=16)))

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

    (old : Terminal69FiveSeventhNextPhase2.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have remaining := old.prior.prior
  have no9 := remaining.prior.prior.prior
  have refined := no9.prior.prior
  have root := refined.prior
  have sixone := root.prior.prior.prior.prior.prior
  have incoming : Terminal2FifteenPorts.ReturnProfile width rows (nextBase base) p2
      b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 :=
    sixone.prior.prior.incoming
  have seeds : (Q rows base 69).getD 6 0=5 →
      ∃ n0 w1 : Nat, ∃ K0 L1 : Fin 2,
        SeedProfile width rows base ((Q rows base 69).getD 7 0) p2 z0 y1
          A0 A1 n0 w1 K0 L1 := by
    intro five
    rcases old.five_port five with
      ⟨r13,p4,z10,y2,a1zero⟩ | ⟨r14,p13,z5,y6,a0one,a1one⟩
    · obtain ⟨w72e,t73,p74,z75,J72,J73,J74,J75,
        u76,r77new,s78,t79,n0,w1,J76,J77,J78,J79,K0,L1,col⟩ :=
        old.thirteen.thirteen_columns five r13
      have q0 : (Q rows (nextBase base) 0).take 6=[17,3,6,1,z0,n0] := by
        simpa only [z10] using col.qnext
      have q1 : (Q rows (nextBase base) 1).take 5=[11,9,7,y1,w1] := by
        simpa only [y2] using col.q1
      have image : w1=firstFifth z0 n0 K0.val := by
        have exact_image : w1=firstFifth 10 n0 K0.val := col.image0
        simpa only [z10] using exact_image
      exact ⟨n0,w1,K0,L1,{
        width_nine:=col.width_nine,
        port:=Or.inl ⟨r13,p4,z10,y2,a1zero,col.next_sixth⟩,
        nvalue:=col.nvalue,wvalue:=col.wvalue,
        A0cut:=col.early.A0cut,A1cut:=col.early.A1cut,
        K0cut:=col.K0cut,L1cut:=col.L1cut,
        q0:=q0,q1:=q1,forward0:=col.forward0,forward1:=col.forward1,
        link0:=col.link0,link1:=col.link1,image0:=image }⟩
    · obtain ⟨trace,P76,P77,P78,P79,P0,P1,col,samep,samez,samey,samea0,samea1⟩ :=
        old.fourteen.fourteen_trace five r14
      have chosen := col.selected
      rcases chosen with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nlo,nhi,_,_⟩
      have q0 : (Q rows (nextBase base) 0).take 6=[17,3,6,1,z0,trace.x0] := by
        simpa only [samez] using col.q0
      have q1 : (Q rows (nextBase base) 1).take 5=[11,9,7,y1,trace.x1] := by
        simpa only [samey] using col.q1
      have image : trace.x1=firstFifth z0 trace.x0 P0.val := by
        simpa only [Terminal69FiveFourteenNextThirteen.nextFirstFifth,
          firstFifth,samez] using col.image0
      exact ⟨trace.x0,trace.x1,P0,P1,{
        width_nine:=old.prior.five_width_nine five,
        port:=Or.inr ⟨r14,p13,z5,y6,a0one,a1one,nlo,nhi⟩,
        nvalue:=col.x0value,wvalue:=col.x1value,
        A0cut:=samea0.symm.trans col.a0cut,A1cut:=samea1.symm.trans col.a1cut,
        K0cut:=col.P0cut,L1cut:=col.P1cut,
        q0:=q0,q1:=q1,forward0:=col.forward0,forward1:=col.forward1,
        link0:=samea0.symm.trans col.link0,link1:=samea1.symm.trans col.link1,
        image0:=image }⟩
  have columns : (Q rows base 69).getD 6 0=5 →
      ∃ n0 w1 : Nat, ∃ K0 L1 : Fin 2,
      ∃ z2 x3 y4 u5 : Nat, ∃ I2 I3 I4 I5 : Fin 2,
        ReturnColumns width rows base ((Q rows base 69).getD 7 0) p2 z0 y1
          b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
          A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5 := by
    intro five
    obtain ⟨n0,w1,K0,L1,seed⟩ := seeds five
    obtain ⟨z2,x3,y4,u5,I2,I3,I4,I5,col⟩ := profile_return_columns
      width rows hc base hb ((Q rows base 69).getD 7 0) p2 z0 y1
      b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A0 A1 n0 w1 K0 L1 incoming seed
    exact ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,col⟩
  have selected : (Q rows base 69).getD 6 0=5 →
      ReturnSixthPort ((Q rows base 69).getD 7 0) p2 z0 y1 A0.val A1.val
        ((Q rows (nextBase base) 0).getD 5 0) := by
    intro five
    obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,col⟩ := columns five
    simpa only [col.seed.nvalue] using col.selected
  have phase3 : (Q rows base 69).getD 6 0=5 →
      (Q rows (nextBase base) 3).getD 4 0=4 ∨
        (Q rows (nextBase base) 3).getD 4 0=8 ∨
        (Q rows (nextBase base) 3).getD 4 0=9 := by
    intro five
    obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,col⟩ := columns five
    simpa only [col.forward.xvalue] using col.forward.selected_values.1
  have phase5 : (Q rows base 69).getD 6 0=5 →
      (Q rows (nextBase base) 5).getD 3 0=9 ∨
        (Q rows (nextBase base) 5).getD 3 0=10 := by
    intro five
    obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,col⟩ := columns five
    simpa only [col.forward.uvalue] using col.forward.selected_values.2
  refine {
    prior:=old,incoming:=incoming,columns:=columns,five_port:=selected,
    phase3_fifth:=phase3,phase5_fourth:=phase5,five_return:=?_ }
  intro five
  obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,col⟩ := columns five
  rcases col.selected with
    ⟨r13,p4,z10,y2,a0zero,a1zero,ns⟩ | ⟨r14,p13,z5,y6,a0one,a1one,ns⟩
  · have q2 : (Q rows (nextBase base) 2).take 4=[3,9,15,4] := by
      simpa only [p4] using incoming.incoming.source_four
    have nvalues : (Q rows (nextBase base) 0).getD 5 0=1 ∨
        (Q rows (nextBase base) 0).getD 5 0=5 ∨
        (Q rows (nextBase base) 0).getD 5 0=9 := by
      simpa only [col.seed.nvalue] using ns
    exact Or.inl ⟨r13,q2,nvalues,col.seed.A0cut.symm.trans a0zero⟩
  · have q2 : (Q rows (nextBase base) 2).take 4=[3,9,15,13] := by
      simpa only [p13] using incoming.incoming.source_four
    have nvalues : (Q rows (nextBase base) 0).getD 5 0=13 ∨
        (Q rows (nextBase base) 0).getD 5 0=14 ∨
        (Q rows (nextBase base) 0).getD 5 0=16 := by
      simpa only [col.seed.nvalue] using ns
    exact Or.inr ⟨r14,q2,nvalues⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_profile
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
    Terminal69FiveSeventhNextPhase2.caps_phase57_five_seventeen_four69two_seventh69_five_return_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (five : (Q rows base 69).getD 6 0=5) :
    (((Q rows base 69).getD 7 0=13 ∧
      (Q rows (nextBase base) 2).take 4=[3,9,15,4] ∧
      ((Q rows (nextBase base) 0).getD 5 0=1 ∨
        (Q rows (nextBase base) 0).getD 5 0=5 ∨
        (Q rows (nextBase base) 0).getD 5 0=9) ∧
      H rows (nextBase base) 0 5=0) ∨
     ((Q rows base 69).getD 7 0=14 ∧
      (Q rows (nextBase base) 2).take 4=[3,9,15,13] ∧
      ((Q rows (nextBase base) 0).getD 5 0=13 ∨
        (Q rows (nextBase base) 0).getD 5 0=14 ∨
        (Q rows (nextBase base) 0).getD 5 0=16))) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,full⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact full.five_return five

theorem caps_phase57_five_seventeen_four69two_seventh69_five_middle_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (five : (Q rows base 69).getD 6 0=5) :
    ((Q rows (nextBase base) 3).getD 4 0=4 ∨
      (Q rows (nextBase base) 3).getD 4 0=8 ∨
      (Q rows (nextBase base) 3).getD 4 0=9) ∧
    ((Q rows (nextBase base) 5).getD 3 0=9 ∨
      (Q rows (nextBase base) 5).getD 3 0=10) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,full⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact ⟨full.phase3_fifth five,full.phase5_fourth five⟩

#print axioms profile_forward
#print axioms profile_return_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_values
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_middle_values
end W20ScalarT240.Terminal69FiveSeventhReturnSixth
