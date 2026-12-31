import P196.W20ScalarT240.Terminal5TenThreeNineFutureAlgebra
import P196.W20ScalarT240.Terminal69FiveSeventhReturnSixthActual
import P196.W20ScalarT240.Terminal11SevenFutureActual

namespace W20ScalarT240.Terminal5TenThreeNineFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69FiveSeventhReturnSixth.Q
abbrev H := Terminal69FiveSeventhReturnSixth.H
private abbrev image_value := p196FiveThirteenImageValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

/-- All six cuts and all five further coordinates supplied by the accepted
phase11 future remain attached to the same actual rows. -/
structure ElevenHistory (width : Nat) (rows : List (List Nat)) (base t : Nat)
    (a b c d e f s u v w z : Nat) : Prop where
  source_bound : t≤9
  bounds : a≤1 ∧ b≤1 ∧ c≤1 ∧ d≤1 ∧ e≤1 ∧ f≤1
  acut : a=H rows base 11 3
  bcut : b=H rows base 12 3
  ccut : c=H rows base 13 2
  dcut : d=H rows base 14 2
  ecut : e=H rows base 15 2
  fcut : f=H rows base 16 2
  trace : Terminal11SevenFuture.FutureTrace t a b c d e f s u v w z
  profile : Terminal11SevenFuture.FutureProfile t a c e u v w z
  q12 : (Q rows base 12).take 3=[3,14,s]
  q13 : (Q rows base 13).take 2=[8,u]
  q14 : (Q rows base 14).take 2=[17,v]
  q15 : (Q rows base 15).take 2=[8,w]
  q16 : (Q rows base 16).take 2=[17,z]
  q17 : (Q rows base 17).take 1=[10]

/-- The old TenThird witnesses are retained. A is the supplied phase5 cut4,
and B,C,D,E,F are five separate actual cuts at depths4,4,4,3,3. -/
structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base u : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (A B C D E F : Fin 2) (v w x y z t : Nat) : Prop where
  prior : Terminal5TenThird.ActualProfile width rows base 3
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  width_four : 4≤width
  source : (Q rows base 5).take 4=[7,10,3,u]
  source_values : u=9 ∨ u=10
  Acut : A.val=H rows base 5 4
  Bcut : B.val=H rows base 6 4
  Ccut : C.val=H rows base 7 4
  Dcut : D.val=H rows base 8 4
  Ecut : E.val=H rows base 9 3
  Fcut : F.val=H rows base 10 3
  vvalue : v=(Q rows base 6).getD 3 0
  wvalue : w=(Q rows base 7).getD 3 0
  xvalue : x=(Q rows base 8).getD 3 0
  yvalue : y=(Q rows base 9).getD 2 0
  zvalue : z=(Q rows base 10).getD 2 0
  tvalue : t=(Q rows base 11).getD 2 0
  bounds : v≤18 ∧ w≤18 ∧ x≤18 ∧ y≤18 ∧ z≤18 ∧ t≤18
  q6 : (Q rows base 6).take 4=[15,0,8,v]
  q7 : (Q rows base 7).take 4=[10,6,8,w]
  q8 : (Q rows base 8).take 4=[1,13,17,x]
  q9 : (Q rows base 9).take 3=[5,12,y]
  q10 : (Q rows base 10).take 3=[11,5,z]
  q11 : (Q rows base 11).take 3=[1,7,t]
  forward5 : (Q rows base 6).take 4=
    (step 5 ((Q rows base 5).take 4) A.val).take 4
  forward6 : (Q rows base 7).take 4=
    (step 6 ((Q rows base 6).take 4) B.val).take 4
  forward7 : (Q rows base 8).take 4=
    (step 7 ((Q rows base 7).take 4) C.val).take 4
  forward8 : (Q rows base 9).take 3=
    (step 8 ((Q rows base 8).take 4) D.val).take 3
  forward9 : (Q rows base 10).take 3=
    (step 9 ((Q rows base 9).take 3) E.val).take 3
  forward10 : (Q rows base 11).take 3=
    (step 10 ((Q rows base 10).take 3) F.val).take 3
  link5 : a5.val=(u+A.val)/10
  link6 : b6.val=(v+B.val)/10
  link7 : c7.val=(w+C.val)/10
  link8 : d8.val=(x+D.val)/10
  link9 : e9.val=(y+E.val)/10
  link10 : f10.val=(z+F.val)/10
  image5 : v=fourth6 u A.val
  image6 : w=fourth7 v B.val
  image7 : x=fourth8 w C.val
  image8 : y=third9 x D.val
  image9 : z=third10 y E.val
  image10 : t=third11 z F.val
  phase5_cut3_one : a5.val=1
  phase7_cut3_one : c7.val=1
  phase9_cut2_one : e9.val=1
  selected : Selected u A.val B.val C.val E.val v w x y z t
  old_selected : b6.val=0 ∧ d8.val=1 ∧ f10.val=1
  future : ∃ a11 b12 c13 d14 e15 f16 s12 u13 v14 w15 z16 : Nat,
    ElevenHistory width rows base t a11 b12 c13 d14 e15 f16 s12 u13 v14 w15 z16
  future_values :
    H rows base 11 3=0 ∧ H rows base 13 2=0 ∧ H rows base 15 2=1 ∧
    (Q rows base 12).take 3=[3,14,12] ∧
    (Q rows base 13).take 2=[8,8] ∧
    (Q rows base 14).take 2=[17,16] ∧
    (Q rows base 15).take 2=[8,15] ∧
    (Q rows base 16).take 2=[17,11] ∧ (Q rows base 17).take 1=[10]

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (u : Nat) (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2) (A : Fin 2)
    (old : Terminal5TenThird.ActualProfile width rows base 3
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10)
    (source : (Q rows base 5).take 4=[7,10,3,u])
    (choices : u=9 ∨ u=10)
    (Acut : A.val=H rows base 5 4)
    (out5 : (Q rows base 6).take 4=
      (step 5 ((Q rows base 5).take 4) A.val).take 4) :
    ∃ B C D E F : Fin 2, ∃ v w x y z t : Nat,
      ColumnProfile width rows base u p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A B C D E F v w x y z t := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤4) hw
  have ac := selected_three_cuts a5.val c7.val old.selected
  have oldb : b6.val≤1 := Nat.le_of_lt_succ b6.isLt
  have q6three : (Q rows base 6).take 3=[15,0,8] := by
    have q := old.q6
    rw [ac.1] at q
    exact q
  have third7 : Terminal5TenThird.v7
      (Terminal5TenThird.u6 3 a5.val) b6.val=8 := by
    rw [ac.1]
    exact old_third7 b6.val oldb
  have q7three : (Q rows base 7).take 3=[10,6,8] := by
    simpa only [third7] using old.q7
  have q8three : (Q rows base 8).take 3=[1,13,17] := by
    have q := old.q8
    rw [third7,ac.2] at q
    exact q
  have q9two : (Q rows base 9).take 2=[5,12] := by
    simpa only [old.phase9_second] using old.q9
  have q10two : (Q rows base 10).take 2=[11,5] := by
    have q := old.q10
    rw [old.phase9_second,old.phase9_cut2_one] at q
    exact q
  have q11two : (Q rows base 11).take 2=[1,7] := by
    simpa only [old.phase11_seven] using old.q11
  let v := (Q rows base 6).getD 3 0
  let w := (Q rows base 7).getD 3 0
  let x := (Q rows base 8).getD 3 0
  let y := (Q rows base 9).getD 2 0
  let z := (Q rows base 10).getD 2 0
  let t := (Q rows base 11).getD 2 0
  have ext6 := actual_extend width rows hc base hb 6 3 (by decide) hw
    [15,0,8] q6three
  have ext7 := actual_extend width rows hc base hb 7 3 (by decide) hw
    [10,6,8] q7three
  have ext8 := actual_extend width rows hc base hb 8 3 (by decide) hw
    [1,13,17] q8three
  have ext9 := actual_extend width rows hc base hb 9 2 (by decide) hw3
    [5,12] q9two
  have ext10 := actual_extend width rows hc base hb 10 2 (by decide) hw3
    [11,5] q10two
  have ext11 := actual_extend width rows hc base hb 11 2 (by decide) hw3
    [1,7] q11two
  have q6 : (Q rows base 6).take 4=[15,0,8,v] := ext6.1
  have q7 : (Q rows base 7).take 4=[10,6,8,w] := ext7.1
  have q8 : (Q rows base 8).take 4=[1,13,17,x] := ext8.1
  have q9 : (Q rows base 9).take 3=[5,12,y] := ext9.1
  have q10 : (Q rows base 10).take 3=[11,5,z] := ext10.1
  have q11 : (Q rows base 11).take 3=[1,7,t] := ext11.1
  obtain ⟨B,Bcut,out6⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 6 (by decide) 4 (by decide) hw 4 (by decide)
  obtain ⟨C,Ccut,out7⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 7 (by decide) 4 (by decide) hw 4 (by decide)
  obtain ⟨D,Dcut,out8⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 8 (by decide) 4 (by decide) hw 3 (by decide)
  obtain ⟨E,Ecut,out9⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 9 (by decide) 3 (by decide) hw3 3 (by decide)
  obtain ⟨F,Fcut,out10⟩ := ActualPrefixForward.caps_forward_prefix
    width rows hc base hb 10 (by decide) 3 (by decide) hw3 3 (by decide)
  change B.val=H rows base 6 4 at Bcut
  change C.val=H rows base 7 4 at Ccut
  change D.val=H rows base 8 4 at Dcut
  change E.val=H rows base 9 3 at Ecut
  change F.val=H rows base 10 3 at Fcut
  change (Q rows base 7).take 4=
    (step 6 ((Q rows base 6).take 4) B.val).take 4 at out6
  change (Q rows base 8).take 4=
    (step 7 ((Q rows base 7).take 4) C.val).take 4 at out7
  change (Q rows base 9).take 3=
    (step 8 ((Q rows base 8).take 4) D.val).take 3 at out8
  change (Q rows base 10).take 3=
    (step 9 ((Q rows base 9).take 3) E.val).take 3 at out9
  change (Q rows base 11).take 3=
    (step 10 ((Q rows base 10).take 3) F.val).take 3 at out10
  have Ab : A.val≤1 := Nat.le_of_lt_succ A.isLt
  have Bb : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have Cb : C.val≤1 := Nat.le_of_lt_succ C.isLt
  have Db : D.val≤1 := Nat.le_of_lt_succ D.isLt
  have Eb : E.val≤1 := Nat.le_of_lt_succ E.isLt
  have Fb : F.val≤1 := Nat.le_of_lt_succ F.isLt
  have uactual : (Q rows base 5).getD 3 0=u :=
    image_value (Q rows base 5) [7,10,3,u] 4 3 (by decide) source
  have rec5 := actual_link width rows hc base hb 5 3 (by decide) hw
  have rec6 := actual_link width rows hc base hb 6 3 (by decide) hw
  have rec7 := actual_link width rows hc base hb 7 3 (by decide) hw
  have rec8 := actual_link width rows hc base hb 8 3 (by decide) hw
  have rec9 := actual_link width rows hc base hb 9 2 (by decide) hw3
  have rec10 := actual_link width rows hc base hb 10 2 (by decide) hw3
  change H rows base 5 3=((Q rows base 5).getD 3 0+H rows base 5 4)/10 at rec5
  change H rows base 6 3=(v+H rows base 6 4)/10 at rec6
  change H rows base 7 3=(w+H rows base 7 4)/10 at rec7
  change H rows base 8 3=(x+H rows base 8 4)/10 at rec8
  change H rows base 9 2=(y+H rows base 9 3)/10 at rec9
  change H rows base 10 2=(z+H rows base 10 3)/10 at rec10
  rw [uactual,←Acut] at rec5
  rw [←Bcut] at rec6
  rw [←Ccut] at rec7
  rw [←Dcut] at rec8
  rw [←Ecut] at rec9
  rw [←Fcut] at rec10
  have link5 : a5.val=(u+A.val)/10 := old.acut.trans rec5
  have link6 : b6.val=(v+B.val)/10 := old.bcut.trans rec6
  have link7 : c7.val=(w+C.val)/10 := old.ccut.trans rec7
  have link8 : d8.val=(x+D.val)/10 := old.dcut.trans rec8
  have link9 : e9.val=(y+E.val)/10 := old.ecut.trans rec9
  have link10 : f10.val=(z+F.val)/10 := old.fcut.trans rec10
  have im5 : v=fourth6 u A.val := by
    have out := out5
    rw [source] at out
    exact (image_value _ _ 4 3 (by decide) out).trans (image5_fourth u A.val)
  have im6 : w=fourth7 v B.val := by
    have out := out6
    rw [q6] at out
    exact (image_value _ _ 4 3 (by decide) out).trans (image6_fourth v B.val)
  have im7 : x=fourth8 w C.val := by
    have out := out7
    rw [q7] at out
    exact (image_value _ _ 4 3 (by decide) out).trans (image7_fourth w C.val)
  have im8 : y=third9 x D.val := by
    have out := out8
    rw [q8] at out
    exact (image_value _ _ 3 2 (by decide) out).trans (image8_third x D.val)
  have im9 : z=third10 y E.val := by
    have out := out9
    rw [q9] at out
    exact (image_value _ _ 3 2 (by decide) out).trans (image9_third y E.val)
  have im10 : t=third11 z F.val := by
    have out := out10
    rw [q10] at out
    exact (image_value _ _ 3 2 (by decide) out).trans (image10_third z F.val)
  have gate5 : (u+A.val)/10=1 := link5.symm.trans ac.1
  have gate7 : (w+C.val)/10=1 := link7.symm.trans ac.2
  have gate9 : (y+E.val)/10=1 := link9.symm.trans old.phase9_cut2_one
  have nine := nine_forced u A.val B.val C.val D.val E.val v w x y
    Ab Bb Cb Db Eb choices gate5 im5 im6 im7 im8 gate7 gate9
  have zexpr := third10_expression B.val C.val E.val y z
    Bb Cb Eb nine.2.2.2.2.2 im9
  have lower : 6≤t := third11_lower z F.val t zexpr.2.1 zexpr.2.2 Fb im10
  obtain ⟨tb,a11,b12,c13,d14,e15,f16,s12,u13,v14,w15,z16,
      a11b,b12b,c13b,d14b,e15b,f16b,a11cut,b12cut,c13cut,d14cut,e15cut,f16cut,
      trace,future,q12,q13,q14,q15,q16,q17⟩ :=
    Terminal11SevenFuture.caps_phase11_17_future_profile
      width rows hc base hb hw3 t q11
  have future_selected := Terminal11SevenFuture.profile_lower_six
    t a11 c13 e15 u13 v14 w15 z16 lower future
  have port := selected u A.val B.val C.val D.val E.val F.val v w x y z t
    Ab Bb Cb Db Eb Fb choices gate5 im5 im6 im7 im8 im9 im10
    gate7 gate9 future_selected.1
  have port_copy := port
  rcases port_copy with ⟨u9,Aone,Bzero,Cone,Eone,v9,w17,x15,y14,zten,tsix⟩
  have b6zero : b6.val=0 := by
    rw [v9,Bzero] at link6
    exact link6
  have d8one : d8.val=1 := by
    rw [x15] at link8
    omega
  have f10one : f10.val=1 := by
    rw [zten] at link10
    omega
  obtain ⟨_t6,a11zero,c13zero,e15one,u13eight,v14sixteen,w15fifteen,z16eleven⟩ :=
    future_selected
  have s12twelve : s12=12 := by
    simpa only [tsix,a11zero] using trace.2.1
  refine ⟨B,C,D,E,F,v,w,x,y,z,t,{
    prior:=old,width_four:=hw,source:=source,source_values:=choices,
    Acut:=Acut,Bcut:=Bcut,Ccut:=Ccut,Dcut:=Dcut,Ecut:=Ecut,Fcut:=Fcut,
    vvalue:=rfl,wvalue:=rfl,xvalue:=rfl,yvalue:=rfl,zvalue:=rfl,tvalue:=rfl,
    bounds:=⟨ext6.2,ext7.2,ext8.2,ext9.2,ext10.2,ext11.2⟩,
    q6:=q6,q7:=q7,q8:=q8,q9:=q9,q10:=q10,q11:=q11,
    forward5:=out5,forward6:=out6,forward7:=out7,forward8:=out8,
    forward9:=out9,forward10:=out10,
    link5:=link5,link6:=link6,link7:=link7,link8:=link8,link9:=link9,link10:=link10,
    image5:=im5,image6:=im6,image7:=im7,image8:=im8,image9:=im9,image10:=im10,
    phase5_cut3_one:=ac.1,phase7_cut3_one:=ac.2,phase9_cut2_one:=old.phase9_cut2_one,
    selected:=port,old_selected:=⟨b6zero,d8one,f10one⟩,
    future:=⟨a11,b12,c13,d14,e15,f16,s12,u13,v14,w15,z16,{
      source_bound:=tb,bounds:=⟨a11b,b12b,c13b,d14b,e15b,f16b⟩,
      acut:=a11cut,bcut:=b12cut,ccut:=c13cut,dcut:=d14cut,ecut:=e15cut,fcut:=f16cut,
      trace:=trace,profile:=future,q12:=q12,q13:=q13,q14:=q14,q15:=q15,q16:=q16,q17:=q17 }⟩,
    future_values:=⟨a11cut.symm.trans a11zero,c13cut.symm.trans c13zero,
      e15cut.symm.trans e15one,
      by simpa only [s12twelve] using q12,
      by simpa only [u13eight] using q13,
      by simpa only [v14sixteen] using q14,
      by simpa only [w15fifteen] using q15,
      by simpa only [z16eleven] using q16,q17⟩ }⟩

theorem profile_values
    (width : Nat) (rows : List (List Nat)) (base u : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (A B C D E F : Fin 2) (v w x y z t : Nat)
    (p : ColumnProfile width rows base u p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A B C D E F v w x y z t) :
    u=9 ∧ A.val=1 ∧ B.val=0 ∧ C.val=1 ∧ E.val=1 ∧
    (Q rows base 5).take 4=[7,10,3,9] ∧
    (Q rows base 6).take 4=[15,0,8,9] ∧
    (Q rows base 7).take 4=[10,6,8,17] ∧
    (Q rows base 8).take 4=[1,13,17,15] ∧
    (Q rows base 9).take 3=[5,12,14] ∧
    (Q rows base 10).take 3=[11,5,10] ∧
    (Q rows base 11).take 3=[1,7,6] := by
  obtain ⟨u9,Aone,Bzero,Cone,Eone,v9,w17,x15,y14,zten,tsix⟩ := p.selected
  exact ⟨u9,Aone,Bzero,Cone,Eone,
    by simpa only [u9] using p.source,
    by simpa only [v9] using p.q6,
    by simpa only [w17] using p.q7,
    by simpa only [x15] using p.q8,
    by simpa only [y14] using p.q9,
    by simpa only [zten] using p.q10,
    by simpa only [tsix] using p.q11⟩

/-- Retain the exact wrapped early columns; the phase5 cut4 is the
inherited I5 object, not a replacement existential inlet. -/
structure ReturnHistory (width : Nat) (rows : List (List Nat)) (base r p z0 y1 : Nat)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (A0 A1 : Fin 2) (n0 w1 : Nat) (K0 L1 : Fin 2)
    (z2 x3 y4 u5 : Nat) (I2 I3 I4 I5 : Fin 2)
    (B6 C7 D8 E9 F10 : Fin 2) (t6 t7 t8 t9 t10 t11 : Nat) : Prop where
  prior : Terminal69FiveSeventhReturnSixth.ReturnColumns width rows base r p z0 y1
    b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
    A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5
  future : ColumnProfile width rows (nextBase base) u5
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
    I5 B6 C7 D8 E9 F10 t6 t7 t8 t9 t10 t11

theorem profile_return_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r p z0 y1 : Nat)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (A0 A1 : Fin 2) (n0 w1 : Nat) (K0 L1 : Fin 2)
    (z2 x3 y4 u5 : Nat) (I2 I3 I4 I5 : Fin 2)
    (old : Terminal69FiveSeventhReturnSixth.ReturnColumns width rows base r p z0 y1
    b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
    A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5) :
    ∃ B6 C7 D8 E9 F10 : Fin 2, ∃ t6 t7 t8 t9 t10 t11 : Nat,
      ReturnHistory width rows base r p z0 y1
    b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
    A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5 B6 C7 D8 E9 F10 t6 t7 t8 t9 t10 t11 := by
  have shape := Terminal69FiveSeventhReturnSixth.incoming_four_thirteen
    p B2.val C3.val D4.val old.forward.source_values old.forward.prior.port
  have ten : Terminal5TenThird.ActualProfile width rows (nextBase base) 3
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
    simpa only [shape.2.2.2] using old.forward.prior.future
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤9) old.seed.width_nine
  obtain ⟨B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,col⟩ := profile_columns
    width rows hc (nextBase base) (nextBase_allowed base hb) hw4
    u5 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 I5 ten old.forward.q5
    old.forward.selected_values.2 old.forward.I5cut old.forward.forward5
  exact ⟨B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,⟨old,col⟩⟩

/-- All105 old witnesses and all prior conditional histories remain intact.
The extra actual columns are conditional only on the old source69-seventh5. -/
structure OriginalProfile  (width : Nat) (rows : List (List Nat)) (base : Nat)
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
  prior : Terminal69FiveSeventhReturnSixth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : (Q rows base 69).getD 6 0=5 →
    ∃ n0 w1 : Nat, ∃ K0 L1 : Fin 2,
    ∃ z2 x3 y4 u5 : Nat, ∃ I2 I3 I4 I5 : Fin 2,
    ∃ B6 C7 D8 E9 F10 : Fin 2, ∃ t6 t7 t8 t9 t10 t11 : Nat,
      ReturnHistory width rows base ((Q rows base 69).getD 7 0) p2 z0 y1
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5
        B6 C7 D8 E9 F10 t6 t7 t8 t9 t10 t11
  selected_rows : (Q rows base 69).getD 6 0=5 →
    H rows (nextBase base) 5 4=1 ∧
    H rows (nextBase base) 6 4=0 ∧ H rows (nextBase base) 7 4=1 ∧
    H rows (nextBase base) 9 3=1 ∧
    (Q rows (nextBase base) 5).take 4=[7,10,3,9] ∧
    (Q rows (nextBase base) 6).take 4=[15,0,8,9] ∧
    (Q rows (nextBase base) 7).take 4=[10,6,8,17] ∧
    (Q rows (nextBase base) 8).take 4=[1,13,17,15] ∧
    (Q rows (nextBase base) 9).take 3=[5,12,14] ∧
    (Q rows (nextBase base) 10).take 3=[11,5,10] ∧
    (Q rows (nextBase base) 11).take 3=[1,7,6]
  future_rows : (Q rows base 69).getD 6 0=5 →
    H rows (nextBase base) 11 3=0 ∧
    H rows (nextBase base) 13 2=0 ∧ H rows (nextBase base) 15 2=1 ∧
    (Q rows (nextBase base) 12).take 3=[3,14,12] ∧
    (Q rows (nextBase base) 13).take 2=[8,8] ∧
    (Q rows (nextBase base) 14).take 2=[17,16] ∧
    (Q rows (nextBase base) 15).take 2=[8,15] ∧
    (Q rows (nextBase base) 16).take 2=[17,11] ∧
    (Q rows (nextBase base) 17).take 1=[10]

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

    (old : Terminal69FiveSeventhReturnSixth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have columns : (Q rows base 69).getD 6 0=5 →
      ∃ n0 w1 : Nat, ∃ K0 L1 : Fin 2,
    ∃ z2 x3 y4 u5 : Nat, ∃ I2 I3 I4 I5 : Fin 2,
    ∃ B6 C7 D8 E9 F10 : Fin 2, ∃ t6 t7 t8 t9 t10 t11 : Nat,
      ReturnHistory width rows base ((Q rows base 69).getD 7 0) p2 z0 y1
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5
        B6 C7 D8 E9 F10 t6 t7 t8 t9 t10 t11 := by
    intro five
    obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,prior⟩ := old.columns five
    obtain ⟨B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,col⟩ := profile_return_columns
      width rows hc base hb ((Q rows base 69).getD 7 0) p2 z0 y1
      b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A0 A1 n0 w1 K0 L1 z2 x3 y4 u5 I2 I3 I4 I5 prior
    exact ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,col⟩
  refine {prior:=old,columns:=columns,selected_rows:=?_,future_rows:=?_}
  · intro five
    obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,col⟩ := columns five
    obtain ⟨_u9,I5one,B6zero,C7one,E9one,rows5⟩ := profile_values
      width rows (nextBase base) u5 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      I5 B6 C7 D8 E9 F10 t6 t7 t8 t9 t10 t11 col.future
    exact ⟨col.future.Acut.symm.trans I5one,col.future.Bcut.symm.trans B6zero,
      col.future.Ccut.symm.trans C7one,col.future.Ecut.symm.trans E9one,rows5⟩
  · intro five
    obtain ⟨n0,w1,K0,L1,z2,x3,y4,u5,I2,I3,I4,I5,B6,C7,D8,E9,F10,t6,t7,t8,t9,t10,t11,col⟩ := columns five
    exact col.future.future_values

theorem caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_future_profile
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
    Terminal69FiveSeventhReturnSixth.caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_future_values

    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (five : (Q rows base 69).getD 6 0=5) :
    (H rows (nextBase base) 5 4=1 ∧
    H rows (nextBase base) 6 4=0 ∧ H rows (nextBase base) 7 4=1 ∧
    H rows (nextBase base) 9 3=1 ∧
    (Q rows (nextBase base) 5).take 4=[7,10,3,9] ∧
    (Q rows (nextBase base) 6).take 4=[15,0,8,9] ∧
    (Q rows (nextBase base) 7).take 4=[10,6,8,17] ∧
    (Q rows (nextBase base) 8).take 4=[1,13,17,15] ∧
    (Q rows (nextBase base) 9).take 3=[5,12,14] ∧
    (Q rows (nextBase base) 10).take 3=[11,5,10] ∧
    (Q rows (nextBase base) 11).take 3=[1,7,6]) ∧ (H rows (nextBase base) 11 3=0 ∧
    H rows (nextBase base) 13 2=0 ∧ H rows (nextBase base) 15 2=1 ∧
    (Q rows (nextBase base) 12).take 3=[3,14,12] ∧
    (Q rows (nextBase base) 13).take 2=[8,8] ∧
    (Q rows (nextBase base) 14).take 2=[17,16] ∧
    (Q rows (nextBase base) 15).take 2=[8,15] ∧
    (Q rows (nextBase base) 16).take 2=[17,11] ∧
    (Q rows (nextBase base) 17).take 1=[10]) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,full⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_future_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact ⟨full.selected_rows five,full.future_rows five⟩

#print axioms profile_columns
#print axioms profile_values
#print axioms profile_return_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_future_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_future_values
end W20ScalarT240.Terminal5TenThreeNineFuture
