import P196.W20ScalarT240.Terminal73TenSixthIncomingAlgebra
import P196.W20ScalarT240.Terminal76OneSixthNextFifthActual

namespace W20ScalarT240.Terminal73TenSixthIncoming
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x u v n76 v77 v78 v79 z0 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 : Fin 2) : Prop where
  prior : Terminal76OneSixthNextFifth.ColumnProfile width rows base
    n76 v77 v78 v79 z0 A76 B77 C78 D79
  xvalue : x=(Q rows base 73).getD 5 0
  uvalue : u=(Q rows base 74).getD 5 0
  vvalue : v=(Q rows base 75).getD 5 0
  bounds : x≤18 ∧ u≤18 ∧ v≤18
  acut : A73.val=H rows base 73 6
  bcut : U74.val=H rows base 74 6
  ccut : V75.val=H rows base 75 6
  old73_one : H rows base 73 5=1
  old75_zero : H rows base 75 5=0
  q73 : (Q rows base 73).take 6=[11,12,15,13,10,x]
  q74 : (Q rows base 74).take 6=[4,6,12,8,2,u]
  q75 : (Q rows base 75).take 6=[10,10,9,11,10,v]
  forward73 : (Q rows base 74).take 6=
    (step 73 ((Q rows base 73).take 6) A73.val).take 6
  forward74 : (Q rows base 75).take 6=
    (step 74 ((Q rows base 74).take 6) U74.val).take 6
  forward75 : (Q rows base 76).take 6=
    (step 75 ((Q rows base 75).take 6) V75.val).take 6
  uimage : u=sixth74 x A73.val
  vimage : v=sixth75 u U74.val
  nimage : n76=sixth76 v V75.val
  link73 : H rows base 73 5=(x+A73.val)/10
  link75 : H rows base 75 5=(v+V75.val)/10
  gate73 : (x+A73.val)/10=1
  gate75 : (v+V75.val)/10=0
  later_cover : v77∈[9,10,11]
  selected : IncomingPort x u v n76 v77 A73.val V75.val A76.val
  source_values : x∈[10,12,13,14,15,17]
  phase76_values : n76∈[8,9,17,18]

theorem profile_incoming_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry73 : (Q rows base 73).take 5=[11,12,15,13,10])
    (entry74 : (Q rows base 74).take 5=[4,6,12,8,2])
    (entry75 : (Q rows base 75).take 5=[10,10,9,11,10])
    (high73 : H rows base 73 5=1) (high75 : H rows base 75 5=0)
    (n76 v77 v78 v79 z0 : Nat) (A76 B77 C78 D79 : Fin 2)
    (old : Terminal76OneSixthNextFifth.ColumnProfile width rows base
      n76 v77 v78 v79 z0 A76 B77 C78 D79) :
    ∃ x u v : Nat, ∃ A73 U74 V75 : Fin 2,
      IncomingProfile width rows base x u v n76 v77 v78 v79 z0
        A73 U74 V75 A76 B77 C78 D79 := by
  have hw6 := old.width_six
  let x := (Q rows base 73).getD 5 0
  let u := (Q rows base 74).getD 5 0
  let v := (Q rows base 75).getD 5 0
  have ext73 := actual_extend width rows hc base hb 73 5 (by decide) hw6
    [11,12,15,13,10] entry73
  have ext74 := actual_extend width rows hc base hb 74 5 (by decide) hw6
    [4,6,12,8,2] entry74
  have ext75 := actual_extend width rows hc base hb 75 5 (by decide) hw6
    [10,10,9,11,10] entry75
  have q73 : (Q rows base 73).take 6=[11,12,15,13,10,x] := ext73.1
  have q74 : (Q rows base 74).take 6=[4,6,12,8,2,u] := ext74.1
  have q75 : (Q rows base 75).take 6=[10,10,9,11,10,v] := ext75.1
  have xb : x≤18 := ext73.2
  have ub : u≤18 := ext74.2
  have vb : v≤18 := ext75.2
  obtain ⟨A73,A73cut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨U74,U74cut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨V75,V75cut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  change A73.val=H rows base 73 6 at A73cut
  change U74.val=H rows base 74 6 at U74cut
  change V75.val=H rows base 75 6 at V75cut
  change (Q rows base 74).take 6=
    (step 73 ((Q rows base 73).take 6) A73.val).take 6 at out73
  change (Q rows base 75).take 6=
    (step 74 ((Q rows base 74).take 6) U74.val).take 6 at out74
  change (Q rows base 76).take 6=
    (step 75 ((Q rows base 75).take 6) V75.val).take 6 at out75
  have uimage : u=sixth74 x A73.val := by
    have out := out73
    rw [q73] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image73 x A73.val)
  have vimage : v=sixth75 u U74.val := by
    have out := out74
    rw [q74] at out
    exact (image_value _ _ 6 5 (by decide) out).trans
      (image74 u U74.val ub (Nat.le_of_lt_succ U74.isLt))
  have nimage : n76=sixth76 v V75.val := by
    have out := out75
    rw [q75] at out
    exact old.nvalue.trans
      ((image_value _ _ 6 5 (by decide) out).trans (image75 v V75.val))
  have link73 := actual_link width rows hc base hb 73 5 (by decide) hw6
  change H rows base 73 5=(x+H rows base 73 6)/10 at link73
  rw [←A73cut] at link73
  have gate73 : (x+A73.val)/10=1 := link73.symm.trans high73
  have link75 := actual_link width rows hc base hb 75 5 (by decide) hw6
  change H rows base 75 5=(v+H rows base 75 6)/10 at link75
  rw [←V75cut] at link75
  have gate75 : (v+V75.val)/10=0 := link75.symm.trans high75
  have rcover : v77∈[9,10,11] := by
    have selected := old.selected
    unfold Terminal76OneSixthNextFifth.Flow at selected
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have core := incoming_certificate ⟨x,by omega⟩ A73 U74 V75 A76
    gate73
    (by simpa only [←uimage,←vimage] using gate75)
    (by simpa only [←uimage,←vimage,←nimage,←old.rimage] using rcover)
  have selected : IncomingPort x u v n76 v77 A73.val V75.val A76.val := by
    simpa only [←uimage,←vimage,←nimage,←old.rimage] using core
  exact ⟨x,u,v,A73,U74,V75,{
    prior := old
    xvalue := rfl
    uvalue := rfl
    vvalue := rfl
    bounds := ⟨xb,ub,vb⟩
    acut := A73cut
    bcut := U74cut
    ccut := V75cut
    old73_one := high73
    old75_zero := high75
    q73 := q73
    q74 := q74
    q75 := q75
    forward73 := out73
    forward74 := out74
    forward75 := out75
    uimage := uimage
    vimage := vimage
    nimage := nimage
    link73 := link73
    link75 := link75
    gate73 := gate73
    gate75 := gate75
    later_cover := rcover
    selected := selected
    source_values := source_values x u v n76 v77 A73.val V75.val A76.val selected
    phase76_values := phase76_values x u v n76 v77 A73.val V75.val A76.val
      (Nat.le_of_lt_succ V75.isLt) selected }⟩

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
    (n73 u74s v75s : Nat) (A73 U74 V75 : Fin 2) : Prop where
  prior : Terminal76OneSixthNextFifth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79
  incoming : IncomingProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0
    A73 U74 V75 A76 B77 C78 D79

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
    (old : Terminal76OneSixthNextFifth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79) :
    ∃ n73 u74s v75s : Nat, ∃ A73 U74 V75 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 := by
  have u74two : u74=2 := by
    simpa only [old.prior.prior.fifth73_ten,old.prior.prior.a73_one]
      using old.prior.prior.prior.late.image73
  have bitBound74 : b74.val≤1 := Nat.le_of_lt_succ b74.isLt
  have quotient74 : (2+b74.val)/10=0 := by omega
  have v75ten : v75=10 := by
    have image := old.prior.prior.prior.late.image74
    rw [u74two,quotient74] at image
    exact image
  have entry73 : (Q rows base 73).take 5=[11,12,15,13,10] :=
    old.prior.prior.q73
  have entry74 : (Q rows base 74).take 5=[4,6,12,8,2] := by
    simpa only [u74two] using old.prior.prior.prior.late.q74
  have entry75 : (Q rows base 75).take 5=[10,10,9,11,10] := by
    simpa only [v75ten] using old.prior.prior.prior.late.q75
  have high73 : H rows base 73 5=1 :=
    old.prior.prior.prior.late.prior.prior.a73cut.symm.trans
      old.prior.prior.a73_one
  have high75 : H rows base 75 5=0 :=
    old.prior.prior.prior.late.prior.prior.c75cut.symm.trans
      old.prior.prior.c75_zero
  obtain ⟨n73,u74s,v75s,A73,U74,V75,incoming⟩ :=
    profile_incoming_columns width rows hc base hb
      entry73 entry74 entry75 high73 high75
      n76 v77 v78 v79 z0 A76 B77 C78 D79 old.late
  exact ⟨n73,u74s,v75s,A73,U74,V75,⟨old,incoming⟩⟩

theorem caps_phase57_five_seventeen_four69two_sixth73_profile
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
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,old⟩ :=
    Terminal76OneSixthNextFifth.caps_phase57_five_seventeen_four69two_next_fifth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨n73,u74s,v75s,A73,U74,V75,profile⟩ :=
    profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,profile⟩

theorem caps_phase57_five_seventeen_four69two_sixth73_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 73).getD 5 0∈[10,12,13,14,15,17] ∧
    (Q rows base 76).getD 5 0∈[8,9,17,18] ∧
    (rows.getD (nextBase base) []).getD 4 0∈[5,6,10,11] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,profile⟩ :=
    caps_phase57_five_seventeen_four69two_sixth73_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  refine ⟨?_,?_,?_⟩
  · rw [←profile.incoming.xvalue]
    exact profile.incoming.source_values
  · rw [←profile.prior.late.nvalue]
    exact profile.incoming.phase76_values
  · rw [←profile.prior.late.zvalue]
    exact profile.prior.late.fifth_values

#print axioms profile_incoming_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_sixth73_profile
#print axioms caps_phase57_five_seventeen_four69two_sixth73_values
end W20ScalarT240.Terminal73TenSixthIncoming
