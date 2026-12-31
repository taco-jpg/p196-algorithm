import P196.W20ScalarT240.Terminal72FourSeventhPreimageAlgebra
import P196.W20ScalarT240.Terminal73TenSixthIncomingActual

namespace W20ScalarT240.Terminal72FourSeventhPreimage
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

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2) : Prop where
  prior : Terminal73TenSixthIncoming.IncomingProfile width rows base
    n73 u74s v75s n76 v77 v78 v79 z0 A73 U74 V75 A76 B77 C78 D79
  width_seven : 7≤width
  pvalue : p72=(Q rows base 72).getD 6 0
  pbound : p72≤18
  old_cut : D72.val=H rows base 72 6
  new_cut : C72.val=H rows base 72 7
  q72 : (Q rows base 72).take 7=[7,13,8,16,15,4,p72]
  forward72 : (Q rows base 73).take 6=
    (step 72 ((Q rows base 72).take 7) C72.val).take 6
  image : n73=sixth73 p72 C72.val
  link : D72.val=(p72+C72.val)/10
  upper : n73≤14
  selected : RefinedIncomingPort n73 u74s v75s n76 v77
    A73.val V75.val A76.val
  source_values : n73∈[10,12,13,14]
  predecessor : PreimagePort p72 C72.val n73
  predecessor_values : p72∈[6,8,9,15,17,18]

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (entry72 : (Q rows base 72).take 6=[7,13,8,16,15,4])
    (D72 : Fin 2) (oldcut : D72.val=H rows base 72 6)
    (n73 u74s v75s n76 v77 v78 v79 z0 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 : Fin 2)
    (old : Terminal73TenSixthIncoming.IncomingProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 A73 U74 V75 A76 B77 C78 D79) :
    ∃ p72 : Nat, ∃ C72 : Fin 2,
      ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72 := by
  let p := (Q rows base 72).getD 6 0
  have ext := actual_extend width rows hc base hb 72 6 (by decide) hw7
    [7,13,8,16,15,4] entry72
  have q72 : (Q rows base 72).take 7=[7,13,8,16,15,4,p] := ext.1
  have pb : p≤18 := ext.2
  obtain ⟨C72,Ccut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  change C72.val=H rows base 72 7 at Ccut
  change (Q rows base 73).take 6=
    (step 72 ((Q rows base 72).take 7) C72.val).take 6 at out72
  have neq : n73=sixth73 p C72.val := by
    have out := out72
    rw [q72] at out
    exact old.xvalue.trans
      ((image_value _ _ 6 5 (by decide) out).trans
        (image72 p C72.val pb (Nat.le_of_lt_succ C72.isLt)))
  have link72 := actual_link width rows hc base hb 72 6 (by decide) hw7
  change H rows base 72 6=(p+H rows base 72 7)/10 at link72
  rw [←oldcut,←Ccut] at link72
  have upper : n73≤14 := by
    rw [neq]
    exact sixth73_upper p C72.val pb (Nat.le_of_lt_succ C72.isLt)
  have selected := refine_incoming n73 u74s v75s n76 v77
    A73.val V75.val A76.val old.selected upper
  have values := source_values n73 u74s v75s n76 v77
    A73.val V75.val A76.val selected
  have pred : PreimagePort p C72.val n73 := by
    have certified := preimage_certificate ⟨p,by omega⟩ C72
      (by simpa only [←neq] using values)
    simpa only [←neq] using certified
  exact ⟨p,C72,{
    prior := old
    width_seven := hw7
    pvalue := rfl
    pbound := pb
    old_cut := oldcut
    new_cut := Ccut
    q72 := q72
    forward72 := out72
    image := neq
    link := link72
    upper := upper
    selected := selected
    source_values := values
    predecessor := pred
    predecessor_values := preimage_values p C72.val n73 pred }⟩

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
    (p72 : Nat) (C72 : Fin 2) : Prop where
  prior : Terminal73TenSixthIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75
  columns : ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
    A73 U74 V75 A76 B77 C78 D79 D72 C72

theorem profile_original (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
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
    (old : Terminal73TenSixthIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75) :
    ∃ p72 : Nat, ∃ C72 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) old.prior.prior.width_eight
  have earlier := old.prior.prior.prior.columns
  rcases earlier.selected with ⟨_,_,_,_,_,_,w4⟩
  have entry72 : (Q rows base 72).take 6=[7,13,8,16,15,4] := by
    simpa only [w4] using earlier.q72
  obtain ⟨p72,C72,columns⟩ := profile_columns width rows hc base hb hw7
    entry72 D72 earlier.dcut n73 u74s v75s n76 v77 v78 v79 z0
    A73 U74 V75 A76 B77 C78 D79 old.incoming
  exact ⟨p72,C72,⟨old,columns⟩⟩

theorem caps_phase57_five_seventeen_four69two_seventh72_profile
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
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,old⟩ :=
    Terminal73TenSixthIncoming.caps_phase57_five_seventeen_four69two_sixth73_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨p72,C72,profile⟩ :=
    profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh72_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 73).getD 5 0∈[10,12,13,14] ∧
    (Q rows base 72).getD 6 0∈[6,8,9,15,17,18] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh72_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  constructor
  · rw [←profile.columns.prior.xvalue]
    exact profile.columns.source_values
  · rw [←profile.columns.pvalue]
    exact profile.columns.predecessor_values

#print axioms profile_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh72_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh72_values
end W20ScalarT240.Terminal72FourSeventhPreimage
