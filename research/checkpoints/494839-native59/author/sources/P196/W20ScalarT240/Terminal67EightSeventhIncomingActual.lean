import P196.W20ScalarT240.Terminal67EightSeventhIncomingAlgebra
import P196.W20ScalarT240.Terminal72FourSeventhPreimageActual

namespace W20ScalarT240.Terminal67EightSeventhIncoming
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
    (s69 u70 v71 w72 p67 p68 : Nat)
    (A69 B70 C71 D72 K67 K68 : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNineNextOne.ColumnProfile
    rows base s69 u70 v71 w72 A69 B70 C71 D72
  width_seven : 7≤width
  pvalue : p67=(Q rows base 67).getD 6 0
  qvalue : p68=(Q rows base 68).getD 6 0
  bounds : p67≤18 ∧ p68≤18
  acut : K67.val=H rows base 67 7
  bcut : K68.val=H rows base 68 7
  q67 : (Q rows base 67).take 7=[11,8,10,9,15,8,p67]
  q68 : (Q rows base 68).take 7=[3,18,1,0,11,18,p68]
  forward67 : (Q rows base 68).take 7=
    (step 67 ((Q rows base 67).take 7) K67.val).take 7
  forward68 : (Q rows base 69).take 6=
    (step 68 ((Q rows base 68).take 7) K68.val).take 6
  image67 : p68=seventh68 p67 K67.val
  image68 : s69=sixth69 p68 K68.val
  source_gate : (p67+K67.val)/10=1
  link68 : H rows base 68 6=(p68+K68.val)/10
  selected : IncomingPort p67 K67.val p68 K68.val s69
  source67_values : p67∈[9,10,14]
  source68_values : p68∈[0,9]
  s69_nine : s69=9
  source68_ports :
    (p68=0 ∧ H rows base 68 6=0) ∨
    (p68=9 ∧ K68.val=1 ∧ H rows base 68 6=1)

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (entry67 : (Q rows base 67).take 6=[11,8,10,9,15,8])
    (entry68 : (Q rows base 68).take 6=[3,18,1,0,11,18])
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineNextOne.ColumnProfile
      rows base s69 u70 v71 w72 A69 B70 C71 D72) :
    ∃ p67 p68 : Nat, ∃ K67 K68 : Fin 2,
      ColumnProfile width rows base s69 u70 v71 w72 p67 p68
        A69 B70 C71 D72 K67 K68 := by
  let p := (Q rows base 67).getD 6 0
  let q := (Q rows base 68).getD 6 0
  have ext67 := actual_extend width rows hc base hb 67 6 (by decide) hw7
    [11,8,10,9,15,8] entry67
  have ext68 := actual_extend width rows hc base hb 68 6 (by decide) hw7
    [3,18,1,0,11,18] entry68
  have q67 : (Q rows base 67).take 7=[11,8,10,9,15,8,p] := ext67.1
  have q68 : (Q rows base 68).take 7=[3,18,1,0,11,18,q] := ext68.1
  have pb : p≤18 := ext67.2
  have qb : q≤18 := ext68.2
  obtain ⟨K67,Kcut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨K68,Lcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  change K67.val=H rows base 67 7 at Kcut
  change K68.val=H rows base 68 7 at Lcut
  change (Q rows base 68).take 7=
    (step 67 ((Q rows base 67).take 7) K67.val).take 7 at out67
  change (Q rows base 69).take 6=
    (step 68 ((Q rows base 68).take 7) K68.val).take 6 at out68
  have qe : q=seventh68 p K67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image67 p K67.val)
  have se : s69=sixth69 q K68.val := by
    have out := out68
    rw [q68] at out
    exact old.sval.trans ((image_value _ _ 6 5 (by decide) out).trans
      (image68 q K68.val qb (Nat.le_of_lt_succ K68.isLt)))
  have link67 := actual_link width rows hc base hb 67 6 (by decide) hw7
  change H rows base 67 6=(p+H rows base 67 7)/10 at link67
  rw [←Kcut] at link67
  have gate : (p+K67.val)/10=1 := link67.symm.trans old.cut67six_one
  have link68 := actual_link width rows hc base hb 68 6 (by decide) hw7
  change H rows base 68 6=(q+H rows base 68 7)/10 at link68
  rw [←Lcut] at link68
  have cover : s69∈[4,9] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using old.selected.1
  have certified := incoming_certificate ⟨p,by omega⟩ K67 K68 gate
    (by simpa only [←qe,←se] using cover)
  have selected : IncomingPort p K67.val q K68.val s69 := by
    simpa only [←qe,←se] using certified
  have values := source_values p K67.val q K68.val s69 selected
  have ports := retained_cut68 p K67.val q K68.val s69
    (Nat.le_of_lt_succ K68.isLt) selected
  exact ⟨p,q,K67,K68,{
    prior := old
    width_seven := hw7
    pvalue := rfl
    qvalue := rfl
    bounds := ⟨pb,qb⟩
    acut := Kcut
    bcut := Lcut
    q67 := q67
    q68 := q68
    forward67 := out67
    forward68 := out68
    image67 := qe
    image68 := se
    source_gate := gate
    link68 := link68
    selected := selected
    source67_values := values.1
    source68_values := values.2.1
    s69_nine := values.2.2
    source68_ports := by simpa only [←link68] using ports }⟩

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
    (p67 p68 : Nat) (K67 K68 : Fin 2) : Prop where
  prior : Terminal72FourSeventhPreimage.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72
  columns : ColumnProfile width rows base s69 u70 v71 w72 p67 p68
    A69 B70 C71 D72 K67 K68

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
    (p72 : Nat) (C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72) :
    ∃ p67 p68 : Nat, ∃ K67 K68 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 := by
  have full := old.prior.prior.prior.prior
  have hw7 : 7≤width :=
    Nat.le_trans (by decide : 7≤8) old.prior.prior.prior.width_eight
  obtain ⟨y65,n66,l67,z68,q69,e65,f66,g67,h68,two⟩ :=
    full.prior.prior.prior.two_column full.prior.four69_two
  have l8 : l67=8 := two.lval.trans full.columns.sixth67_eight
  have z18 : z68=18 := two.zval.trans full.columns.sixth68_eighteen
  have entry67 : (Q rows base 67).take 6=[11,8,10,9,15,8] := by
    simpa only [l8] using two.q67
  have entry68 : (Q rows base 68).take 6=[3,18,1,0,11,18] := by
    simpa only [z18] using two.q68
  obtain ⟨p67,p68,K67,K68,columns⟩ :=
    profile_columns width rows hc base hb hw7 entry67 entry68
      s69 u70 v71 w72 A69 B70 C71 D72 full.columns
  exact ⟨p67,p68,K67,K68,⟨old,columns⟩⟩

theorem caps_phase57_five_seventeen_four69two_seventh67_profile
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
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,old⟩ :=
    Terminal72FourSeventhPreimage.caps_phase57_five_seventeen_four69two_seventh72_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨p67,p68,K67,K68,profile⟩ :=
    profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh67_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 5 0=9 ∧
    (Q rows base 67).getD 6 0∈[9,10,14] ∧
    (Q rows base 68).getD 6 0∈[0,9] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh67_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  refine ⟨profile.columns.prior.sval.symm.trans profile.columns.s69_nine,?_,?_⟩
  · rw [←profile.columns.pvalue]
    exact profile.columns.source67_values
  · rw [←profile.columns.qvalue]
    exact profile.columns.source68_values

#print axioms profile_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh67_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh67_values
end W20ScalarT240.Terminal67EightSeventhIncoming
