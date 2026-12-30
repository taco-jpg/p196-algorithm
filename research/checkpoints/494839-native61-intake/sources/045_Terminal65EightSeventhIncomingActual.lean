import P196.W20ScalarT240.Terminal65EightSeventhIncomingAlgebra
import P196.W20ScalarT240.Terminal67EightSeventhIncomingActual

namespace W20ScalarT240.Terminal65EightSeventhIncoming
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
    (p65 p66 p67 : Nat) (K65 K66 : Fin 2) : Prop where
  width_seven : 7≤width
  pvalue : p65=(Q rows base 65).getD 6 0
  qvalue : p66=(Q rows base 66).getD 6 0
  rvalue : p67=(Q rows base 67).getD 6 0
  bounds : p65≤18 ∧ p66≤18
  acut : K65.val=H rows base 65 7
  bcut : K66.val=H rows base 66 7
  q65 : (Q rows base 65).take 7=[5,17,11,12,9,8,p65]
  q66 : (Q rows base 66).take 7=[11,15,4,5,9,18,p66]
  forward65 : (Q rows base 66).take 7=
    (step 65 ((Q rows base 65).take 7) K65.val).take 7
  forward66 : (Q rows base 67).take 7=
    (step 66 ((Q rows base 66).take 7) K66.val).take 7
  image65 : p66=seventh66 p65 K65.val
  image66 : p67=seventh67 p66 K66.val
  source_gate : (p65+K65.val)/10=1
  link66 : H rows base 66 6=(p66+K66.val)/10
  selected : IncomingPort p65 K65.val p66 K66.val p67
  source65_values : p65∈[9,10,12,14,15,17]
  source66_values : p66∈[0,1,5,9,10,14]

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (entry65 : (Q rows base 65).take 6=[5,17,11,12,9,8])
    (entry66 : (Q rows base 66).take 6=[11,15,4,5,9,18])
    (gate65 : H rows base 65 6=1)
    (p67 : Nat) (p67value : p67=(Q rows base 67).getD 6 0)
    (cover : p67∈[9,10,14]) :
    ∃ p65 p66 : Nat, ∃ K65 K66 : Fin 2,
      ColumnProfile width rows base p65 p66 p67 K65 K66 := by
  let p := (Q rows base 65).getD 6 0
  let q := (Q rows base 66).getD 6 0
  have ext65 := actual_extend width rows hc base hb 65 6 (by decide) hw7
    [5,17,11,12,9,8] entry65
  have ext66 := actual_extend width rows hc base hb 66 6 (by decide) hw7
    [11,15,4,5,9,18] entry66
  have q65 : (Q rows base 65).take 7=[5,17,11,12,9,8,p] := ext65.1
  have q66 : (Q rows base 66).take 7=[11,15,4,5,9,18,q] := ext66.1
  have pb : p≤18 := ext65.2
  have qb : q≤18 := ext66.2
  obtain ⟨K65,Kcut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨K66,Lcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change K65.val=H rows base 65 7 at Kcut
  change K66.val=H rows base 66 7 at Lcut
  change (Q rows base 66).take 7=
    (step 65 ((Q rows base 65).take 7) K65.val).take 7 at out65
  change (Q rows base 67).take 7=
    (step 66 ((Q rows base 66).take 7) K66.val).take 7 at out66
  have qe : q=seventh66 p K65.val := by
    have out := out65
    rw [q65] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image65 p K65.val)
  have re : p67=seventh67 q K66.val := by
    have out := out66
    rw [q66] at out
    exact p67value.trans ((image_value _ _ 7 6 (by decide) out).trans
      (image66 q K66.val qb (Nat.le_of_lt_succ K66.isLt)))
  have link65 := actual_link width rows hc base hb 65 6 (by decide) hw7
  change H rows base 65 6=(p+H rows base 65 7)/10 at link65
  rw [←Kcut] at link65
  have gate : (p+K65.val)/10=1 := link65.symm.trans gate65
  have link66 := actual_link width rows hc base hb 66 6 (by decide) hw7
  change H rows base 66 6=(q+H rows base 66 7)/10 at link66
  rw [←Lcut] at link66
  have certified := incoming_certificate ⟨p,by omega⟩ K65 K66 gate
    (by simpa only [←qe,←re] using cover)
  have selected : IncomingPort p K65.val q K66.val p67 := by
    simpa only [←qe,←re] using certified
  have values := source_values p K65.val q K66.val p67 selected
  exact ⟨p,q,K65,K66,{
    width_seven := hw7
    pvalue := rfl
    qvalue := rfl
    rvalue := p67value
    bounds := ⟨pb,qb⟩
    acut := Kcut
    bcut := Lcut
    q65 := q65
    q66 := q66
    forward65 := out65
    forward66 := out66
    image65 := qe
    image66 := re
    source_gate := gate
    link66 := link66
    selected := selected
    source65_values := values.1
    source66_values := values.2 }⟩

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
  prior : Terminal67EightSeventhIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68
  columns : ColumnProfile width rows base p65 p66 p67 K65 K66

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
    (old : Terminal67EightSeventhIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68) :
    ∃ p65 p66 : Nat, ∃ K65 K66 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have full := old.prior.prior.prior.prior.prior
  have hw7 : 7≤width := old.columns.width_seven
  obtain ⟨y65,n66,l67,z68,q69,e65,f66,g67,h68,two⟩ :=
    full.prior.prior.prior.two_column full.prior.four69_two
  have y8 : y65=8 := two.yval.trans full.columns.sixth65_eight
  have n18 : n66=18 := two.nval.trans full.columns.sixth66_eighteen
  have entry65 : (Q rows base 65).take 6=[5,17,11,12,9,8] := by
    simpa only [y8] using two.q65
  have entry66 : (Q rows base 66).take 6=[11,15,4,5,9,18] := by
    simpa only [n18] using two.q66
  obtain ⟨p65,p66,K65,K66,columns⟩ :=
    profile_columns width rows hc base hb hw7 entry65 entry66
      full.columns.cut65six_one p67 old.columns.pvalue old.columns.source67_values
  exact ⟨p65,p66,K65,K66,⟨old,columns⟩⟩

theorem caps_phase57_five_seventeen_four69two_seventh65_profile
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
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,old⟩ :=
    Terminal67EightSeventhIncoming.caps_phase57_five_seventeen_four69two_seventh67_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨p65,p66,K65,K66,profile⟩ :=
    profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh65_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 65).getD 6 0∈[9,10,12,14,15,17] ∧
    (Q rows base 66).getD 6 0∈[0,1,5,9,10,14] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh65_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  constructor
  · rw [←profile.columns.pvalue]
    exact profile.columns.source65_values
  · rw [←profile.columns.qvalue]
    exact profile.columns.source66_values

#print axioms profile_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh65_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh65_values
end W20ScalarT240.Terminal65EightSeventhIncoming
