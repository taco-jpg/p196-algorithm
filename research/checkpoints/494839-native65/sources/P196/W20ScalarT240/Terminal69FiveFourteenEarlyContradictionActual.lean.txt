import P196.W20ScalarT240.Terminal69FiveFourteenEarlyContradictionAlgebra
import P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenActual

namespace W20ScalarT240.Terminal69FiveFourteenEarlyContradiction
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69FiveFourteenNextThirteen.Q
abbrev H := Terminal69FiveFourteenNextThirteen.H
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s69 s70 s71 s72 s73 : Nat) (N69 N70 N71 N72 : Fin 2) : Prop where
  width_nine : 9≤width
  value69 : s69=(Q rows base 69).getD 8 0
  value70 : s70=(Q rows base 70).getD 8 0
  value71 : s71=(Q rows base 71).getD 8 0
  value72 : s72=(Q rows base 72).getD 8 0
  value73 : s73=(Q rows base 73).getD 7 0
  bounds : s69≤18 ∧ s70≤18 ∧ s71≤18 ∧ s72≤18
  N69cut : N69.val=H rows base 69 9
  N70cut : N70.val=H rows base 70 9
  N71cut : N71.val=H rows base 71 9
  N72cut : N72.val=H rows base 72 9
  old69 : H rows base 69 8=0
  old71 : H rows base 71 8=0
  old73 : H rows base 73 7=0
  q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,5,14,s69]
  q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,12,8,s70]
  q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,2,11,s71]
  q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,6,2,s72]
  forward69 : (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) N69.val).take 9
  forward70 : (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) N70.val).take 9
  forward71 : (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) N71.val).take 9
  forward72 : (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) N72.val).take 8
  link69 : H rows base 69 8=(s69+N69.val)/10
  link71 : H rows base 71 8=(s71+N71.val)/10
  link73 : H rows base 73 7=(s73+H rows base 73 8)/10
  image69 : s70=ninth70 s69 N69.val
  image70 : s71=ninth71 s70 N70.val
  image71 : s72=ninth72 s71 N71.val
  image72 : s73=eighth73 s72 N72.val

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (q69old : (Q rows base 69).take 8=[12,10,1,2,11,9,5,14])
    (q70old : (Q rows base 70).take 8=[5,1,3,5,2,9,12,8])
    (q71old : (Q rows base 71).take 8=[13,6,4,8,7,12,2,11])
    (q72old : (Q rows base 72).take 8=[7,13,8,16,15,4,6,2])
    (old69 : H rows base 69 8=0)
    (old71 : H rows base 71 8=0) (old73 : H rows base 73 7=0) :
    ∃ s69 s70 s71 s72 s73 : Nat, ∃ N69 N70 N71 N72 : Fin 2,
      ColumnProfile width rows base s69 s70 s71 s72 s73 N69 N70 N71 N72 := by
  let s69 := (Q rows base 69).getD 8 0
  let s70 := (Q rows base 70).getD 8 0
  let s71 := (Q rows base 71).getD 8 0
  let s72 := (Q rows base 72).getD 8 0
  let s73 := (Q rows base 73).getD 7 0
  have ext69 := actual_extend width rows hc base hb 69 8 (by decide) hw9
    [12,10,1,2,11,9,5,14] q69old
  have ext70 := actual_extend width rows hc base hb 70 8 (by decide) hw9
    [5,1,3,5,2,9,12,8] q70old
  have ext71 := actual_extend width rows hc base hb 71 8 (by decide) hw9
    [13,6,4,8,7,12,2,11] q71old
  have ext72 := actual_extend width rows hc base hb 72 8 (by decide) hw9
    [7,13,8,16,15,4,6,2] q72old
  have q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,5,14,s69] := ext69.1
  have q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,12,8,s70] := ext70.1
  have q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,2,11,s71] := ext71.1
  have q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,6,2,s72] := ext72.1
  obtain ⟨N69,N69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨N70,N70cut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨N71,N71cut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨N72,N72cut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 9 (by decide) hw9 8 (by decide)
  change N69.val=H rows base 69 9 at N69cut
  change N70.val=H rows base 70 9 at N70cut
  change N71.val=H rows base 71 9 at N71cut
  change N72.val=H rows base 72 9 at N72cut
  change (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) N69.val).take 9 at out69
  change (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) N70.val).take 9 at out70
  change (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) N71.val).take 9 at out71
  change (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) N72.val).take 8 at out72
  have image69 : s70=ninth70 s69 N69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image69_ninth s69 N69.val)
  have image70 : s71=ninth71 s70 N70.val := by
    have out := out70
    rw [q70] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image70_ninth s70 N70.val)
  have image71 : s72=ninth72 s71 N71.val := by
    have out := out71
    rw [q71] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image71_ninth s71 N71.val)
  have image72 : s73=eighth73 s72 N72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image72_eighth s72 N72.val)
  have link69 := actual_link width rows hc base hb 69 8 (by decide) hw9
  change H rows base 69 8=(s69+H rows base 69 9)/10 at link69
  rw [←N69cut] at link69
  have link71 := actual_link width rows hc base hb 71 8 (by decide) hw9
  change H rows base 71 8=(s71+H rows base 71 9)/10 at link71
  rw [←N71cut] at link71
  have hw8 : 8≤width := by omega
  have link73 := actual_link width rows hc base hb 73 7 (by decide) hw8
  change H rows base 73 7=(s73+H rows base 73 8)/10 at link73
  refine ⟨s69,s70,s71,s72,s73,N69,N70,N71,N72,?_⟩
  exact {
    width_nine:=hw9,value69:=rfl,value70:=rfl,value71:=rfl,value72:=rfl,value73:=rfl
    bounds:=⟨ext69.2,ext70.2,ext71.2,ext72.2⟩
    N69cut:=N69cut,N70cut:=N70cut,N71cut:=N71cut,N72cut:=N72cut
    old69:=old69,old71:=old71,old73:=old73
    q69:=q69,q70:=q70,q71:=q71,q72:=q72
    forward69:=out69,forward70:=out70,forward71:=out71,forward72:=out72
    link69:=link69,link71:=link71,link73:=link73
    image69:=image69,image70:=image70,image71:=image71,image72:=image72 }

theorem columns_excluded
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s69 s70 s71 s72 s73 : Nat) (N69 N70 N71 N72 : Fin 2)
    (col : ColumnProfile width rows base s69 s70 s71 s72 s73 N69 N70 N71 N72) :
    False := by
  have gate69 : (s69+N69.val)/10=0 := col.link69.symm.trans col.old69
  have gate71 : (s71+N71.val)/10=0 := col.link71.symm.trans col.old71
  have gate73 : (s73+H rows base 73 8)/10=0 := col.link73.symm.trans col.old73
  have upper73 : s73≤9 := by omega
  exact early_contradiction s69 s70 s71 s72 s73 N69.val N70.val N71.val N72.val
    (Nat.le_of_lt_succ N69.isLt) (Nat.le_of_lt_succ N70.isLt)
    (Nat.le_of_lt_succ N71.isLt) (Nat.le_of_lt_succ N72.isLt)
    gate69 gate71 upper73 col.image69 col.image70 col.image71 col.image72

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
  prior : Terminal69FiveFourteenNextThirteen.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  fourteen_excluded : (Q rows base 69).getD 6 0=5 →
    (Q rows base 69).getD 7 0≠14
  selected : (Q rows base 69).getD 6 0=5 →
    9≤width ∧ (Q rows base 69).getD 7 0=13 ∧ H rows base 69 8=0

theorem profile_fourteen_excluded (width : Nat) (rows : List (List Nat))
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
    (old : Terminal69FiveFourteenNextThirteen.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66)
    (five : (Q rows base 69).getD 6 0=5)
    (fourteen : (Q rows base 69).getD 7 0=14) : False := by
  obtain ⟨s67,e68,n68,r69,e70,e71,w72e,E67,E68,I68,E69,E70,E71,early⟩ :=
    old.prior.early_columns five
  obtain ⟨t,P76,P77,P78,P79,P0,P1,tail,_same⟩ :=
    old.fourteen_trace five fourteen
  have cut71 : H rows base 71 8=0 := tail.c71cut.symm.trans tail.selected.1
  have cut73 : H rows base 73 7=0 := tail.e73cut.symm.trans tail.selected.2.1
  have r14 : r69=14 := early.rvalue.trans fourteen
  have same71 : E71.val=0 := early.J71cut.trans cut71
  have shape := fourteen_shape r69 E69.val e70 e71 E71.val w72e
    early.selected r14 same71
  have cut69 : H rows base 69 8=0 := early.J69cut.symm.trans shape.1
  have q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,5,14] := by
    simpa only [r14] using early.q69
  have q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,12,8] := by
    simpa only [shape.2.1] using early.q70
  have q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,2,11] := by
    simpa only [shape.2.2.1] using early.q71
  have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,6,2] := by
    simpa only [shape.2.2.2] using early.q72
  obtain ⟨s69n,s70n,s71n,s72n,s73e,N69,N70,N71,N72,col⟩ :=
    profile_columns width rows hc base hb early.source.width_nine
      q69 q70 q71 q72 cut69 cut71 cut73
  exact columns_excluded width rows base s69n s70n s71n s72n s73e
    N69 N70 N71 N72 col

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
    (old : Terminal69FiveFourteenNextThirteen.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have excluded : (Q rows base 69).getD 6 0=5 →
      (Q rows base 69).getD 7 0≠14 := by
    intro five fourteen
    exact profile_fourteen_excluded width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old five fourteen
  have selected : (Q rows base 69).getD 6 0=5 →
      9≤width ∧ (Q rows base 69).getD 7 0=13 ∧ H rows base 69 8=0 := by
    intro five
    have oldValues := old.prior.five_eighth_values five
    have thirteen : (Q rows base 69).getD 7 0=13 := by
      rcases oldValues.1 with h13 | h14
      · exact h13
      · exact False.elim (excluded five h14)
    exact ⟨old.prior.five_width_nine five,thirteen,oldValues.2⟩
  exact { prior:=old,fourteen_excluded:=excluded,selected:=selected }

theorem caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile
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
    Terminal69FiveFourteenNextThirteen.caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0≠14 := by
  intro five
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.fourteen_excluded five

theorem caps_phase57_five_seventeen_four69two_seventh69_five_eighth_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=5 →
      9≤width ∧ (Q rows base 69).getD 7 0=13 ∧ H rows base 69 8=0 := by
  intro five
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.selected five

#print axioms profile_columns
#print axioms columns_excluded
#print axioms profile_fourteen_excluded
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_excluded
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_eighth_thirteen
end W20ScalarT240.Terminal69FiveFourteenEarlyContradiction
