import P196.W20ScalarT240.Terminal69EightSeventhEleventhClosedAlgebra
import P196.W20ScalarT240.Terminal69EightSeventhSeventeenNinthActual

namespace W20ScalarT240.Terminal69EightSeventhEleventhClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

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
    (p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 : Nat)
    (A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2)
    (v66 z67next y68next x69next : Nat) (G66 G67 G68 G69 : Fin 2) : Prop where
  prior : Terminal69EightSeventhSeventeenNinth.FutureProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75
  width_eleven : 11≤width
  source66_values : u66=6 ∨ u66=15
  vvalue : v66=(Q rows base 66).getD 10 0
  zvalue : z67next=(Q rows base 67).getD 10 0
  yvalue : y68next=(Q rows base 68).getD 10 0
  xvalue : x69next=(Q rows base 69).getD 9 0
  bounds : v66≤18 ∧ z67next≤18 ∧ y68next≤18 ∧ x69next≤18
  G66cut : G66.val=H rows base 66 11
  G67cut : G67.val=H rows base 67 11
  G68cut : G68.val=H rows base 68 11
  G69cut : G69.val=H rows base 69 10
  q66 : (Q rows base 66).take 11=[11,15,4,5,9,18,p66,t66,r66,u66,v66]
  q67 : (Q rows base 67).take 11=[11,8,10,9,15,8,10,3,10,14,z67next]
  q68 : (Q rows base 68).take 11=[3,18,1,0,11,18,0,8,1,9,y68next]
  q69 : (Q rows base 69).take 10=[12,10,1,2,11,9,8,9,10,x69next]
  forward66 : (Q rows base 67).take 11=
    (step 66 ((Q rows base 66).take 11) G66.val).take 11
  forward67 : (Q rows base 68).take 11=
    (step 67 ((Q rows base 67).take 11) G67.val).take 11
  forward68 : (Q rows base 69).take 10=
    (step 68 ((Q rows base 68).take 11) G68.val).take 10
  forward69 : (Q rows base 70).take 10=
    (step 69 ((Q rows base 69).take 10) G69.val).take 10
  link66 : F66.val=(v66+G66.val)/10
  link67 : (z67next+G67.val)/10=0
  link68 : (y68next+G68.val)/10=0
  link69 : (x69next+G69.val)/10=0
  image66 : z67next=eleventh67 t66 r66 u66 v66 G66.val
  image67 : y68next=eleventh68 z67next G67.val
  image68 : x69next=tenth69 y68next G68.val
  lower67 : 5≤z67next
  forced : z67next=9 ∧ G67.val=0 ∧ y68next=9 ∧ G68.val=0
  last_eighteen : x69next=18

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 : Nat)
    (A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2)
    (old : Terminal69EightSeventhSeventeenNinth.FutureProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75) :
    ∃ v66 z67next y68next x69next : Nat, ∃ G66 G67 G68 G69 : Fin 2,
      ColumnProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 v66 z67next y68next x69next G66 G67 G68 G69 := by
  have hw10 : 10≤width := old.prior.prior.width_ten
  have fourteen : (Q rows base 67).getD 9 0=14 :=
    old.prior.zvalue.symm.trans old.source_final.1
  have hw11 : 11≤width := by
    by_cases enough : 11≤width
    · exact enough
    · have w10 : width=10 := by omega
      have tail := caps_scalar_tail width rows hc (base+67) (by omega)
      change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail
      rw [w10] at tail
      change (Q rows base 67).getD 9 0=scalar (base+67) at tail
      exact False.elim ((scalar67_fourteen_disjoint base hb) (fourteen.symm.trans tail))
  have uvalues := source66_tenth_values t66 r66 u66 F66.val
    old.prior.prior.eighth66_values old.prior.prior.earlier66
    old.prior.bounds.1 (Nat.le_of_lt_succ F66.isLt)
    (old.source_final.1.symm.trans old.prior.image66)
  have entry67 : (Q rows base 67).take 10=[11,8,10,9,15,8,10,3,10,14] := by
    simpa only [old.source_final.1] using old.prior.q67
  have entry68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,8,1,9] := by
    simpa only [old.source_final.2.2.1] using old.prior.q68
  have entry69 : (Q rows base 69).take 9=[12,10,1,2,11,9,8,9,10] := by
    simpa only [old.selected.1] using old.prior.q69
  let v66 := (Q rows base 66).getD 10 0
  let z67next := (Q rows base 67).getD 10 0
  let y68next := (Q rows base 68).getD 10 0
  let x69next := (Q rows base 69).getD 9 0
  have ext66 := actual_extend width rows hc base hb 66 10 (by decide) hw11
    [11,15,4,5,9,18,p66,t66,r66,u66] old.prior.q66
  have ext67 := actual_extend width rows hc base hb 67 10 (by decide) hw11
    [11,8,10,9,15,8,10,3,10,14] entry67
  have ext68 := actual_extend width rows hc base hb 68 10 (by decide) hw11
    [3,18,1,0,11,18,0,8,1,9] entry68
  have ext69 := actual_extend width rows hc base hb 69 9 (by decide) hw10
    [12,10,1,2,11,9,8,9,10] entry69
  have q66 : (Q rows base 66).take 11=[11,15,4,5,9,18,p66,t66,r66,u66,v66] := ext66.1
  have q67 : (Q rows base 67).take 11=[11,8,10,9,15,8,10,3,10,14,z67next] := ext67.1
  have q68 : (Q rows base 68).take 11=[3,18,1,0,11,18,0,8,1,9,y68next] := ext68.1
  have q69 : (Q rows base 69).take 10=[12,10,1,2,11,9,8,9,10,x69next] := ext69.1
  obtain ⟨G66,G66cut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 11 (by decide) hw11 11 (by decide)
  obtain ⟨G67,G67cut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 11 (by decide) hw11 11 (by decide)
  obtain ⟨G68,G68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 11 (by decide) hw11 10 (by decide)
  obtain ⟨G69,G69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 10 (by decide) hw10 10 (by decide)
  change G66.val=H rows base 66 11 at G66cut
  change G67.val=H rows base 67 11 at G67cut
  change G68.val=H rows base 68 11 at G68cut
  change G69.val=H rows base 69 10 at G69cut
  change (Q rows base 67).take 11=
    (step 66 ((Q rows base 66).take 11) G66.val).take 11 at out66
  change (Q rows base 68).take 11=
    (step 67 ((Q rows base 67).take 11) G67.val).take 11 at out67
  change (Q rows base 69).take 10=
    (step 68 ((Q rows base 68).take 11) G68.val).take 10 at out68
  change (Q rows base 70).take 10=
    (step 69 ((Q rows base 69).take 10) G69.val).take 10 at out69
  have image66next : z67next=eleventh67 t66 r66 u66 v66 G66.val := by
    have out := out66
    rw [q66] at out
    exact (image_value _ _ 11 10 (by decide) out).trans
      (image66_eleventh p66 t66 r66 u66 v66 G66.val
        old.prior.prior.source66_values old.prior.prior.eighth66_values)
  have image67next : y68next=eleventh68 z67next G67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 11 10 (by decide) out).trans (image67_eleventh z67next G67.val)
  have image68next : x69next=tenth69 y68next G68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 10 9 (by decide) out).trans (image68_tenth y68next G68.val)
  have zero67 : H rows base 67 10=0 := old.prior.F67cut.symm.trans old.source_final.2.1
  have zero68 : H rows base 68 10=0 := old.prior.F68cut.symm.trans old.source_final.2.2.2
  have zero69 : H rows base 69 9=0 := old.prior.F69cut.symm.trans old.selected.2.1
  have link66 := actual_link width rows hc base hb 66 10 (by decide) hw11
  change H rows base 66 10=(v66+H rows base 66 11)/10 at link66
  rw [←old.prior.F66cut,←G66cut] at link66
  have link67 := actual_link width rows hc base hb 67 10 (by decide) hw11
  change H rows base 67 10=(z67next+H rows base 67 11)/10 at link67
  rw [←G67cut] at link67
  have gate67 : (z67next+G67.val)/10=0 := link67.symm.trans zero67
  have link68 := actual_link width rows hc base hb 68 10 (by decide) hw11
  change H rows base 68 10=(y68next+H rows base 68 11)/10 at link68
  rw [←G68cut] at link68
  have gate68 : (y68next+G68.val)/10=0 := link68.symm.trans zero68
  have link69 := actual_link width rows hc base hb 69 9 (by decide) hw10
  change H rows base 69 9=(x69next+H rows base 69 10)/10 at link69
  rw [←G69cut] at link69
  have gate69 : (x69next+G69.val)/10=0 := link69.symm.trans zero69
  have lower : 5≤z67next := by
    rw [image66next]
    exact eleventh67_lower t66 r66 u66 v66 G66.val uvalues ext66.2
      (Nat.le_of_lt_succ G66.isLt)
  have forced := two_zero_gates z67next G67.val y68next G68.val lower
    (Nat.le_of_lt_succ G67.isLt) gate67 gate68 image67next
  have last_eighteen : x69next=18 := by
    have out := image68next
    rw [forced.2.2.1,forced.2.2.2] at out
    exact out
  exact ⟨v66,z67next,y68next,x69next,G66,G67,G68,G69,{
    prior := old
    width_eleven := hw11
    source66_values := uvalues
    vvalue := rfl
    zvalue := rfl
    yvalue := rfl
    xvalue := rfl
    bounds := ⟨ext66.2,ext67.2,ext68.2,ext69.2⟩
    G66cut := G66cut
    G67cut := G67cut
    G68cut := G68cut
    G69cut := G69cut
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    forward66 := out66
    forward67 := out67
    forward68 := out68
    forward69 := out69
    link66 := link66
    link67 := gate67
    link68 := gate68
    link69 := gate69
    image66 := image66next
    image67 := image67next
    image68 := image68next
    lower67 := lower
    forced := forced
    last_eighteen := last_eighteen }⟩

theorem actual_columns_impossible
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 : Nat)
    (A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2)
    (v66 z67next y68next x69next : Nat) (G66 G67 G68 G69 : Fin 2)
    (col : ColumnProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 v66 z67next y68next x69next G66 G67 G68 G69) :
    False := by
  exact eleventh_columns_impossible t66 r66 u66 v66 G66.val z67next G67.val
    y68next G68.val x69next G69.val col.source66_values col.bounds.1
    (Nat.le_of_lt_succ G66.isLt) (Nat.le_of_lt_succ G67.isLt)
    col.image66 col.link67 col.image67 col.link68 col.image68 col.link69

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
  prior : Terminal69EightSeventhSeventeenNinth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : (Q rows base 69).getD 6 0=8 →
    ∃ t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new : Nat, ∃ A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,
    ∃ v66 z67eleventh y68eleventh x69tenth : Nat, ∃ G66 G67 G68 G69 : Fin 2,
      ColumnProfile width rows base p66 t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 v66 z67eleventh y68eleventh x69tenth G66 G67 G68 G69
  not_eight : (Q rows base 69).getD 6 0≠8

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
    (old : Terminal69EightSeventhSeventeenNinth.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have columns : (Q rows base 69).getD 6 0=8 →
      ∃ t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new : Nat, ∃ A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,
      ∃ v66 z67eleventh y68eleventh x69tenth : Nat, ∃ G66 G67 G68 G69 : Fin 2,
        ColumnProfile width rows base p66 t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 v66 z67eleventh y68eleventh x69tenth G66 G67 G68 G69 := by
    intro eight
    obtain ⟨t66,r66,m67,n68new,u66,z67,p68next,x69,y70new,z71new,w72new,t73new,u74new,v75new,A66,D66,B67,C68,F66,F67,F68,F69,F70,F71,F72,F73,F74,F75,ninth⟩ := old.columns eight
    obtain ⟨v66,z67eleventh,y68eleventh,x69tenth,G66,G67,G68,G69,col⟩ :=
      profile_columns width rows hc base hb p66 t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 ninth
    exact ⟨t66,r66,m67,n68new,u66,z67,p68next,x69,y70new,z71new,w72new,t73new,u74new,v75new,A66,D66,B67,C68,F66,F67,F68,F69,F70,F71,F72,F73,F74,F75,v66,z67eleventh,y68eleventh,x69tenth,G66,G67,G68,G69,col⟩
  have not_eight : (Q rows base 69).getD 6 0≠8 := by
    intro eight
    obtain ⟨t66,r66,m67,n68new,u66,z67,p68next,x69,y70new,z71new,w72new,t73new,u74new,v75new,A66,D66,B67,C68,F66,F67,F68,F69,F70,F71,F72,F73,F74,F75,v66,z67eleventh,y68eleventh,x69tenth,G66,G67,G68,G69,col⟩ := columns eight
    exact actual_columns_impossible width rows base p66 t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 v66 z67eleventh y68eleventh x69tenth G66 G67 G68 G69 col
  exact { prior := old, columns := columns, not_eight := not_eight }

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_closed_profile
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
    Terminal69EightSeventhSeventeenNinth.caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (eight : (Q rows base 69).getD 6 0=8) : False := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_eight_closed_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.not_eight eight

theorem caps_phase57_five_seventeen_four69two_seventh69_not_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0≠8 := by
  intro eight
  exact caps_phase57_five_seventeen_four69two_seventh69_eight_excluded
    width rows hc base hb hfive hseventeen hfifth hone htwo eight

#print axioms profile_columns
#print axioms actual_columns_impossible
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_closed_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_excluded
#print axioms caps_phase57_five_seventeen_four69two_seventh69_not_eight
end W20ScalarT240.Terminal69EightSeventhEleventhClosed
