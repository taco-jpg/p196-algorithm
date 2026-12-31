import P196.W20ScalarT240.Terminal69EightSeventhSeventeenSourceAlgebra
import P196.W20ScalarT240.Terminal69EightSeventhSeventeenFutureActual

namespace W20ScalarT240.Terminal69EightSeventhSeventeenSource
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

structure NinthProfile (width : Nat) (rows : List (List Nat))
    (base p66 t66 r66 m67 n68 : Nat) (A66 D66 B67 C68 : Fin 2) : Prop where
  width_nine : 9≤width
  width_ten : 10≤width
  source66_values : p66=1 ∨ p66=10
  tvalue : t66=(Q rows base 66).getD 7 0
  rvalue : r66=(Q rows base 66).getD 8 0
  mvalue : m67=(Q rows base 67).getD 8 0
  nvalue : n68=(Q rows base 68).getD 8 0
  bounds : t66≤18 ∧ r66≤18 ∧ m67≤18 ∧ n68≤18
  A66cut : A66.val=H rows base 66 8
  D66cut : D66.val=H rows base 66 9
  B67cut : B67.val=H rows base 67 9
  C68cut : C68.val=H rows base 68 9
  low_source67 : H rows base 67 8=0
  high69eight : H rows base 69 8=1
  q66eight : (Q rows base 66).take 8=[11,15,4,5,9,18,p66,t66]
  q66 : (Q rows base 66).take 9=[11,15,4,5,9,18,p66,t66,r66]
  q67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,8,m67]
  q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,17,n68]
  forward66_eighth : (Q rows base 67).take 8=
    (step 66 ((Q rows base 66).take 8) A66.val).take 8
  forward66 : (Q rows base 67).take 9=
    (step 66 ((Q rows base 66).take 9) D66.val).take 9
  forward67 : (Q rows base 68).take 9=
    (step 67 ((Q rows base 67).take 9) B67.val).take 9
  forward68 : (Q rows base 69).take 8=
    (step 68 ((Q rows base 68).take 9) C68.val).take 8
  link66seven : H rows base 66 7=(t66+A66.val)/10
  link66eight : A66.val=(r66+D66.val)/10
  link67eight : (m67+B67.val)/10=0
  link68eight : H rows base 68 8=(n68+C68.val)/10
  image66_eighth : 8=eighth67 p66 t66 A66.val
  eighth66_values : t66=7 ∨ t66=16
  image66 : m67=ninth67 t66 r66 D66.val
  image67 : n68=ninth68 m67 B67.val
  image68 : (Q rows base 69).getD 7 0=eighth69 n68 C68.val
  selected : m67=7 ∧ B67.val=1 ∧ n68=15 ∧ (Q rows base 69).getD 7 0=14
  earlier66 : r66=0 ∨ (t66=16 ∧ r66=9 ∧ D66.val=1)

theorem profile_ninth_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw9 : 9≤width) (p66 : Nat) (hp66 : p66=1 ∨ p66=10)
    (entry66 : (Q rows base 66).take 7=[11,15,4,5,9,18,p66])
    (entry67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,8])
    (entry68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,17])
    (old67 : H rows base 67 8=0)
    (values69 : (Q rows base 69).getD 7 0=9 ∨ (Q rows base 69).getD 7 0=14)
    (old69 : H rows base 69 8=1) :
    ∃ t66 r66 m67 n68 : Nat, ∃ A66 D66 B67 C68 : Fin 2,
      NinthProfile width rows base p66 t66 r66 m67 n68 A66 D66 B67 C68 := by
  have hw8 : 8≤width := by omega
  let t66 := (Q rows base 66).getD 7 0
  let r66 := (Q rows base 66).getD 8 0
  let m67 := (Q rows base 67).getD 8 0
  let n68 := (Q rows base 68).getD 8 0
  have ext66eight := actual_extend width rows hc base hb 66 7 (by decide) hw8
    [11,15,4,5,9,18,p66] entry66
  have q66eight : (Q rows base 66).take 8=[11,15,4,5,9,18,p66,t66] :=
    ext66eight.1
  obtain ⟨A66,A66cut,out66eight⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  change A66.val=H rows base 66 8 at A66cut
  change (Q rows base 67).take 8=
    (step 66 ((Q rows base 66).take 8) A66.val).take 8 at out66eight
  have source8 : (Q rows base 67).getD 7 0=8 := by
    have value := take_value _ _ 8 7 (by decide) entry67
    exact value
  have image66eight : 8=eighth67 p66 t66 A66.val := by
    have out := out66eight
    rw [q66eight] at out
    exact source8.symm.trans ((image_value _ _ 8 7 (by decide) out).trans
      (image66_eighth p66 t66 A66.val hp66))
  have tvalues : t66=7 ∨ t66=16 :=
    eighth66_values p66 t66 A66.val hp66 ext66eight.2
      (Nat.le_of_lt_succ A66.isLt) image66eight
  have ext66 := actual_extend width rows hc base hb 66 8 (by decide) hw9
    [11,15,4,5,9,18,p66,t66] q66eight
  have ext67 := actual_extend width rows hc base hb 67 8 (by decide) hw9
    [11,8,10,9,15,8,10,8] entry67
  have ext68 := actual_extend width rows hc base hb 68 8 (by decide) hw9
    [3,18,1,0,11,18,0,17] entry68
  have q66 : (Q rows base 66).take 9=[11,15,4,5,9,18,p66,t66,r66] := ext66.1
  have q67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,8,m67] := ext67.1
  have q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,17,n68] := ext68.1
  obtain ⟨D66,D66cut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨B67,B67cut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨C68,C68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 9 (by decide) hw9 8 (by decide)
  change D66.val=H rows base 66 9 at D66cut
  change B67.val=H rows base 67 9 at B67cut
  change C68.val=H rows base 68 9 at C68cut
  change (Q rows base 67).take 9=
    (step 66 ((Q rows base 66).take 9) D66.val).take 9 at out66
  change (Q rows base 68).take 9=
    (step 67 ((Q rows base 67).take 9) B67.val).take 9 at out67
  change (Q rows base 69).take 8=
    (step 68 ((Q rows base 68).take 9) C68.val).take 8 at out68
  have image66next : m67=ninth67 t66 r66 D66.val := by
    have out := out66
    rw [q66] at out
    exact (image_value _ _ 9 8 (by decide) out).trans
      (image66_ninth p66 t66 r66 D66.val hp66 tvalues)
  have image67next : n68=ninth68 m67 B67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image67_ninth m67 B67.val)
  have image68next : (Q rows base 69).getD 7 0=eighth69 n68 C68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image68_eighth n68 C68.val)
  have link66seven := actual_link width rows hc base hb 66 7 (by decide) hw8
  change H rows base 66 7=(t66+H rows base 66 8)/10 at link66seven
  rw [←A66cut] at link66seven
  have link66eight := actual_link width rows hc base hb 66 8 (by decide) hw9
  change H rows base 66 8=(r66+H rows base 66 9)/10 at link66eight
  rw [←A66cut,←D66cut] at link66eight
  have link67 := actual_link width rows hc base hb 67 8 (by decide) hw9
  change H rows base 67 8=(m67+H rows base 67 9)/10 at link67
  rw [←B67cut] at link67
  have gate67 : (m67+B67.val)/10=0 := link67.symm.trans old67
  have link68 := actual_link width rows hc base hb 68 8 (by decide) hw9
  change H rows base 68 8=(n68+H rows base 68 9)/10 at link68
  rw [←C68cut] at link68
  have selected := ninth68_forced t66 r66 D66.val m67 B67.val n68 C68.val
    ((Q rows base 69).getD 7 0) tvalues ext66.2
    (Nat.le_of_lt_succ D66.isLt) (Nat.le_of_lt_succ B67.isLt)
    ext68.2 (Nat.le_of_lt_succ C68.isLt)
    image66next gate67 image67next image68next values69
  have earlier := ninth67_seven_inverse t66 r66 D66.val tvalues ext66.2
    (Nat.le_of_lt_succ D66.isLt) (selected.1.symm.trans image66next)
  have hw10 : 10≤width := by
    by_cases enough : 10≤width
    · exact enough
    · have w9 : width=9 := by omega
      have tail := caps_scalar_tail width rows hc (base+67) (by omega)
      change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail
      rw [w9] at tail
      change m67=scalar (base+67) at tail
      exact False.elim ((scalar67_seven_disjoint base hb) (selected.1.symm.trans tail))
  exact ⟨t66,r66,m67,n68,A66,D66,B67,C68,{
    width_nine := hw9
    width_ten := hw10
    source66_values := hp66
    tvalue := rfl
    rvalue := rfl
    mvalue := rfl
    nvalue := rfl
    bounds := ⟨ext66eight.2,ext66.2,ext67.2,ext68.2⟩
    A66cut := A66cut
    D66cut := D66cut
    B67cut := B67cut
    C68cut := C68cut
    low_source67 := old67
    high69eight := old69
    q66eight := q66eight
    q66 := q66
    q67 := q67
    q68 := q68
    forward66_eighth := out66eight
    forward66 := out66
    forward67 := out67
    forward68 := out68
    link66seven := link66seven
    link66eight := link66eight
    link67eight := gate67
    link68eight := link68
    image66_eighth := image66eight
    eighth66_values := tvalues
    image66 := image66next
    image67 := image67next
    image68 := image68next
    selected := selected
    earlier66 := earlier }⟩

structure TenthProfile (width : Nat) (rows : List (List Nat))
    (base p66 t66 r66 m67 n68 u66 z67 p68 x69 : Nat)
    (A66 D66 B67 C68 F66 F67 F68 F69 : Fin 2) : Prop where
  prior : NinthProfile width rows base p66 t66 r66 m67 n68 A66 D66 B67 C68
  uvalue : u66=(Q rows base 66).getD 9 0
  zvalue : z67=(Q rows base 67).getD 9 0
  pvalue : p68=(Q rows base 68).getD 9 0
  xvalue : x69=(Q rows base 69).getD 8 0
  bounds : u66≤18 ∧ z67≤18 ∧ p68≤18 ∧ x69≤18
  F66cut : F66.val=H rows base 66 10
  F67cut : F67.val=H rows base 67 10
  F68cut : F68.val=H rows base 68 10
  F69cut : F69.val=H rows base 69 9
  q66 : (Q rows base 66).take 10=[11,15,4,5,9,18,p66,t66,r66,u66]
  q67 : (Q rows base 67).take 10=[11,8,10,9,15,8,10,8,7,z67]
  q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,17,15,p68]
  q69 : (Q rows base 69).take 9=(Q rows base 69).take 8++[x69]
  forward66 : (Q rows base 67).take 10=
    (step 66 ((Q rows base 66).take 10) F66.val).take 10
  forward67 : (Q rows base 68).take 10=
    (step 67 ((Q rows base 67).take 10) F67.val).take 10
  forward68 : (Q rows base 69).take 9=
    (step 68 ((Q rows base 68).take 10) F68.val).take 9
  forward69 : (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) F69.val).take 9
  link66 : D66.val=(u66+F66.val)/10
  link67 : (z67+F67.val)/10=1
  link68 : C68.val=(p68+F68.val)/10
  link69 : (x69+F69.val)/10=1
  image66 : z67=tenth67 t66 r66 u66 F66.val
  image67 : p68=tenth68 z67 F67.val
  image68 : x69=ninth69 p68 F68.val
  upper67 : z67≤10
  values68 : p68=0 ∨ p68=1 ∨ p68=9
  upper69 : x69≤7

theorem profile_tenth_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p66 t66 r66 m67 n68 : Nat) (A66 D66 B67 C68 : Fin 2)
    (old : NinthProfile width rows base p66 t66 r66 m67 n68 A66 D66 B67 C68) :
    ∃ u66 z67 p68 x69 : Nat, ∃ F66 F67 F68 F69 : Fin 2,
      TenthProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69
        A66 D66 B67 C68 F66 F67 F68 F69 := by
  have hw9 : 9≤width := old.width_nine
  have hw10 : 10≤width := old.width_ten
  have entry67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,8,7] := by
    simpa only [old.selected.1] using old.q67
  have entry68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,17,15] := by
    simpa only [old.selected.2.2.1] using old.q68
  let u66 := (Q rows base 66).getD 9 0
  let z67 := (Q rows base 67).getD 9 0
  let p68 := (Q rows base 68).getD 9 0
  let x69 := (Q rows base 69).getD 8 0
  have ext66 := actual_extend width rows hc base hb 66 9 (by decide) hw10
    [11,15,4,5,9,18,p66,t66,r66] old.q66
  have ext67 := actual_extend width rows hc base hb 67 9 (by decide) hw10
    [11,8,10,9,15,8,10,8,7] entry67
  have ext68 := actual_extend width rows hc base hb 68 9 (by decide) hw10
    [3,18,1,0,11,18,0,17,15] entry68
  have ext69 := actual_extend width rows hc base hb 69 8 (by decide) hw9
    ((Q rows base 69).take 8) rfl
  have q66 : (Q rows base 66).take 10=[11,15,4,5,9,18,p66,t66,r66,u66] := ext66.1
  have q67 : (Q rows base 67).take 10=[11,8,10,9,15,8,10,8,7,z67] := ext67.1
  have q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,17,15,p68] := ext68.1
  have q69 : (Q rows base 69).take 9=(Q rows base 69).take 8++[x69] := ext69.1
  obtain ⟨F66,F66cut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 10 (by decide) hw10 10 (by decide)
  obtain ⟨F67,F67cut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 10 (by decide) hw10 10 (by decide)
  obtain ⟨F68,F68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 10 (by decide) hw10 9 (by decide)
  obtain ⟨F69,F69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change F66.val=H rows base 66 10 at F66cut
  change F67.val=H rows base 67 10 at F67cut
  change F68.val=H rows base 68 10 at F68cut
  change F69.val=H rows base 69 9 at F69cut
  change (Q rows base 67).take 10=
    (step 66 ((Q rows base 66).take 10) F66.val).take 10 at out66
  change (Q rows base 68).take 10=
    (step 67 ((Q rows base 67).take 10) F67.val).take 10 at out67
  change (Q rows base 69).take 9=
    (step 68 ((Q rows base 68).take 10) F68.val).take 9 at out68
  change (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) F69.val).take 9 at out69
  have image66next : z67=tenth67 t66 r66 u66 F66.val := by
    have out := out66
    rw [q66] at out
    exact (image_value _ _ 10 9 (by decide) out).trans
      (image66_tenth p66 t66 r66 u66 F66.val old.source66_values old.eighth66_values)
  have image67next : p68=tenth68 z67 F67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 10 9 (by decide) out).trans (image67_tenth z67 F67.val)
  have image68next : x69=ninth69 p68 F68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image68_ninth p68 F68.val)
  have link66 := actual_link width rows hc base hb 66 9 (by decide) hw10
  change H rows base 66 9=(u66+H rows base 66 10)/10 at link66
  rw [←old.D66cut,←F66cut] at link66
  have link67 := actual_link width rows hc base hb 67 9 (by decide) hw10
  change H rows base 67 9=(z67+H rows base 67 10)/10 at link67
  rw [←old.B67cut,←F67cut] at link67
  have gate67 : (z67+F67.val)/10=1 := link67.symm.trans old.selected.2.1
  have link68 := actual_link width rows hc base hb 68 9 (by decide) hw10
  change H rows base 68 9=(p68+H rows base 68 10)/10 at link68
  rw [←old.C68cut,←F68cut] at link68
  have link69 := actual_link width rows hc base hb 69 8 (by decide) hw9
  change H rows base 69 8=(x69+H rows base 69 9)/10 at link69
  rw [←F69cut] at link69
  have gate69 : (x69+F69.val)/10=1 := link69.symm.trans old.high69eight
  have upper67 : z67≤10 := by
    rw [image66next]
    exact tenth67_upper t66 r66 D66.val u66 F66.val old.eighth66_values
      (Nat.le_of_lt_succ D66.isLt) old.earlier66 link66
  have values68 := tenth68_values z67 F67.val p68 upper67
    (Nat.le_of_lt_succ F67.isLt) gate67 image67next
  have upper69 : x69≤7 := by
    rw [image68next]
    exact ninth69_upper p68 F68.val values68 (Nat.le_of_lt_succ F68.isLt)
  exact ⟨u66,z67,p68,x69,F66,F67,F68,F69,{
    prior := old
    uvalue := rfl
    zvalue := rfl
    pvalue := rfl
    xvalue := rfl
    bounds := ⟨ext66.2,ext67.2,ext68.2,ext69.2⟩
    F66cut := F66cut
    F67cut := F67cut
    F68cut := F68cut
    F69cut := F69cut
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
    link68 := link68
    link69 := gate69
    image66 := image66next
    image67 := image67next
    image68 := image68next
    upper67 := upper67
    values68 := values68
    upper69 := upper69 }⟩

theorem actual_columns_impossible
    (width : Nat) (rows : List (List Nat))
    (base p66 t66 r66 m67 n68 u66 z67 p68 x69 : Nat)
    (A66 D66 B67 C68 F66 F67 F68 F69 : Fin 2)
    (col : TenthProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69
      A66 D66 B67 C68 F66 F67 F68 F69) : False := by
  exact tenth_columns_impossible t66 r66 D66.val u66 F66.val z67 F67.val p68
    F68.val x69 F69.val col.prior.eighth66_values (Nat.le_of_lt_succ D66.isLt)
    (Nat.le_of_lt_succ F67.isLt) (Nat.le_of_lt_succ F68.isLt)
    (Nat.le_of_lt_succ F69.isLt) col.prior.earlier66 col.link66
    col.image66 col.link67 col.image67 col.image68 col.link69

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
  prior : Terminal69EightSeventhSeventeenFuture.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  source_columns : (Q rows base 69).getD 6 0=8 → (Q rows base 67).getD 7 0=8 →
    ∃ t66 r66 m67 n68new u66 z67 p68next x69 : Nat,
    ∃ A66 D66 B67 C68 F66 F67 F68 F69 : Fin 2,
      TenthProfile width rows base p66 t66 r66 m67 n68new u66 z67 p68next x69
        A66 D66 B67 C68 F66 F67 F68 F69
  source67_not_eight : (Q rows base 69).getD 6 0=8 → (Q rows base 67).getD 7 0≠8
  source67_three : (Q rows base 69).getD 6 0=8 → (Q rows base 67).getD 7 0=3
  source67_cut_one : (Q rows base 69).getD 6 0=8 → H rows base 67 8=1
  source68_eight : (Q rows base 69).getD 6 0=8 → (Q rows base 68).getD 7 0=8
  source68_cut_zero : (Q rows base 69).getD 6 0=8 → H rows base 68 7=0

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
    (old : Terminal69EightSeventhSeventeenFuture.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have high := old.prior
  have refined := high.prior.prior.prior
  have root := refined.prior
  have pvalues : p66=1 ∨ p66=10 := refined.source_ports.elim
    (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  have source_columns : (Q rows base 69).getD 6 0=8 → (Q rows base 67).getD 7 0=8 →
    ∃ t66 r66 m67 n68new u66 z67 p68next x69 : Nat,
    ∃ A66 D66 B67 C68 F66 F67 F68 F69 : Fin 2,
      TenthProfile width rows base p66 t66 r66 m67 n68new u66 z67 p68next x69
        A66 D66 B67 C68 F66 F67 F68 F69 := by
    intro eight bad
    obtain ⟨p70,p71,s67,e68,n68old,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,hi⟩ :=
      high.columns eight
    have s8 : s67=8 := hi.source.svalue.trans bad
    have ports : J67.val=0 ∧ e68=17 := by
      rcases hi.source.selected with first | second
      · omega
      · exact ⟨second.2.1,second.2.2.1⟩
    have entry67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,8] := by
      simpa only [s8] using hi.source.q67
    have entry68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,17] := by
      simpa only [ports.2] using hi.source.q68
    have zero67 : H rows base 67 8=0 := hi.source.J67cut.symm.trans ports.1
    have future := old.source69 eight
    obtain ⟨t66,r66,m67,n68new,A66,D66,B67,C68,ninth⟩ :=
      profile_ninth_columns width rows hc base hb hi.source.width_nine p66 pvalues
        root.columns.q66 entry67 entry68 zero67 future.1 future.2
    obtain ⟨u66,z67,p68next,x69,F66,F67,F68,F69,tenth⟩ :=
      profile_tenth_columns width rows hc base hb p66 t66 r66 m67 n68new
        A66 D66 B67 C68 ninth
    exact ⟨t66,r66,m67,n68new,u66,z67,p68next,x69,A66,D66,B67,C68,F66,F67,F68,F69,tenth⟩
  have not_eight : (Q rows base 69).getD 6 0=8 → (Q rows base 67).getD 7 0≠8 := by
    intro eight bad
    obtain ⟨t66,r66,m67,n68new,u66,z67,p68next,x69,A66,D66,B67,C68,F66,F67,F68,F69,col⟩ :=
      source_columns eight bad
    exact actual_columns_impossible width rows base p66 t66 r66 m67 n68new
      u66 z67 p68next x69 A66 D66 B67 C68 F66 F67 F68 F69 col
  have remaining : (Q rows base 69).getD 6 0=8 →
      (Q rows base 67).getD 7 0=3 ∧ H rows base 67 8=1 ∧
        (Q rows base 68).getD 7 0=8 ∧ H rows base 68 7=0 := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68old,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,hi⟩ :=
      high.columns eight
    rcases hi.source.selected with first | second
    · exact ⟨hi.source.svalue.symm.trans first.1,
        hi.source.J67cut.symm.trans first.2.1,
        hi.source.evalue.symm.trans first.2.2.1,
        hi.source.old68cut.symm.trans first.2.2.2⟩
    · exact False.elim (not_eight eight (hi.source.svalue.symm.trans second.1))
  exact {
    prior := old
    source_columns := source_columns
    source67_not_eight := not_eight
    source67_three := fun h => (remaining h).1
    source67_cut_one := fun h => (remaining h).2.1
    source68_eight := fun h => (remaining h).2.2.1
    source68_cut_zero := fun h => (remaining h).2.2.2 }

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_source_profile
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
    Terminal69EightSeventhSeventeenFuture.caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_future_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_source_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=8 →
      (Q rows base 67).getD 7 0=3 ∧ H rows base 67 8=1 ∧
        (Q rows base 68).getD 7 0=8 ∧ H rows base 68 7=0 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_source_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  intro eight
  exact ⟨profile.source67_three eight,profile.source67_cut_one eight,
    profile.source68_eight eight,profile.source68_cut_zero eight⟩

#print axioms profile_ninth_columns
#print axioms profile_tenth_columns
#print axioms actual_columns_impossible
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_source_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_source_values
end W20ScalarT240.Terminal69EightSeventhSeventeenSource
