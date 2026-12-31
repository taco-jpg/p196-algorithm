import P196.W20ScalarT240.Terminal69EightSeventhHighCutAlgebra
import P196.W20ScalarT240.Terminal72EighteenSeventhExcludedActual

namespace W20ScalarT240.Terminal69EightSeventhHighCut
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

structure SourceProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (K68 : Fin 2) (s67 e68 : Nat) (J67 J68 : Fin 2) : Prop where
  width_eight : 8≤width
  width_nine : 9≤width
  svalue : s67=(Q rows base 67).getD 7 0
  evalue : e68=(Q rows base 68).getD 7 0
  bounds : s67≤18 ∧ e68≤18
  old67zero : H rows base 67 7=0
  old68cut : K68.val=H rows base 68 7
  J67cut : J67.val=H rows base 67 8
  J68cut : J68.val=H rows base 68 8
  low67seven : lowCarryAt (Q rows base 67) (leftLow (base+67) (cut (base+67))) 7=1
  low68seven : lowCarryAt (Q rows base 68) (leftLow (base+68) (cut (base+68))) 7=0
  q67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,s67]
  q68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,e68]
  forward67 : (Q rows base 68).take 8=
    (step 67 ((Q rows base 67).take 8) J67.val).take 8
  forward68 : (Q rows base 69).take 7=
    (step 68 ((Q rows base 68).take 8) J68.val).take 7
  link67 : (s67+J67.val)/10=0
  link68 : K68.val=(e68+J68.val)/10
  image67 : e68=eighth68 s67 J67.val
  image68 : 8=seventh69 e68 J68.val
  selected : (s67=3 ∧ J67.val=1 ∧ e68=8 ∧ K68.val=0) ∨
    (s67=8 ∧ J67.val=0 ∧ e68=17 ∧ K68.val=1)

theorem profile_source_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (K68 : Fin 2) (old68 : K68.val=H rows base 68 7)
    (old67 : H rows base 67 7=0)
    (q67seven : (Q rows base 67).take 7=[11,8,10,9,15,8,10])
    (q68seven : (Q rows base 68).take 7=[3,18,1,0,11,18,0])
    (eight : (Q rows base 69).getD 6 0=8) :
    ∃ s67 e68 : Nat, ∃ J67 J68 : Fin 2,
      SourceProfile width rows base K68 s67 e68 J67 J68 := by
  let s67 := (Q rows base 67).getD 7 0
  let e68 := (Q rows base 68).getD 7 0
  have ext67 := actual_extend width rows hc base hb 67 7 (by decide) hw8
    [11,8,10,9,15,8,10] q67seven
  have ext68 := actual_extend width rows hc base hb 68 7 (by decide) hw8
    [3,18,1,0,11,18,0] q68seven
  have q67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,s67] := ext67.1
  have q68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,e68] := ext68.1
  obtain ⟨J67,J67cut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J68,J68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  change J67.val=H rows base 67 8 at J67cut
  change J68.val=H rows base 68 8 at J68cut
  change (Q rows base 68).take 8=
    (step 67 ((Q rows base 67).take 8) J67.val).take 8 at out67
  change (Q rows base 69).take 7=
    (step 68 ((Q rows base 68).take 8) J68.val).take 7 at out68
  have image67next : e68=eighth68 s67 J67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image67 s67 J67.val)
  have image68next : 8=seventh69 e68 J68.val := by
    have out := out68
    rw [q68] at out
    exact eight.symm.trans ((image_value _ _ 7 6 (by decide) out).trans
      (image68 e68 J68.val ext68.2 (Nat.le_of_lt_succ J68.isLt)))
  have link67 := actual_link width rows hc base hb 67 7 (by decide) hw8
  change H rows base 67 7=(s67+H rows base 67 8)/10 at link67
  rw [←J67cut] at link67
  have gate67 : (s67+J67.val)/10=0 := link67.symm.trans old67
  have link68 := actual_link width rows hc base hb 68 7 (by decide) hw8
  change H rows base 68 7=(e68+H rows base 68 8)/10 at link68
  rw [←old68,←J68cut] at link68
  have selected := source_fibres s67 e68 J67.val J68.val K68.val
    ext67.2 ext68.2 (Nat.le_of_lt_succ J67.isLt) (Nat.le_of_lt_succ J68.isLt)
    gate67 image67next image68next link68
  have svalues : s67=3 ∨ s67=8 := selected.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hw9 : 9≤width := by
    by_cases enough : 9≤width
    · exact enough
    · have w8 : width=8 := by omega
      have tail := caps_scalar_tail width rows hc (base+67) (by omega)
      change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail
      rw [w8] at tail
      change s67=scalar (base+67) at tail
      exact False.elim ((scalar67_disjoint base s67 hb svalues) tail)
  have low67 : lowCarryAt (Q rows base 67)
      (leftLow (base+67) (cut (base+67))) 7=1 := by
    change (norm ((Q rows base 67).take 7) (leftLow (base+67) (cut (base+67)))).2=1
    rw [q67seven]
    exact low67_seven _ (leftLow_le_one _ _)
  have low68 : lowCarryAt (Q rows base 68)
      (leftLow (base+68) (cut (base+68))) 7=0 := by
    change (norm ((Q rows base 68).take 7) (leftLow (base+68) (cut (base+68)))).2=0
    rw [q68seven]
    exact low68_seven _ (leftLow_le_one _ _)
  exact ⟨s67,e68,J67,J68,{
    width_eight := hw8
    width_nine := hw9
    svalue := rfl
    evalue := rfl
    bounds := ⟨ext67.2,ext68.2⟩
    old67zero := old67
    old68cut := old68
    J67cut := J67cut
    J68cut := J68cut
    low67seven := low67
    low68seven := low68
    q67 := q67
    q68 := q68
    forward67 := out67
    forward68 := out68
    link67 := gate67
    link68 := link68
    image67 := image67next
    image68 := image68next
    selected := selected }⟩

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base p72 : Nat)
    (K68 : Fin 2) (p70 p71 s67 e68 n68 r69 e70 e71 : Nat)
    (K69 K70 K71 J67 J68 I68 J69 J70 J71 : Fin 2) : Prop where
  prior : Terminal72EighteenSeventhExcluded.EightProfile rows base p72 p70 p71 K69 K70 K71
  source : SourceProfile width rows base K68 s67 e68 J67 J68
  nvalue : n68=(Q rows base 68).getD 8 0
  rvalue : r69=(Q rows base 69).getD 7 0
  e70value : e70=(Q rows base 70).getD 7 0
  e71value : e71=(Q rows base 71).getD 7 0
  bounds : n68≤18 ∧ r69≤18 ∧ e70≤18 ∧ e71≤18
  I68cut : I68.val=H rows base 68 9
  J69cut : J69.val=H rows base 69 8
  J70cut : J70.val=H rows base 70 8
  J71cut : J71.val=H rows base 71 8
  low69seven : lowCarryAt (Q rows base 69) (leftLow (base+69) (cut (base+69))) 7=0
  low70seventeen : K69.val=0 →
    lowCarryAt (Q rows base 70) (leftLow (base+70) (cut (base+70))) 7=1
  q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,e68,n68]
  q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,8,r69]
  q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,p70,e70]
  q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,p71,e71]
  forward68 : (Q rows base 69).take 8=
    (step 68 ((Q rows base 68).take 9) I68.val).take 8
  forward69 : (Q rows base 70).take 8=
    (step 69 ((Q rows base 69).take 8) J69.val).take 8
  forward70 : (Q rows base 71).take 8=
    (step 70 ((Q rows base 70).take 8) J70.val).take 8
  forward71 : (Q rows base 72).take 8=
    (step 71 ((Q rows base 71).take 8) J71.val).take 8
  link68 : J68.val=(n68+I68.val)/10
  link69 : K69.val=(r69+J69.val)/10
  link70 : K70.val=(e70+J70.val)/10
  link71 : (e71+J71.val)/10=0
  image68 : r69=eighth69 e68 n68 I68.val
  image69 : e70=eighth70 r69 J69.val
  image70_low : K69.val=0 → e71=eighth71 e70 J70.val
  lower69 : 7≤r69
  high69one : K69.val=1
  selected : p70=18 ∧ p71=8 ∧ p72=17

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p72 : Nat) (K68 : Fin 2) (p70 p71 s67 e68 : Nat)
    (K69 K70 K71 J67 J68 : Fin 2)
    (old : Terminal72EighteenSeventhExcluded.EightProfile rows base p72 p70 p71 K69 K70 K71)
    (source : SourceProfile width rows base K68 s67 e68 J67 J68) :
    ∃ n68 r69 e70 e71 : Nat, ∃ I68 J69 J70 J71 : Fin 2,
      ColumnProfile width rows base p72 K68 p70 p71 s67 e68 n68 r69 e70 e71
        K69 K70 K71 J67 J68 I68 J69 J70 J71 := by
  have hw8 : 8≤width := source.width_eight
  have hw9 : 9≤width := source.width_nine
  let n68 := (Q rows base 68).getD 8 0
  let r69 := (Q rows base 69).getD 7 0
  let e70 := (Q rows base 70).getD 7 0
  let e71 := (Q rows base 71).getD 7 0
  have ext68 := actual_extend width rows hc base hb 68 8 (by decide) hw9
    [3,18,1,0,11,18,0,e68] source.q68
  have ext69 := actual_extend width rows hc base hb 69 7 (by decide) hw8
    [12,10,1,2,11,9,8] old.q69
  have ext70 := actual_extend width rows hc base hb 70 7 (by decide) hw8
    [5,1,3,5,2,9,p70] old.q70
  have ext71 := actual_extend width rows hc base hb 71 7 (by decide) hw8
    [13,6,4,8,7,12,p71] old.q71
  have q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,e68,n68] := ext68.1
  have q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,8,r69] := ext69.1
  have q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,p70,e70] := ext70.1
  have q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,p71,e71] := ext71.1
  obtain ⟨I68,I68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 9 (by decide) hw9 8 (by decide)
  obtain ⟨J69,J69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J70,J70cut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J71,J71cut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  change I68.val=H rows base 68 9 at I68cut
  change J69.val=H rows base 69 8 at J69cut
  change J70.val=H rows base 70 8 at J70cut
  change J71.val=H rows base 71 8 at J71cut
  change (Q rows base 69).take 8=
    (step 68 ((Q rows base 68).take 9) I68.val).take 8 at out68
  change (Q rows base 70).take 8=
    (step 69 ((Q rows base 69).take 8) J69.val).take 8 at out69
  change (Q rows base 71).take 8=
    (step 70 ((Q rows base 70).take 8) J70.val).take 8 at out70
  change (Q rows base 72).take 8=
    (step 71 ((Q rows base 71).take 8) J71.val).take 8 at out71
  have image68next : r69=eighth69 e68 n68 I68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image68_ninth e68 n68 I68.val)
  have image69next : e70=eighth70 r69 J69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image69_eighth r69 J69.val)
  have image70next : K69.val=0 → e71=eighth71 e70 J70.val := by
    intro zero
    have p17 : p70=17 := by simpa only [zero,Nat.add_zero] using old.image69
    have out := out70
    rw [q70,p17] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image70_eighth e70 J70.val)
  have link68 := actual_link width rows hc base hb 68 8 (by decide) hw9
  change H rows base 68 8=(n68+H rows base 68 9)/10 at link68
  rw [←source.J68cut,←I68cut] at link68
  have link69 := actual_link width rows hc base hb 69 7 (by decide) hw8
  change H rows base 69 7=(r69+H rows base 69 8)/10 at link69
  rw [←old.K69cut,←J69cut] at link69
  have link70 := actual_link width rows hc base hb 70 7 (by decide) hw8
  change H rows base 70 7=(e70+H rows base 70 8)/10 at link70
  rw [←old.K70cut,←J70cut] at link70
  have link71 := actual_link width rows hc base hb 71 7 (by decide) hw8
  change H rows base 71 7=(e71+H rows base 71 8)/10 at link71
  rw [←old.K71cut,←J71cut] at link71
  have gate71 : (e71+J71.val)/10=0 := link71.symm.trans old.target_zero
  have evalues : e68=8 ∨ e68=17 := source.selected.elim
    (fun h => Or.inl h.2.2.1) (fun h => Or.inr h.2.2.1)
  have lower : 7≤r69 := by
    rw [image68next]
    exact lower69 e68 n68 I68.val evalues ext68.2 (Nat.le_of_lt_succ I68.isLt)
  have one : K69.val=1 := by
    by_cases one : K69.val=1
    · exact one
    · have bound : K69.val≤1 := Nat.le_of_lt_succ K69.isLt
      have zero : K69.val=0 := by omega
      have gate69 : (r69+J69.val)/10=0 := link69.symm.trans zero
      exact False.elim (low_branch_impossible r69 e70 e71 J69.val J70.val J71.val
        (Nat.le_of_lt_succ J69.isLt) (Nat.le_of_lt_succ J70.isLt)
        (Nat.le_of_lt_succ J71.isLt) lower gate69 image69next (image70next zero) gate71)
  have selected : p70=18 ∧ p71=8 ∧ p72=17 := by
    rcases old.selected with first | second
    · have bad : (0 : Nat)=1 := first.1.symm.trans one
      exact False.elim (Nat.zero_ne_one bad)
    · exact second.2
  have low69 : lowCarryAt (Q rows base 69)
      (leftLow (base+69) (cut (base+69))) 7=0 := by
    change (norm ((Q rows base 69).take 7) (leftLow (base+69) (cut (base+69)))).2=0
    rw [old.q69]
    exact low69_seven _ (leftLow_le_one _ _)
  have low70 : K69.val=0 → lowCarryAt (Q rows base 70)
      (leftLow (base+70) (cut (base+70))) 7=1 := by
    intro zero
    have p17 : p70=17 := by simpa only [zero,Nat.add_zero] using old.image69
    change (norm ((Q rows base 70).take 7) (leftLow (base+70) (cut (base+70)))).2=1
    rw [old.q70,p17]
    exact low70_seventeen _ (leftLow_le_one _ _)
  exact ⟨n68,r69,e70,e71,I68,J69,J70,J71,{
    prior := old
    source := source
    nvalue := rfl
    rvalue := rfl
    e70value := rfl
    e71value := rfl
    bounds := ⟨ext68.2,ext69.2,ext70.2,ext71.2⟩
    I68cut := I68cut
    J69cut := J69cut
    J70cut := J70cut
    J71cut := J71cut
    low69seven := low69
    low70seventeen := low70
    q68 := q68
    q69 := q69
    q70 := q70
    q71 := q71
    forward68 := out68
    forward69 := out69
    forward70 := out70
    forward71 := out71
    link68 := link68
    link69 := link69
    link70 := link70
    link71 := gate71
    image68 := image68next
    image69 := image69next
    image70_low := image70next
    lower69 := lower
    high69one := one
    selected := selected }⟩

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
  prior : Terminal72EighteenSeventhExcluded.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : (Q rows base 69).getD 6 0=8 → ∃ p70 p71 s67 e68 n68 r69 e70 e71 : Nat,
    ∃ K69 K70 K71 J67 J68 I68 J69 J70 J71 : Fin 2,
      ColumnProfile width rows base p72 K68 p70 p71 s67 e68 n68 r69 e70 e71
        K69 K70 K71 J67 J68 I68 J69 J70 J71
  eight_width_nine : (Q rows base 69).getD 6 0=8 → 9≤width
  eight_high69_one : (Q rows base 69).getD 6 0=8 → H rows base 69 7=1
  eight_high71_zero : (Q rows base 69).getD 6 0=8 → H rows base 71 7=0
  eight_source72 : (Q rows base 69).getD 6 0=8 → p72=17
  eight_forward_values : (Q rows base 69).getD 6 0=8 →
    (Q rows base 70).getD 6 0=18 ∧ (Q rows base 71).getD 6 0=8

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
    (old : Terminal72EighteenSeventhExcluded.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have refined := old.prior.prior
  have root := refined.prior
  have oldNext := root.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight
  have q67seven : (Q rows base 67).take 7=[11,8,10,9,15,8,10] := by
    simpa only [refined.seventh67_ten] using root.prior.columns.q67
  have q68seven : (Q rows base 68).take 7=[3,18,1,0,11,18,0] := by
    simpa only [refined.seventh68_zero] using root.prior.columns.q68
  have old67 : H rows base 67 7=0 :=
    root.prior.columns.acut.symm.trans refined.seventh67_cut_zero
  have columns : (Q rows base 69).getD 6 0=8 → ∃ p70 p71 s67 e68 n68 r69 e70 e71 : Nat,
    ∃ K69 K70 K71 J67 J68 I68 J69 J70 J71 : Fin 2,
      ColumnProfile width rows base p72 K68 p70 p71 s67 e68 n68 r69 e70 e71
        K69 K70 K71 J67 J68 I68 J69 J70 J71 := by
    intro eight
    obtain ⟨p70,p71,K69,K70,K71,late⟩ := old.eight_columns eight
    obtain ⟨s67,e68,J67,J68,source⟩ := profile_source_columns width rows hc base hb hw8
      K68 root.prior.columns.bcut old67 q67seven q68seven eight
    obtain ⟨n68,r69,e70,e71,I68,J69,J70,J71,col⟩ := profile_columns width rows hc base hb
      p72 K68 p70 p71 s67 e68 K69 K70 K71 J67 J68 late source
    exact ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩
  have width9 : (Q rows base 69).getD 6 0=8 → 9≤width := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩ := columns eight
    exact col.source.width_nine
  have high69 : (Q rows base 69).getD 6 0=8 → H rows base 69 7=1 := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩ := columns eight
    exact col.prior.K69cut.symm.trans col.high69one
  have target72 : (Q rows base 69).getD 6 0=8 → p72=17 := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩ := columns eight
    exact col.selected.2.2
  have forward_values : (Q rows base 69).getD 6 0=8 →
      (Q rows base 70).getD 6 0=18 ∧ (Q rows base 71).getD 6 0=8 := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩ := columns eight
    exact ⟨col.prior.p70value.symm.trans col.selected.1,
      col.prior.p71value.symm.trans col.selected.2.1⟩
  exact ⟨old,columns,width9,high69,old.eight_high71_zero,target72,forward_values⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_high_profile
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
    Terminal72EighteenSeventhExcluded.caps_phase57_five_seventeen_four69two_seventh72_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_high_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (eight : (Q rows base 69).getD 6 0=8) :
    9≤width ∧ H rows base 69 7=1 ∧ H rows base 71 7=0 ∧
      (Q rows base 70).getD 6 0=18 ∧ (Q rows base 71).getD 6 0=8 ∧
      (Q rows base 72).getD 6 0=17 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_eight_high_profile width rows hc base hb hfive hseventeen hfifth hone htwo
  have pvalue := profile.prior.prior.prior.prior.prior.prior.columns.pvalue
  have target72 : (Q rows base 72).getD 6 0=17 :=
    pvalue.symm.trans (profile.eight_source72 eight)
  have forward_values := profile.eight_forward_values eight
  exact ⟨profile.eight_width_nine eight,profile.eight_high69_one eight,
    profile.eight_high71_zero eight,forward_values.1,forward_values.2,target72⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_seventh72_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (eight : (Q rows base 69).getD 6 0=8) :
    (Q rows base 72).getD 6 0≠15 := by
  have values := caps_phase57_five_seventeen_four69two_seventh69_eight_high_values
    width rows hc base hb hfive hseventeen hfifth hone htwo eight
  have value : (Q rows base 72).getD 6 0=17 := values.2.2.2.2.2
  intro fifteen
  omega

#print axioms profile_source_columns
#print axioms profile_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_high_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_high_values
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_seventh72_fifteen_excluded
end W20ScalarT240.Terminal69EightSeventhHighCut
