import P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedAlgebra
import P196.W20ScalarT240.Terminal69FiveSixSeventhRemainingActual

namespace W20ScalarT240.Terminal69FiveSeventhColumnRefined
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
  image68 : 5=seventh69 e68 J68.val
  selected : (s67=2 ∧ J67.val=0 ∧ e68=5 ∧ K68.val=0) ∨
    (s67=6 ∧ J67.val=1 ∧ e68=14 ∧ K68.val=1)

theorem profile_source_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (K68 : Fin 2) (old68 : K68.val=H rows base 68 7)
    (old67 : H rows base 67 7=0)
    (q67seven : (Q rows base 67).take 7=[11,8,10,9,15,8,10])
    (q68seven : (Q rows base 68).take 7=[3,18,1,0,11,18,0])
    (five : (Q rows base 69).getD 6 0=5) :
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
    exact (image_value _ _ 8 7 (by decide) out).trans (Terminal69EightSeventhHighCut.image67 s67 J67.val)
  have image68next : 5=seventh69 e68 J68.val := by
    have out := out68
    rw [q68] at out
    exact five.symm.trans ((image_value _ _ 7 6 (by decide) out).trans
      (Terminal69EightSeventhHighCut.image68 e68 J68.val ext68.2 (Nat.le_of_lt_succ J68.isLt)))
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
  have svalues : s67=2 ∨ s67=6 := selected.elim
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
    exact Terminal69EightSeventhHighCut.low67_seven _ (leftLow_le_one _ _)
  have low68 : lowCarryAt (Q rows base 68)
      (leftLow (base+68) (cut (base+68))) 7=0 := by
    change (norm ((Q rows base 68).take 7) (leftLow (base+68) (cut (base+68)))).2=0
    rw [q68seven]
    exact Terminal69EightSeventhHighCut.low68_seven _ (leftLow_le_one _ _)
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


structure EarlyColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (K68 : Fin 2) (s67 e68 n68 r69 e70 e71 w72e : Nat)
    (J67 J68 I68 J69 J70 J71 : Fin 2) : Prop where
  source : SourceProfile width rows base K68 s67 e68 J67 J68
  nvalue : n68=(Q rows base 68).getD 8 0
  rvalue : r69=(Q rows base 69).getD 7 0
  e70value : e70=(Q rows base 70).getD 7 0
  e71value : e71=(Q rows base 71).getD 7 0
  w72value : w72e=(Q rows base 72).getD 7 0
  bounds : n68≤18 ∧ r69≤18 ∧ e70≤18 ∧ e71≤18 ∧ w72e≤18
  I68cut : I68.val=H rows base 68 9
  J69cut : J69.val=H rows base 69 8
  J70cut : J70.val=H rows base 70 8
  J71cut : J71.val=H rows base 71 8
  q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,e68,n68]
  q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,5,r69]
  q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,12,e70]
  q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,2,e71]
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,6,w72e]
  forward68 : (Q rows base 69).take 8=
    (step 68 ((Q rows base 68).take 9) I68.val).take 8
  forward69 : (Q rows base 70).take 8=
    (step 69 ((Q rows base 69).take 8) J69.val).take 8
  forward70 : (Q rows base 71).take 8=
    (step 70 ((Q rows base 70).take 8) J70.val).take 8
  forward71 : (Q rows base 72).take 8=
    (step 71 ((Q rows base 71).take 8) J71.val).take 8
  link68 : J68.val=(n68+I68.val)/10
  gate69 : (r69+J69.val)/10=1
  gate71 : (e71+J71.val)/10=1
  image68 : r69=eighth69 e68 n68 I68.val
  image69 : e70=eighth70 r69 J69.val
  image70 : e71=eighth71 e70 J70.val
  image71 : w72e=eighth72 e71 J71.val
  upper69 : r69≤15
  selected : RawEarlyPort r69 J69.val e70 e71 J71.val w72e

theorem profile_early_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (K68 : Fin 2) (s67 e68 : Nat) (J67 J68 : Fin 2)
    (source : SourceProfile width rows base K68 s67 e68 J67 J68)
    (q69seven : (Q rows base 69).take 7=[12,10,1,2,11,9,5])
    (q70seven : (Q rows base 70).take 7=[5,1,3,5,2,9,12])
    (q71seven : (Q rows base 71).take 7=[13,6,4,8,7,12,2])
    (q72seven : (Q rows base 72).take 7=[7,13,8,16,15,4,6])
    (high69 : H rows base 69 7=1) (high71 : H rows base 71 7=1) :
    ∃ n68 r69 e70 e71 w72e : Nat, ∃ I68 J69 J70 J71 : Fin 2,
      EarlyColumnProfile width rows base K68 s67 e68 n68 r69 e70 e71 w72e
        J67 J68 I68 J69 J70 J71 := by
  have hw8 : 8≤width := source.width_eight
  have hw9 : 9≤width := source.width_nine
  let n68 := (Q rows base 68).getD 8 0
  let r69 := (Q rows base 69).getD 7 0
  let e70 := (Q rows base 70).getD 7 0
  let e71 := (Q rows base 71).getD 7 0
  let w72e := (Q rows base 72).getD 7 0
  have ext68 := actual_extend width rows hc base hb 68 8 (by decide) hw9
    [3,18,1,0,11,18,0,e68] source.q68
  have ext69 := actual_extend width rows hc base hb 69 7 (by decide) hw8
    [12,10,1,2,11,9,5] q69seven
  have ext70 := actual_extend width rows hc base hb 70 7 (by decide) hw8
    [5,1,3,5,2,9,12] q70seven
  have ext71 := actual_extend width rows hc base hb 71 7 (by decide) hw8
    [13,6,4,8,7,12,2] q71seven
  have ext72 := actual_extend width rows hc base hb 72 7 (by decide) hw8
    [7,13,8,16,15,4,6] q72seven
  have q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,e68,n68] := ext68.1
  have q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,5,r69] := ext69.1
  have q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,12,e70] := ext70.1
  have q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,2,e71] := ext71.1
  have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,6,w72e] := ext72.1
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
    exact (image_value _ _ 8 7 (by decide) out).trans
      (Terminal69EightSeventhHighCut.image68_ninth e68 n68 I68.val)
  have image69next : e70=eighth70 r69 J69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image69_eighth r69 J69.val)
  have image70next : e71=eighth71 e70 J70.val := by
    have out := out70
    rw [q70] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image70_eighth e70 J70.val)
  have image71next : w72e=eighth72 e71 J71.val := by
    have out := out71
    rw [q71] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image71_eighth e71 J71.val)
  have link68 := actual_link width rows hc base hb 68 8 (by decide) hw9
  change H rows base 68 8=(n68+H rows base 68 9)/10 at link68
  rw [←source.J68cut,←I68cut] at link68
  have link69 := actual_link width rows hc base hb 69 7 (by decide) hw8
  change H rows base 69 7=(r69+H rows base 69 8)/10 at link69
  rw [←J69cut] at link69
  have gate69 : (r69+J69.val)/10=1 := link69.symm.trans high69
  have link71 := actual_link width rows hc base hb 71 7 (by decide) hw8
  change H rows base 71 7=(e71+H rows base 71 8)/10 at link71
  rw [←J71cut] at link71
  have gate71 : (e71+J71.val)/10=1 := link71.symm.trans high71
  have evalues : e68=5 ∨ e68=14 := source.selected.elim
    (fun h => Or.inl h.2.2.1) (fun h => Or.inr h.2.2.1)
  have rbound : r69≤15 := by
    rw [image68next]
    exact upper69 e68 n68 I68.val evalues ext68.2 (Nat.le_of_lt_succ I68.isLt)
  have selected := raw_early r69 J69.val e70 J70.val e71 J71.val w72e
    rbound (Nat.le_of_lt_succ J69.isLt) (Nat.le_of_lt_succ J70.isLt)
    (Nat.le_of_lt_succ J71.isLt) gate69 image69next image70next image71next gate71
  exact ⟨n68,r69,e70,e71,w72e,I68,J69,J70,J71,{
    source := source
    nvalue := rfl
    rvalue := rfl
    e70value := rfl
    e71value := rfl
    w72value := rfl
    bounds := ⟨ext68.2,ext69.2,ext70.2,ext71.2,ext72.2⟩
    I68cut := I68cut
    J69cut := J69cut
    J70cut := J70cut
    J71cut := J71cut
    q68 := q68
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    forward68 := out68
    forward69 := out69
    forward70 := out70
    forward71 := out71
    link68 := link68
    gate69 := gate69
    gate71 := gate71
    image68 := image68next
    image69 := image69next
    image70 := image70next
    image71 := image71next
    upper69 := rbound
    selected := selected }⟩


structure LateColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (w72e t73 p74 z75 : Nat) (J72 J73 J74 J75 : Fin 2) : Prop where
  prior : Terminal72FourSeventhPreimage.ColumnProfile width rows base
    n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72
  width_eight : 8≤width
  source72_six : p72=6
  source73_ten : n73=10
  source74_values : u74s=1 ∨ u74s=2
  incoming : Terminal73TenSixthIncoming.IncomingPort 10 u74s v75s n76 v77
    A73.val V75.val A76.val
  w72value : w72e=(Q rows base 72).getD 7 0
  t73value : t73=(Q rows base 73).getD 6 0
  p74value : p74=(Q rows base 74).getD 6 0
  z75value : z75=(Q rows base 75).getD 6 0
  bounds : w72e≤18 ∧ t73≤18 ∧ p74≤18 ∧ z75≤18
  J72cut : J72.val=H rows base 72 8
  J73cut : J73.val=H rows base 73 7
  J74cut : J74.val=H rows base 74 7
  J75cut : J75.val=H rows base 75 7
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,6,w72e]
  q73 : (Q rows base 73).take 7=[11,12,15,13,10,10,t73]
  q74 : (Q rows base 74).take 7=[4,6,12,8,2,u74s,p74]
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,v75s,z75]
  forward72 : (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7
  forward73 : (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7
  forward74 : (Q rows base 75).take 7=
    (step 74 ((Q rows base 74).take 7) J74.val).take 7
  forward75 : (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) J75.val).take 7
  link72 : C72.val=(w72e+J72.val)/10
  link73 : A73.val=(t73+J73.val)/10
  link74 : U74.val=(p74+J74.val)/10
  link75 : V75.val=(z75+J75.val)/10
  image72 : t73=seventh73 w72e J72.val
  image73 : p74=seventh74 t73 J73.val
  image74 : z75=seventh75 u74s p74 J74.val

theorem profile_late_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72)
    (six : p72=6) :
    ∃ w72e t73 p74 z75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
      LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72 w72e t73 p74 z75 J72 J73 J74 J75 := by
  have hw7 : 7≤width := by omega
  have ten : n73=10 := by
    have im := old.image
    have bitBound : C72.val≤1 := Nat.le_of_lt_succ C72.isLt
    rw [six] at im
    unfold Terminal72FourSeventhPreimage.sixth73 at im
    omega
  have incoming : Terminal73TenSixthIncoming.IncomingPort 10 u74s v75s n76 v77
      A73.val V75.val A76.val := by
    simpa only [ten] using old.prior.selected
  have uvalues : u74s=1 ∨ u74s=2 := by
    have port := incoming
    unfold Terminal73TenSixthIncoming.IncomingPort at port
    omega
  have q72seven : (Q rows base 72).take 7=[7,13,8,16,15,4,6] := by
    simpa only [six] using old.q72
  have q73six : (Q rows base 73).take 6=[11,12,15,13,10,10] := by
    simpa only [ten] using old.prior.q73
  let w72e := (Q rows base 72).getD 7 0
  let t73 := (Q rows base 73).getD 6 0
  let p74 := (Q rows base 74).getD 6 0
  let z75 := (Q rows base 75).getD 6 0
  have ext72 := actual_extend width rows hc base hb 72 7 (by decide) hw8
    [7,13,8,16,15,4,6] q72seven
  have ext73 := actual_extend width rows hc base hb 73 6 (by decide) hw7
    [11,12,15,13,10,10] q73six
  have ext74 := actual_extend width rows hc base hb 74 6 (by decide) hw7
    [4,6,12,8,2,u74s] old.prior.q74
  have ext75 := actual_extend width rows hc base hb 75 6 (by decide) hw7
    [10,10,9,11,10,v75s] old.prior.q75
  have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,6,w72e] := ext72.1
  have q73 : (Q rows base 73).take 7=[11,12,15,13,10,10,t73] := ext73.1
  have q74 : (Q rows base 74).take 7=[4,6,12,8,2,u74s,p74] := ext74.1
  have q75 : (Q rows base 75).take 7=[10,10,9,11,10,v75s,z75] := ext75.1
  obtain ⟨J72,J72cut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  obtain ⟨J73,J73cut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨J74,J74cut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨J75,J75cut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)

  change J72.val=H rows base 72 8 at J72cut
  change J73.val=H rows base 73 7 at J73cut
  change J74.val=H rows base 74 7 at J74cut
  change J75.val=H rows base 75 7 at J75cut
  change (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7 at out72
  change (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7 at out73
  change (Q rows base 75).take 7=
    (step 74 ((Q rows base 74).take 7) J74.val).take 7 at out74
  change (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) J75.val).take 7 at out75
  have image72next : t73=seventh73 w72e J72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image72_seventh w72e J72.val ext72.2 (Nat.le_of_lt_succ J72.isLt))
  have image73next : p74=seventh74 t73 J73.val := by
    have out := out73
    rw [q73] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image73_seventh t73 J73.val)
  have image74next : z75=seventh75 u74s p74 J74.val := by
    have out := out74
    rw [q74] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image74_seventh u74s p74 J74.val uvalues)
  have link72 := actual_link width rows hc base hb 72 7 (by decide) hw8
  change H rows base 72 7=(w72e+H rows base 72 8)/10 at link72
  rw [←old.new_cut,←J72cut] at link72
  have link73 := actual_link width rows hc base hb 73 6 (by decide) hw7
  change H rows base 73 6=(t73+H rows base 73 7)/10 at link73
  rw [←old.prior.acut,←J73cut] at link73
  have link74 := actual_link width rows hc base hb 74 6 (by decide) hw7
  change H rows base 74 6=(p74+H rows base 74 7)/10 at link74
  rw [←old.prior.bcut,←J74cut] at link74
  have link75 := actual_link width rows hc base hb 75 6 (by decide) hw7
  change H rows base 75 6=(z75+H rows base 75 7)/10 at link75
  rw [←old.prior.ccut,←J75cut] at link75
  exact ⟨w72e,t73,p74,z75,J72,J73,J74,J75,{
    prior := old
    width_eight := hw8
    source72_six := six
    source73_ten := ten
    source74_values := uvalues
    incoming := incoming
    w72value := rfl
    t73value := rfl
    p74value := rfl
    z75value := rfl
    bounds := ⟨ext72.2,ext73.2,ext74.2,ext75.2⟩
    J72cut := J72cut
    J73cut := J73cut
    J74cut := J74cut
    J75cut := J75cut
    q72 := q72
    q73 := q73
    q74 := q74
    q75 := q75
    forward72 := out72
    forward73 := out73
    forward74 := out74
    forward75 := out75
    link72 := link72
    link73 := link73
    link74 := link74
    link75 := link75
    image72 := image72next
    image73 := image73next
    image74 := image74next }⟩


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
  prior : Terminal69FiveSixSeventhRemaining.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  early_columns : (Q rows base 69).getD 6 0=5 →
    ∃ s67 e68 n68 r69 e70 e71 w72e : Nat, ∃ J67 J68 I68 J69 J70 J71 : Fin 2,
      EarlyColumnProfile width rows base K68 s67 e68 n68 r69 e70 e71 w72e
        J67 J68 I68 J69 J70 J71
  late_columns : (Q rows base 69).getD 6 0=5 →
    ∃ w72e t73 p74 z75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
      LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72 w72e t73 p74 z75 J72 J73 J74 J75
  five_width_nine : (Q rows base 69).getD 6 0=5 → 9≤width
  five_early_port : (Q rows base 69).getD 6 0=5 →
    EarlyPort ((Q rows base 69).getD 7 0) (H rows base 69 8)
      ((Q rows base 70).getD 7 0) ((Q rows base 71).getD 7 0)
      (H rows base 71 8) ((Q rows base 72).getD 7 0)
  five_eighth_values : (Q rows base 69).getD 6 0=5 →
    ((Q rows base 69).getD 7 0=13 ∨ (Q rows base 69).getD 7 0=14) ∧
      H rows base 69 8=0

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
    (p67 p68 : Nat) (K67 K68 : Fin 2)
    (p65 p66 : Nat) (K65 K66 : Fin 2) 
    (old : Terminal69FiveSixSeventhRemaining.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have no9 := old.prior.prior.prior
  have refined := no9.prior.prior
  have root := refined.prior
  have incoming72 := root.prior.prior.columns
  have oldNext := root.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight
  have q67seven : (Q rows base 67).take 7=[11,8,10,9,15,8,10] := by
    simpa only [refined.seventh67_ten] using root.prior.columns.q67
  have q68seven : (Q rows base 68).take 7=[3,18,1,0,11,18,0] := by
    simpa only [refined.seventh68_zero] using root.prior.columns.q68
  have old67 : H rows base 67 7=0 :=
    root.prior.columns.acut.symm.trans refined.seventh67_cut_zero
  have five_data : (Q rows base 69).getD 6 0=5 →
      H rows base 69 7=1 ∧ (Q rows base 70).getD 6 0=12 ∧
      (Q rows base 71).getD 6 0=2 ∧ H rows base 71 7=1 ∧ p72=6 := by
    intro five
    rcases old.selected with first | second
    · exact ⟨first.2.1,first.2.2.1,first.2.2.2.1,first.2.2.2.2.1,
        no9.p72value.trans first.2.2.2.2.2⟩
    · have bad : (5 : Nat)=6 := five.symm.trans second.1
      omega
  have early_columns : (Q rows base 69).getD 6 0=5 →
      ∃ s67 e68 n68 r69 e70 e71 w72e : Nat, ∃ J67 J68 I68 J69 J70 J71 : Fin 2,
        EarlyColumnProfile width rows base K68 s67 e68 n68 r69 e70 e71 w72e
          J67 J68 I68 J69 J70 J71 := by
    intro five
    have data := five_data five
    obtain ⟨p69,p70,p71,K69,K70,K71,oldcols⟩ := old.columns
    have p69five : p69=5 := oldcols.pvalue.trans five
    have p70twelve : p70=12 := oldcols.uvalue.trans data.2.1
    have p71two : p71=2 := oldcols.vvalue.trans data.2.2.1
    have q69seven : (Q rows base 69).take 7=[12,10,1,2,11,9,5] := by
      simpa only [p69five] using oldcols.q69
    have q70seven : (Q rows base 70).take 7=[5,1,3,5,2,9,12] := by
      simpa only [p70twelve] using oldcols.q70
    have q71seven : (Q rows base 71).take 7=[13,6,4,8,7,12,2] := by
      simpa only [p71two] using oldcols.q71
    have q72seven : (Q rows base 72).take 7=[7,13,8,16,15,4,6] := by
      simpa only [data.2.2.2.2] using incoming72.q72
    obtain ⟨s67,e68,J67,J68,source⟩ := profile_source_columns
      width rows hc base hb hw8 K68 root.prior.columns.bcut old67 q67seven q68seven five
    obtain ⟨n68,r69,e70,e71,w72e,I68,J69,J70,J71,early⟩ := profile_early_columns
      width rows hc base hb K68 s67 e68 J67 J68 source
      q69seven q70seven q71seven q72seven data.1 data.2.2.2.1
    exact ⟨s67,e68,n68,r69,e70,e71,w72e,J67,J68,I68,J69,J70,J71,early⟩
  have late_columns : (Q rows base 69).getD 6 0=5 →
      ∃ w72e t73 p74 z75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
        LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
          A73 U74 V75 A76 B77 C78 D79 D72 C72 w72e t73 p74 z75 J72 J73 J74 J75 := by
    intro five
    exact profile_late_columns width rows hc base hb hw8
      n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72
      incoming72 (five_data five).2.2.2.2
  have port : (Q rows base 69).getD 6 0=5 →
      EarlyPort ((Q rows base 69).getD 7 0) (H rows base 69 8)
        ((Q rows base 70).getD 7 0) ((Q rows base 71).getD 7 0)
        (H rows base 71 8) ((Q rows base 72).getD 7 0) := by
    intro five
    obtain ⟨s67,e68,n68,r69,e70,e71,w72e,J67,J68,I68,J69,J70,J71,early⟩ := early_columns five
    obtain ⟨late72,t73,p74,z75,J72,J73,J74,J75,late⟩ := late_columns five
    have same72 : late72=w72e := late.w72value.trans early.w72value.symm
    have im72 : t73=seventh73 w72e J72.val := by
      simpa only [same72] using late.image72
    have selected := late_refined r69 J69.val e70 e71 J71.val w72e
      J72.val t73 J73.val p74 J74.val z75 J75.val
      u74s v75s n76 v77 A73.val V75.val A76.val
      (Nat.le_of_lt_succ J71.isLt) (Nat.le_of_lt_succ J72.isLt)
      (Nat.le_of_lt_succ J73.isLt) (Nat.le_of_lt_succ J74.isLt)
      (Nat.le_of_lt_succ J75.isLt) early.selected
      im72 late.image73 late.image74 late.link73 late.link75 late.incoming
    simpa only [early.rvalue,early.J69cut,early.e70value,early.e71value,
      early.J71cut,early.w72value] using selected
  have width9 : (Q rows base 69).getD 6 0=5 → 9≤width := by
    intro five
    obtain ⟨s67,e68,n68,r69,e70,e71,w72e,J67,J68,I68,J69,J70,J71,early⟩ := early_columns five
    exact early.source.width_nine
  have values : (Q rows base 69).getD 6 0=5 →
      ((Q rows base 69).getD 7 0=13 ∨ (Q rows base 69).getD 7 0=14) ∧
        H rows base 69 8=0 := by
    intro five
    exact source_values _ _ _ _ _ _ (port five)
  exact {
    prior := old
    early_columns := early_columns
    late_columns := late_columns
    five_width_nine := width9
    five_early_port := port
    five_eighth_values := values }


theorem caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile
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
    Terminal69FiveSixSeventhRemaining.caps_phase57_five_seventeen_four69two_seventh69_five_six_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_eighth_port
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=5 →
      EarlyPort ((Q rows base 69).getD 7 0) (H rows base 69 8)
        ((Q rows base 70).getD 7 0) ((Q rows base 71).getD 7 0)
        (H rows base 71 8) ((Q rows base 72).getD 7 0) := by
  intro five
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.five_early_port five

theorem caps_phase57_five_seventeen_four69two_seventh69_five_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=5 →
      9≤width ∧ ((Q rows base 69).getD 7 0=13 ∨ (Q rows base 69).getD 7 0=14) ∧
        H rows base 69 8=0 := by
  intro five
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have selected := profile.five_eighth_values five
  exact ⟨profile.five_width_nine five,selected.1,selected.2⟩

#print axioms image_value
#print axioms profile_source_columns
#print axioms profile_early_columns
#print axioms profile_late_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_eighth_port
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_eighth_values
end W20ScalarT240.Terminal69FiveSeventhColumnRefined
