import P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedAlgebra
import P196.W20ScalarT240.Terminal72NineSeventhExcludedActual

namespace W20ScalarT240.Terminal69SixSeventhColumnRefined
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
open Terminal69EightSeventhSeventeenFuture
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
  image68 : 6=seventh69 e68 J68.val
  selected : (s67=2 ∧ J67.val=1 ∧ e68=6 ∧ K68.val=0) ∨
    (s67=7 ∧ J67.val=0 ∧ e68=15 ∧ K68.val=1)

theorem profile_source_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (K68 : Fin 2) (old68 : K68.val=H rows base 68 7)
    (old67 : H rows base 67 7=0)
    (q67seven : (Q rows base 67).take 7=[11,8,10,9,15,8,10])
    (q68seven : (Q rows base 68).take 7=[3,18,1,0,11,18,0])
    (six : (Q rows base 69).getD 6 0=6) :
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
  have image68next : 6=seventh69 e68 J68.val := by
    have out := out68
    rw [q68] at out
    exact six.symm.trans ((image_value _ _ 7 6 (by decide) out).trans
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
  have svalues : s67=2 ∨ s67=7 := selected.elim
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

structure EarlyColumnProfile (width : Nat) (rows : List (List Nat))
    (base p72 n73 u74s v75s n76 v77 : Nat)
    (K68 : Fin 2) (p70 p71 s67 e68 n68 r69 e70 e71 : Nat)
    (A73 V75 K69 K70 K71 J67 J68 I68 J69 J70 J71 : Fin 2) : Prop where
  prior : Terminal72NineSeventhExcluded.SixColumnProfile width rows base
    p70 p71 p72 n73 u74s v75s n76 v77 A73 V75 K69 K70 K71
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
  q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,e68,n68]
  q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,r69]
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
  link69 : (r69+J69.val)/10=0
  link70 : K70.val=(e70+J70.val)/10
  link71 : (e71+J71.val)/10=1
  image68 : r69=eighth69 e68 n68 I68.val
  image69 : e70=eighth70 r69 J69.val
  image70 : e71=eighth71 e70 J70.val
  sharp_bounds : 7≤r69 ∧ r69≤9 ∧ 9≤e71 ∧ e71≤13
  high70one : K70.val=1
  selected : EarlyPort r69 e70 e71 J69.val

theorem profile_early_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p72 n73 u74s v75s n76 v77 : Nat) (K68 : Fin 2)
    (p70 p71 s67 e68 : Nat) (A73 V75 K69 K70 K71 J67 J68 : Fin 2)
    (old : Terminal72NineSeventhExcluded.SixColumnProfile width rows base
      p70 p71 p72 n73 u74s v75s n76 v77 A73 V75 K69 K70 K71)
    (source : SourceProfile width rows base K68 s67 e68 J67 J68) :
    ∃ n68 r69 e70 e71 : Nat, ∃ I68 J69 J70 J71 : Fin 2,
      EarlyColumnProfile width rows base p72 n73 u74s v75s n76 v77
        K68 p70 p71 s67 e68 n68 r69 e70 e71
        A73 V75 K69 K70 K71 J67 J68 I68 J69 J70 J71 := by
  have hw8 : 8≤width := source.width_eight
  have hw9 : 9≤width := source.width_nine
  let n68 := (Q rows base 68).getD 8 0
  let r69 := (Q rows base 69).getD 7 0
  let e70 := (Q rows base 70).getD 7 0
  let e71 := (Q rows base 71).getD 7 0
  have ext68 := actual_extend width rows hc base hb 68 8 (by decide) hw9
    [3,18,1,0,11,18,0,e68] source.q68
  have ext69 := actual_extend width rows hc base hb 69 7 (by decide) hw8
    [12,10,1,2,11,9,6] old.q69
  have ext70 := actual_extend width rows hc base hb 70 7 (by decide) hw8
    [5,1,3,5,2,9,p70] old.q70
  have ext71 := actual_extend width rows hc base hb 71 7 (by decide) hw8
    [13,6,4,8,7,12,p71] old.q71
  have q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,e68,n68] := ext68.1
  have q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,r69] := ext69.1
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
    exact (image_value _ _ 8 7 (by decide) out).trans
      (Terminal69EightSeventhHighCut.image68_ninth e68 n68 I68.val)
  have image69next : e70=eighth70 r69 J69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image69_eighth r69 J69.val)
  have image70next : e71=eighth71 e70 J70.val := by
    have out := out70
    rw [q70,old.following_port.1] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image70_eighth e70 J70.val)
  have link68 := actual_link width rows hc base hb 68 8 (by decide) hw9
  change H rows base 68 8=(n68+H rows base 68 9)/10 at link68
  rw [←source.J68cut,←I68cut] at link68
  have link69 := actual_link width rows hc base hb 69 7 (by decide) hw8
  change H rows base 69 7=(r69+H rows base 69 8)/10 at link69
  rw [←old.K69cut,←J69cut] at link69
  have gate69 : (r69+J69.val)/10=0 := link69.symm.trans old.predecessor_port.1
  have link70 := actual_link width rows hc base hb 70 7 (by decide) hw8
  change H rows base 70 7=(e70+H rows base 70 8)/10 at link70
  rw [←old.K70cut,←J70cut] at link70
  have link71 := actual_link width rows hc base hb 71 7 (by decide) hw8
  change H rows base 71 7=(e71+H rows base 71 8)/10 at link71
  rw [←old.K71cut,←J71cut] at link71
  have gate71 : (e71+J71.val)/10=1 := link71.symm.trans old.predecessor_port.2.1
  have evalues : e68=6 ∨ e68=15 := source.selected.elim
    (fun h => Or.inl h.2.2.1) (fun h => Or.inr h.2.2.1)
  have lower : 5≤r69 := by
    rw [image68next]
    exact lower69 e68 n68 I68.val evalues ext68.2 (Nat.le_of_lt_succ I68.isLt)
  have bounds := first_bounds r69 e70 e71 J69.val J70.val J71.val
    (Nat.le_of_lt_succ J69.isLt) (Nat.le_of_lt_succ J70.isLt)
    (Nat.le_of_lt_succ J71.isLt) lower gate69 image69next image70next gate71
  have selected := first_ports r69 e70 e71 J69.val J70.val J71.val
    (Nat.le_of_lt_succ J69.isLt) (Nat.le_of_lt_succ J70.isLt)
    (Nat.le_of_lt_succ J71.isLt) lower gate69 image69next image70next gate71
  have one : K70.val=1 := link70.trans bounds.2.2.2.2.2.2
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
    q68 := q68
    q69 := q69
    q70 := q70
    q71 := q71
    forward68 := out68
    forward69 := out69
    forward70 := out70
    forward71 := out71
    link68 := link68
    link69 := gate69
    link70 := link70
    link71 := gate71
    image68 := image68next
    image69 := image69next
    image70 := image70next
    sharp_bounds := ⟨bounds.1,bounds.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2.1⟩
    high70one := one
    selected := selected }⟩

structure LateColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2) : Prop where
  prior : Terminal72FourSeventhPreimage.ColumnProfile width rows base
    n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72
  width_eight : 8≤width
  u70value : u70e=(Q rows base 70).getD 7 0
  v71value : v71e=(Q rows base 71).getD 7 0
  w72value : w72e=(Q rows base 72).getD 7 0
  t73value : t73=(Q rows base 73).getD 6 0
  u74value : u74=(Q rows base 74).getD 6 0
  v75value : v75=(Q rows base 75).getD 6 0
  z76value : z76=(Q rows base 76).getD 6 0
  r77value : r77=(Q rows base 77).getD 5 0
  bounds : u70e≤18 ∧ v71e≤18 ∧ w72e≤18 ∧ t73≤18 ∧
    u74≤18 ∧ v75≤18 ∧ z76≤18 ∧ r77≤18
  J70cut : J70.val=H rows base 70 8
  J71cut : J71.val=H rows base 71 8
  J72cut : J72.val=H rows base 72 8
  J73cut : J73.val=H rows base 73 7
  J74cut : J74.val=H rows base 74 7
  J75cut : J75.val=H rows base 75 7
  J76cut : J76.val=H rows base 76 7
  J77cut : J77.val=H rows base 77 6
  incoming : n73=12 ∧ A73.val=1 ∧ u74s=6 ∧ v75s=8 ∧
    n76=17+V75.val ∧ v77=9+V75.val
  q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,13,u70e]
  q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,3,v71e]
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,8,w72e]
  q73 : (Q rows base 73).take 7=[11,12,15,13,10,12,t73]
  q74 : (Q rows base 74).take 7=[4,6,12,8,2,6,u74]
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,8,v75]
  q76 : (Q rows base 76).take 7=[1,2,0,4,1,n76,z76]
  q77 : (Q rows base 77).take 6=[3,2,4,5,v77,r77]
  forward70 : (Q rows base 71).take 8=
    (step 70 ((Q rows base 70).take 8) J70.val).take 8
  forward71 : (Q rows base 72).take 8=
    (step 71 ((Q rows base 71).take 8) J71.val).take 8
  forward72 : (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7
  forward73 : (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7
  forward74 : (Q rows base 75).take 7=
    (step 74 ((Q rows base 74).take 7) J74.val).take 7
  forward75 : (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) J75.val).take 7
  forward76 : (Q rows base 77).take 6=
    (step 76 ((Q rows base 76).take 7) J76.val).take 6
  forward77 : (Q rows base 78).take 6=
    (step 77 ((Q rows base 77).take 6) J77.val).take 6
  link70 : H rows base 70 7=(u70e+J70.val)/10
  link71 : (v71e+J71.val)/10=1
  link72 : C72.val=(w72e+J72.val)/10
  link73 : A73.val=(t73+J73.val)/10
  link74 : U74.val=(u74+J74.val)/10
  link75 : V75.val=(v75+J75.val)/10
  link76 : A76.val=(z76+J76.val)/10
  link77 : B77.val=(r77+J77.val)/10
  image70 : v71e=eighth71 u70e J70.val
  image71 : w72e=eighth72 v71e J71.val
  image72 : t73=seventh73 w72e J72.val
  image73 : u74=seventh74 t73 J73.val
  image74 : v75=seventh75 u74 J74.val
  image75 : z76=seventh76 v75 J75.val
  image76_high : V75.val=1 → r77=sixth77 z76 J76.val
  late_forbidden : v75≠11 ∧ v75≠12 ∧ v75≠15 ∧ v75≠16
  twelve_requires_cut : v71e=12 → J71.val=1
  thirteen_requires_cut : v71e=13 → J71.val=0 → J73.val=1

theorem profile_late_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72)
    (eight : p72=8)
    (entry70 : (Q rows base 70).take 7=[5,1,3,5,2,9,13])
    (entry71 : (Q rows base 71).take 7=[13,6,4,8,7,12,3])
    (old71 : H rows base 71 7=1) :
    ∃ u70e v71e w72e t73 u74 v75 z76 r77 : Nat,
    ∃ J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2,
      LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 := by
  have hw7 : 7≤width := by omega
  have hw6 : 6≤width := by omega
  have incoming := Terminal72NineSeventhExcluded.incoming_eight_port n73 u74s v75s n76 v77
    A73.val V75.val A76.val C72.val (Nat.le_of_lt_succ C72.isLt)
    (by simpa only [eight] using old.image) old.selected
  have n12 : n73=12 := incoming.1
  have u6 : u74s=6 := incoming.2.2.1
  have v8 : v75s=8 := incoming.2.2.2.1
  have n76value : n76=17+V75.val := incoming.2.2.2.2.1
  have v77value : v77=9+V75.val := incoming.2.2.2.2.2
  have entry72 : (Q rows base 72).take 7=[7,13,8,16,15,4,8] := by
    simpa only [eight] using old.q72
  have entry73 : (Q rows base 73).take 6=[11,12,15,13,10,12] := by
    simpa only [n12] using old.prior.q73
  have entry74 : (Q rows base 74).take 6=[4,6,12,8,2,6] := by
    simpa only [u6] using old.prior.q74
  have entry75 : (Q rows base 75).take 6=[10,10,9,11,10,8] := by
    simpa only [v8] using old.prior.q75
  let u70e := (Q rows base 70).getD 7 0
  let v71e := (Q rows base 71).getD 7 0
  let w72e := (Q rows base 72).getD 7 0
  let t73 := (Q rows base 73).getD 6 0
  let u74 := (Q rows base 74).getD 6 0
  let v75 := (Q rows base 75).getD 6 0
  let z76 := (Q rows base 76).getD 6 0
  let r77 := (Q rows base 77).getD 5 0
  have ext70 := actual_extend width rows hc base hb 70 7 (by decide) hw8
    [5,1,3,5,2,9,13] entry70
  have ext71 := actual_extend width rows hc base hb 71 7 (by decide) hw8
    [13,6,4,8,7,12,3] entry71
  have ext72 := actual_extend width rows hc base hb 72 7 (by decide) hw8
    [7,13,8,16,15,4,8] entry72
  have ext73 := actual_extend width rows hc base hb 73 6 (by decide) hw7
    [11,12,15,13,10,12] entry73
  have ext74 := actual_extend width rows hc base hb 74 6 (by decide) hw7
    [4,6,12,8,2,6] entry74
  have ext75 := actual_extend width rows hc base hb 75 6 (by decide) hw7
    [10,10,9,11,10,8] entry75
  have ext76 := actual_extend width rows hc base hb 76 6 (by decide) hw7
    [1,2,0,4,1,n76] old.prior.prior.q76
  have ext77 := actual_extend width rows hc base hb 77 5 (by decide) hw6
    [3,2,4,5,v77] old.prior.prior.q77
  have q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,13,u70e] := ext70.1
  have q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,3,v71e] := ext71.1
  have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,8,w72e] := ext72.1
  have q73 : (Q rows base 73).take 7=[11,12,15,13,10,12,t73] := ext73.1
  have q74 : (Q rows base 74).take 7=[4,6,12,8,2,6,u74] := ext74.1
  have q75 : (Q rows base 75).take 7=[10,10,9,11,10,8,v75] := ext75.1
  have q76 : (Q rows base 76).take 7=[1,2,0,4,1,n76,z76] := ext76.1
  have q77 : (Q rows base 77).take 6=[3,2,4,5,v77,r77] := ext77.1
  obtain ⟨J70,J70cut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J71,J71cut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J72,J72cut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  obtain ⟨J73,J73cut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨J74,J74cut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨J75,J75cut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨J76,J76cut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  obtain ⟨J77,J77cut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  change J70.val=H rows base 70 8 at J70cut
  change (Q rows base 71).take 8=
    (step 70 ((Q rows base 70).take 8) J70.val).take 8 at out70
  change J71.val=H rows base 71 8 at J71cut
  change (Q rows base 72).take 8=
    (step 71 ((Q rows base 71).take 8) J71.val).take 8 at out71
  change J72.val=H rows base 72 8 at J72cut
  change (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7 at out72
  change J73.val=H rows base 73 7 at J73cut
  change (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7 at out73
  change J74.val=H rows base 74 7 at J74cut
  change (Q rows base 75).take 7=
    (step 74 ((Q rows base 74).take 7) J74.val).take 7 at out74
  change J75.val=H rows base 75 7 at J75cut
  change (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) J75.val).take 7 at out75
  change J76.val=H rows base 76 7 at J76cut
  change (Q rows base 77).take 6=
    (step 76 ((Q rows base 76).take 7) J76.val).take 6 at out76
  change J77.val=H rows base 77 6 at J77cut
  change (Q rows base 78).take 6=
    (step 77 ((Q rows base 77).take 6) J77.val).take 6 at out77
  have image70next : v71e=eighth71 u70e J70.val := by
    have out := out70
    rw [q70] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image70_eighth u70e J70.val)
  have image71next : w72e=eighth72 v71e J71.val := by
    have out := out71
    rw [q71] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image71_eighth v71e J71.val)
  have image72next : t73=seventh73 w72e J72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image72_seventh w72e J72.val ext72.2 (Nat.le_of_lt_succ J72.isLt))
  have image73next : u74=seventh74 t73 J73.val := by
    have out := out73
    rw [q73] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image73 t73 J73.val)
  have image74next : v75=seventh75 u74 J74.val := by
    have out := out74
    rw [q74] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image74 u74 J74.val)
  have image75next : z76=seventh76 v75 J75.val := by
    have out := out75
    rw [q75] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image75 v75 J75.val)
  have image76high : V75.val=1 → r77=sixth77 z76 J76.val := by
    intro one
    have n18 : n76=18 := by simpa only [one] using n76value
    have out := out76
    rw [q76,n18] at out
    exact (image_value _ _ 6 5 (by decide) out).trans (image76 z76 J76.val)
  have link71 := actual_link width rows hc base hb 71 7 (by decide) hw8
  change H rows base 71 7=(v71e+H rows base 71 8)/10 at link71
  rw [←J71cut] at link71
  have gate71 : (v71e+J71.val)/10=1 := link71.symm.trans old71
  have link72 := actual_link width rows hc base hb 72 7 (by decide) hw8
  change H rows base 72 7=(w72e+H rows base 72 8)/10 at link72
  rw [←old.new_cut,←J72cut] at link72
  have link73 := actual_link width rows hc base hb 73 6 (by decide) hw7
  change H rows base 73 6=(t73+H rows base 73 7)/10 at link73
  rw [←old.prior.acut,←J73cut] at link73
  have link74 := actual_link width rows hc base hb 74 6 (by decide) hw7
  change H rows base 74 6=(u74+H rows base 74 7)/10 at link74
  rw [←old.prior.bcut,←J74cut] at link74
  have link75 := actual_link width rows hc base hb 75 6 (by decide) hw7
  change H rows base 75 6=(v75+H rows base 75 7)/10 at link75
  rw [←old.prior.ccut,←J75cut] at link75
  have link76 := actual_link width rows hc base hb 76 6 (by decide) hw7
  change H rows base 76 6=(z76+H rows base 76 7)/10 at link76
  rw [←old.prior.prior.acut,←J76cut] at link76
  have link77 := actual_link width rows hc base hb 77 5 (by decide) hw6
  change H rows base 77 5=(r77+H rows base 77 6)/10 at link77
  rw [←old.prior.prior.bcut,←J77cut] at link77
  have B77zero : V75.val=1 → B77.val=0 := by
    intro one
    have ten : v77=10 := by simpa only [one] using v77value
    exact flow_ten_zero v77 v78 v79 z0 B77.val C78.val D79.val ten old.prior.prior.selected
  have forbid : (v75=11 ∨ v75=12 ∨ v75=15 ∨ v75=16) → False := by
    intro values
    have c1 : V75.val=1 := by
      rw [link75]
      have bound := J75.isLt
      rcases values with h | h | h | h <;> rw [h] <;> omega
    have gate77 : (r77+J77.val)/10=0 := link77.symm.trans (B77zero c1)
    rw [image76high c1,image75next] at gate77
    exact late_forbidden_values v75 J75.val J76.val J77.val
      (Nat.le_of_lt_succ J75.isLt) (Nat.le_of_lt_succ J76.isLt)
      (Nat.le_of_lt_succ J77.isLt) values gate77
  have forbidden : v75≠11 ∧ v75≠12 ∧ v75≠15 ∧ v75≠16 :=
    ⟨fun h => forbid (Or.inl h),
     fun h => forbid (Or.inr (Or.inl h)),
     fun h => forbid (Or.inr (Or.inr (Or.inl h))),
     fun h => forbid (Or.inr (Or.inr (Or.inr h)))⟩
  have twelve_cut : v71e=12 → J71.val=1 := by
    intro twelve
    by_cases one : J71.val=1
    · exact one
    · have bound := J71.isLt
      have zero : J71.val=0 := by omega
      have w4 : w72e=4 := by
        simpa only [twelve,zero,eighth72] using image71next
      have values : v75=11 ∨ v75=12 := by
        rw [image74next,image73next,image72next,w4]
        exact twelve_zero_future_values J72.val J73.val J74.val
          (Nat.le_of_lt_succ J72.isLt) (Nat.le_of_lt_succ J73.isLt)
          (Nat.le_of_lt_succ J74.isLt)
      exact False.elim (values.elim forbidden.1 forbidden.2.1)
  have thirteen_cut : v71e=13 → J71.val=0 → J73.val=1 := by
    intro thirteen zero71
    by_cases one : J73.val=1
    · exact one
    · have bound := J73.isLt
      have zero73 : J73.val=0 := by omega
      have w6 : w72e=6 := by
        simpa only [thirteen,zero71,eighth72] using image71next
      have values : v75=15 ∨ v75=16 := by
        rw [image74next,image73next,image72next,w6,zero73]
        exact thirteen_zero_zero_future_values J72.val J74.val
          (Nat.le_of_lt_succ J72.isLt) (Nat.le_of_lt_succ J74.isLt)
      exact False.elim (values.elim forbidden.2.2.1 forbidden.2.2.2)
  have link70 := actual_link width rows hc base hb 70 7 (by decide) hw8
  change H rows base 70 7=(u70e+H rows base 70 8)/10 at link70
  rw [←J70cut] at link70
  exact ⟨u70e,v71e,w72e,t73,u74,v75,z76,r77,J70,J71,J72,J73,J74,J75,J76,J77,{
    prior := old
    width_eight := hw8
    u70value := rfl
    v71value := rfl
    w72value := rfl
    t73value := rfl
    u74value := rfl
    v75value := rfl
    z76value := rfl
    r77value := rfl
    bounds := ⟨ext70.2,ext71.2,ext72.2,ext73.2,ext74.2,ext75.2,ext76.2,ext77.2⟩
    J70cut := J70cut
    J71cut := J71cut
    J72cut := J72cut
    J73cut := J73cut
    J74cut := J74cut
    J75cut := J75cut
    J76cut := J76cut
    J77cut := J77cut
    incoming := incoming
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    q74 := q74
    q75 := q75
    q76 := q76
    q77 := q77
    forward70 := out70
    forward71 := out71
    forward72 := out72
    forward73 := out73
    forward74 := out74
    forward75 := out75
    forward76 := out76
    forward77 := out77
    link70 := link70
    link71 := gate71
    link72 := link72
    link73 := link73
    link74 := link74
    link75 := link75
    link76 := link76
    link77 := link77
    image70 := image70next
    image71 := image71next
    image72 := image72next
    image73 := image73next
    image74 := image74next
    image75 := image75next
    image76_high := image76high
    late_forbidden := forbidden
    twelve_requires_cut := twelve_cut
    thirteen_requires_cut := thirteen_cut }⟩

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
  prior : Terminal72NineSeventhExcluded.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  early_columns : (Q rows base 69).getD 6 0=6 →
    ∃ p70 p71 s67 e68 n68 r69 e70 e71 : Nat,
    ∃ K69 K70 K71 J67 J68 I68 J69 J70 J71 : Fin 2,
      EarlyColumnProfile width rows base p72 n73 u74s v75s n76 v77
        K68 p70 p71 s67 e68 n68 r69 e70 e71
        A73 V75 K69 K70 K71 J67 J68 I68 J69 J70 J71
  late_columns : (Q rows base 69).getD 6 0=6 →
    ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
      LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        new70 new71 new72 new73 new74 new75 new76 new77
        j70 j71 j72 j73 j74 j75 j76 j77
  six_width_nine : (Q rows base 69).getD 6 0=6 → 9≤width
  six_high70_one : (Q rows base 69).getD 6 0=6 → H rows base 70 7=1
  six_early_port : (Q rows base 69).getD 6 0=6 →
    EarlyPort ((Q rows base 69).getD 7 0) ((Q rows base 70).getD 7 0)
      ((Q rows base 71).getD 7 0) (H rows base 69 8)
  six_late_forbidden : (Q rows base 69).getD 6 0=6 →
    (Q rows base 75).getD 6 0≠11 ∧ (Q rows base 75).getD 6 0≠12 ∧
      (Q rows base 75).getD 6 0≠15 ∧ (Q rows base 75).getD 6 0≠16
  six_twelve_cut : (Q rows base 69).getD 6 0=6 →
    (Q rows base 71).getD 7 0=12 → H rows base 71 8=1
  six_thirteen_cut : (Q rows base 69).getD 6 0=6 →
    (Q rows base 71).getD 7 0=13 → H rows base 71 8=0 → H rows base 73 7=1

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
    (old : Terminal72NineSeventhExcluded.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have refined := old.prior.prior
  have root := refined.prior
  have incoming := root.prior.prior.columns
  have oldNext := root.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight
  have q67seven : (Q rows base 67).take 7=[11,8,10,9,15,8,10] := by
    simpa only [refined.seventh67_ten] using root.prior.columns.q67
  have q68seven : (Q rows base 68).take 7=[3,18,1,0,11,18,0] := by
    simpa only [refined.seventh68_zero] using root.prior.columns.q68
  have old67 : H rows base 67 7=0 :=
    root.prior.columns.acut.symm.trans refined.seventh67_cut_zero
  have early_columns : (Q rows base 69).getD 6 0=6 →
    ∃ p70 p71 s67 e68 n68 r69 e70 e71 : Nat,
    ∃ K69 K70 K71 J67 J68 I68 J69 J70 J71 : Fin 2,
      EarlyColumnProfile width rows base p72 n73 u74s v75s n76 v77
        K68 p70 p71 s67 e68 n68 r69 e70 e71
        A73 V75 K69 K70 K71 J67 J68 I68 J69 J70 J71 := by
    intro six
    obtain ⟨p70,p71,K69,K70,K71,late⟩ := old.six_columns six
    obtain ⟨s67,e68,J67,J68,source⟩ := profile_source_columns width rows hc base hb hw8
      K68 root.prior.columns.bcut old67 q67seven q68seven six
    obtain ⟨n68,r69,e70,e71,I68,J69,J70,J71,col⟩ := profile_early_columns
      width rows hc base hb p72 n73 u74s v75s n76 v77
      K68 p70 p71 s67 e68 A73 V75 K69 K70 K71 J67 J68 late source
    exact ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩
  have late_columns : (Q rows base 69).getD 6 0=6 →
    ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
      LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        new70 new71 new72 new73 new74 new75 new76 new77
        j70 j71 j72 j73 j74 j75 j76 j77 := by
    intro six
    obtain ⟨p70,p71,K69,K70,K71,late⟩ := old.six_columns six
    have entry70 : (Q rows base 70).take 7=[5,1,3,5,2,9,13] := by
      simpa only [late.following_port.1] using late.q70
    have entry71 : (Q rows base 71).take 7=[13,6,4,8,7,12,3] := by
      simpa only [late.following_port.2.1] using late.q71
    have old71 : H rows base 71 7=1 :=
      late.K71cut.symm.trans late.predecessor_port.2.1
    exact profile_late_columns width rows hc base hb hw8
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      incoming late.predecessor_port.2.2 entry70 entry71 old71
  have width9 : (Q rows base 69).getD 6 0=6 → 9≤width := by
    intro six
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩ := early_columns six
    exact col.source.width_nine
  have high70 : (Q rows base 69).getD 6 0=6 → H rows base 70 7=1 := by
    intro six
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩ := early_columns six
    exact col.prior.K70cut.symm.trans col.high70one
  have selected : (Q rows base 69).getD 6 0=6 →
      EarlyPort ((Q rows base 69).getD 7 0) ((Q rows base 70).getD 7 0)
        ((Q rows base 71).getD 7 0) (H rows base 69 8) := by
    intro six
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,col⟩ := early_columns six
    rw [←col.rvalue,←col.e70value,←col.e71value,←col.J69cut]
    exact col.selected
  have forbidden : (Q rows base 69).getD 6 0=6 →
      (Q rows base 75).getD 6 0≠11 ∧ (Q rows base 75).getD 6 0≠12 ∧
        (Q rows base 75).getD 6 0≠15 ∧ (Q rows base 75).getD 6 0≠16 := by
    intro six
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,col⟩ := late_columns six
    simpa only [col.v75value] using col.late_forbidden
  have twelve : (Q rows base 69).getD 6 0=6 →
      (Q rows base 71).getD 7 0=12 → H rows base 71 8=1 := by
    intro six twelve
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,col⟩ := late_columns six
    exact col.J71cut.symm.trans (col.twelve_requires_cut (col.v71value.trans twelve))
  have thirteen : (Q rows base 69).getD 6 0=6 →
      (Q rows base 71).getD 7 0=13 → H rows base 71 8=0 → H rows base 73 7=1 := by
    intro six thirteen zero
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,col⟩ := late_columns six
    exact col.J73cut.symm.trans
      (col.thirteen_requires_cut (col.v71value.trans thirteen) (col.J71cut.trans zero))
  exact {
    prior := old
    early_columns := early_columns
    late_columns := late_columns
    six_width_nine := width9
    six_high70_one := high70
    six_early_port := selected
    six_late_forbidden := forbidden
    six_twelve_cut := twelve
    six_thirteen_cut := thirteen }

theorem caps_phase57_five_seventeen_four69two_seventh69_six_columns_profile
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
    Terminal72NineSeventhExcluded.caps_phase57_five_seventeen_four69two_seventh72_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

structure SixRefinement (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  width_nine : 9≤width
  high70one : H rows base 70 7=1
  early_port : EarlyPort ((Q rows base 69).getD 7 0) ((Q rows base 70).getD 7 0)
    ((Q rows base 71).getD 7 0) (H rows base 69 8)
  late_forbidden : (Q rows base 75).getD 6 0≠11 ∧ (Q rows base 75).getD 6 0≠12 ∧
    (Q rows base 75).getD 6 0≠15 ∧ (Q rows base 75).getD 6 0≠16
  twelve_requires_cut : (Q rows base 71).getD 7 0=12 → H rows base 71 8=1
  thirteen_requires_cut : (Q rows base 71).getD 7 0=13 →
    H rows base 71 8=0 → H rows base 73 7=1

theorem caps_phase57_five_seventeen_four69two_seventh69_six_column_refinement
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=6 → SixRefinement width rows base := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_six_columns_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  intro six
  exact {
    width_nine := profile.six_width_nine six
    high70one := profile.six_high70_one six
    early_port := profile.six_early_port six
    late_forbidden := profile.six_late_forbidden six
    twelve_requires_cut := profile.six_twelve_cut six
    thirteen_requires_cut := profile.six_thirteen_cut six }

#print axioms profile_source_columns
#print axioms profile_early_columns
#print axioms profile_late_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_columns_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_column_refinement
end W20ScalarT240.Terminal69SixSeventhColumnRefined
