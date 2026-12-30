import P196.W20ScalarT240.Terminal72EighteenSeventhExcludedAlgebra
import P196.W20ScalarT240.Terminal69NineSeventhFourNineExcludedActual

namespace W20ScalarT240.Terminal72EighteenSeventhExcluded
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
    (r72 t73 u74 v75 : Nat) (C72 U74 J72 J73 J74 J75 : Fin 2) : Prop where
  width_eight : 8≤width
  rvalue : r72=(Q rows base 72).getD 7 0
  tvalue : t73=(Q rows base 73).getD 6 0
  uvalue : u74=(Q rows base 74).getD 6 0
  vvalue : v75=(Q rows base 75).getD 6 0
  bounds : r72≤18 ∧ t73≤18 ∧ u74≤18 ∧ v75≤18
  old72cut : C72.val=H rows base 72 7
  old74cut : U74.val=H rows base 74 6
  J72cut : J72.val=H rows base 72 8
  J73cut : J73.val=H rows base 73 7
  J74cut : J74.val=H rows base 74 7
  J75cut : J75.val=H rows base 75 7
  high73zero : H rows base 73 6=0
  high75zero : H rows base 75 6=0
  low72seven : lowCarryAt (Q rows base 72) (leftLow (base+72) (cut (base+72))) 7=1
  low73six : lowCarryAt (Q rows base 73) (leftLow (base+73) (cut (base+73))) 6=1
  low74six : lowCarryAt (Q rows base 74) (leftLow (base+74) (cut (base+74))) 6=0
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,18,r72]
  q73 : (Q rows base 73).take 7=[11,12,15,13,10,13,t73]
  q74 : (Q rows base 74).take 7=[4,6,12,8,2,7,u74]
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,9,v75]
  forward72 : (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7
  forward73 : (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7
  forward74 : (Q rows base 75).take 7=
    (step 74 ((Q rows base 74).take 7) J74.val).take 7
  forward75 : (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) J75.val).take 7
  link72 : C72.val=(r72+J72.val)/10
  link73 : (t73+J73.val)/10=0
  link74 : U74.val=(u74+J74.val)/10
  link75 : (v75+J75.val)/10=0
  image72 : t73=seventh73 r72 J72.val
  image73 : u74=seventh74 t73 J73.val
  image74 : v75=seventh75 u74 J74.val
  lower73 : 8≤t73

theorem profile_eighteen_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72)
    (eighteen : p72=18) :
    ∃ r72 t73 u74 v75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
      ColumnProfile width rows base r72 t73 u74 v75 C72 U74 J72 J73 J74 J75 := by
  have hw7 : 7≤width := by omega
  have selected := incoming_eighteen n73 u74s v75s n76 v77
    A73.val V75.val A76.val C72.val (Nat.le_of_lt_succ C72.isLt)
    (by simpa only [eighteen] using old.image) old.selected
  have n13 : n73=13 := selected.1
  have A730 : A73.val=0 := selected.2.1
  have u7 : u74s=7 := selected.2.2.1
  have v9 : v75s=9 := selected.2.2.2.1
  have V750 : V75.val=0 := selected.2.2.2.2
  have high73 : H rows base 73 6=0 := old.prior.acut.symm.trans A730
  have high75 : H rows base 75 6=0 := old.prior.ccut.symm.trans V750
  have q72seven : (Q rows base 72).take 7=[7,13,8,16,15,4,18] := by
    simpa only [eighteen] using old.q72
  have q73six : (Q rows base 73).take 6=[11,12,15,13,10,13] := by
    simpa only [n13] using old.prior.q73
  have q74six : (Q rows base 74).take 6=[4,6,12,8,2,7] := by
    simpa only [u7] using old.prior.q74
  have q75six : (Q rows base 75).take 6=[10,10,9,11,10,9] := by
    simpa only [v9] using old.prior.q75
  let r72 := (Q rows base 72).getD 7 0
  let t73 := (Q rows base 73).getD 6 0
  let u74 := (Q rows base 74).getD 6 0
  let v75 := (Q rows base 75).getD 6 0
  have ext72 := actual_extend width rows hc base hb 72 7 (by decide) hw8
    [7,13,8,16,15,4,18] q72seven
  have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,18,r72] := ext72.1
  have ext73 := actual_extend width rows hc base hb 73 6 (by decide) hw7
    [11,12,15,13,10,13] q73six
  have q73 : (Q rows base 73).take 7=[11,12,15,13,10,13,t73] := ext73.1
  have ext74 := actual_extend width rows hc base hb 74 6 (by decide) hw7
    [4,6,12,8,2,7] q74six
  have q74 : (Q rows base 74).take 7=[4,6,12,8,2,7,u74] := ext74.1
  have ext75 := actual_extend width rows hc base hb 75 6 (by decide) hw7
    [10,10,9,11,10,9] q75six
  have q75 : (Q rows base 75).take 7=[10,10,9,11,10,9,v75] := ext75.1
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
  have image72next : t73=seventh73 r72 J72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image72 r72 J72.val)
  have image73next : u74=seventh74 t73 J73.val := by
    have out := out73
    rw [q73] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image73 t73 J73.val)
  have image74next : v75=seventh75 u74 J74.val := by
    have out := out74
    rw [q74] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image74 u74 J74.val ext74.2 (Nat.le_of_lt_succ J74.isLt))
  have link72 := actual_link width rows hc base hb 72 7 (by decide) hw8
  change H rows base 72 7=(r72+H rows base 72 8)/10 at link72
  rw [←old.new_cut,←J72cut] at link72
  have link73 := actual_link width rows hc base hb 73 6 (by decide) hw7
  change H rows base 73 6=(t73+H rows base 73 7)/10 at link73
  rw [←J73cut] at link73
  have gate73 : (t73+J73.val)/10=0 := link73.symm.trans high73
  have link74 := actual_link width rows hc base hb 74 6 (by decide) hw7
  change H rows base 74 6=(u74+H rows base 74 7)/10 at link74
  rw [←old.prior.bcut,←J74cut] at link74
  have link75 := actual_link width rows hc base hb 75 6 (by decide) hw7
  change H rows base 75 6=(v75+H rows base 75 7)/10 at link75
  rw [←J75cut] at link75
  have gate75 : (v75+J75.val)/10=0 := link75.symm.trans high75
  have low72 : lowCarryAt (Q rows base 72)
      (leftLow (base+72) (cut (base+72))) 7=1 := by
    change (norm ((Q rows base 72).take 7) (leftLow (base+72) (cut (base+72)))).2=1
    rw [q72seven]
    exact low72_seven _ (leftLow_le_one _ _)
  have low73 : lowCarryAt (Q rows base 73)
      (leftLow (base+73) (cut (base+73))) 6=1 := by
    change (norm ((Q rows base 73).take 6) (leftLow (base+73) (cut (base+73)))).2=1
    rw [q73six]
    exact low73_six _ (leftLow_le_one _ _)
  have low74 : lowCarryAt (Q rows base 74)
      (leftLow (base+74) (cut (base+74))) 6=0 := by
    change (norm ((Q rows base 74).take 6) (leftLow (base+74) (cut (base+74)))).2=0
    rw [q74six]
    exact low74_six _ (leftLow_le_one _ _)
  have lower : 8≤t73 := by
    rw [image72next]
    exact lower73 r72 J72.val ext72.2 (Nat.le_of_lt_succ J72.isLt)
  exact ⟨r72,t73,u74,v75,J72,J73,J74,J75,{
    width_eight := hw8
    rvalue := rfl
    tvalue := rfl
    uvalue := rfl
    vvalue := rfl
    bounds := ⟨ext72.2,ext73.2,ext74.2,ext75.2⟩
    old72cut := old.new_cut
    old74cut := old.prior.bcut
    J72cut := J72cut
    J73cut := J73cut
    J74cut := J74cut
    J75cut := J75cut
    high73zero := high73
    high75zero := high75
    low72seven := low72
    low73six := low73
    low74six := low74
    q72 := q72
    q73 := q73
    q74 := q74
    q75 := q75
    forward72 := out72
    forward73 := out73
    forward74 := out74
    forward75 := out75
    link72 := link72
    link73 := gate73
    link74 := link74
    link75 := gate75
    image72 := image72next
    image73 := image73next
    image74 := image74next
    lower73 := lower }⟩

theorem actual_columns_impossible
    (width : Nat) (rows : List (List Nat)) (base r72 t73 u74 v75 : Nat)
    (C72 U74 J72 J73 J74 J75 : Fin 2)
    (col : ColumnProfile width rows base r72 t73 u74 v75 C72 U74 J72 J73 J74 J75) :
    False := by
  exact columns_impossible r72 t73 u74 v75 J72.val J73.val J74.val J75.val
    col.bounds.1 (Nat.le_of_lt_succ J72.isLt) (Nat.le_of_lt_succ J73.isLt)
    (Nat.le_of_lt_succ J74.isLt) (Nat.le_of_lt_succ J75.isLt)
    col.image72 col.link73 col.image73 col.image74 col.link75

structure EightProfile (rows : List (List Nat)) (base p72 p70 p71 : Nat)
    (K69 K70 K71 : Fin 2) : Prop where
  p70value : p70=(Q rows base 70).getD 6 0
  p71value : p71=(Q rows base 71).getD 6 0
  p72value : p72=(Q rows base 72).getD 6 0
  bounds : p70≤18 ∧ p71≤18
  K69cut : K69.val=H rows base 69 7
  K70cut : K70.val=H rows base 70 7
  K71cut : K71.val=H rows base 71 7
  q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,8]
  q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,p70]
  q71 : (Q rows base 71).take 7=[13,6,4,8,7,12,p71]
  forward69 : (Q rows base 70).take 7=
    (step 69 ((Q rows base 69).take 7) K69.val).take 7
  forward70 : (Q rows base 71).take 7=
    (step 70 ((Q rows base 70).take 7) K70.val).take 7
  forward71 : (Q rows base 72).take 7=
    (step 71 ((Q rows base 71).take 7) K71.val).take 7
  image69 : p70=17+K69.val
  image70 : p71=7+K69.val
  image71 : p72=15+2*K69.val+K71.val
  target_zero : K71.val=0
  selected : (K69.val=0 ∧ p70=17 ∧ p71=7 ∧ p72=15) ∨
    (K69.val=1 ∧ p70=18 ∧ p71=8 ∧ p72=17)

theorem profile_eight_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9])
    (entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9])
    (entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12])
    (p72 : Nat) (pvalue : p72=(Q rows base 72).getD 6 0)
    (cover : p72∈[6,8,9,15,17,18]) (not18 : p72≠18)
    (eight : (Q rows base 69).getD 6 0=8) :
    ∃ p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
      EightProfile rows base p72 p70 p71 K69 K70 K71 := by
  let p70 := (Q rows base 70).getD 6 0
  let p71 := (Q rows base 71).getD 6 0
  have ext69 := actual_extend width rows hc base hb 69 6 (by decide) hw7
    [12,10,1,2,11,9] entry69
  have ext70 := actual_extend width rows hc base hb 70 6 (by decide) hw7
    [5,1,3,5,2,9] entry70
  have ext71 := actual_extend width rows hc base hb 71 6 (by decide) hw7
    [13,6,4,8,7,12] entry71
  have q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,8] := by
    simpa only [eight] using ext69.1
  have q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,p70] := ext70.1
  have q71 : (Q rows base 71).take 7=[13,6,4,8,7,12,p71] := ext71.1
  obtain ⟨K69,K69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨K70,K70cut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨K71,K71cut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change K69.val=H rows base 69 7 at K69cut
  change K70.val=H rows base 70 7 at K70cut
  change K71.val=H rows base 71 7 at K71cut
  change (Q rows base 70).take 7=
    (step 69 ((Q rows base 69).take 7) K69.val).take 7 at out69
  change (Q rows base 71).take 7=
    (step 70 ((Q rows base 70).take 7) K70.val).take 7 at out70
  change (Q rows base 72).take 7=
    (step 71 ((Q rows base 71).take 7) K71.val).take 7 at out71
  have image69next : p70=17+K69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image69_eight K69.val (Nat.le_of_lt_succ K69.isLt))
  have q70literal : (Q rows base 70).take 7=[5,1,3,5,2,9,17+K69.val] := by
    simpa only [image69next] using q70
  have image70next : p71=7+K69.val := by
    have out := out70
    rw [q70literal] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image70_eight K69.val K70.val (Nat.le_of_lt_succ K69.isLt)
        (Nat.le_of_lt_succ K70.isLt))
  have q71literal : (Q rows base 71).take 7=[13,6,4,8,7,12,7+K69.val] := by
    simpa only [image70next] using q71
  have image71next : p72=15+2*K69.val+K71.val := by
    have out := out71
    rw [q71literal] at out
    exact pvalue.trans ((image_value _ _ 7 6 (by decide) out).trans
      (image71_eight K69.val K71.val (Nat.le_of_lt_succ K69.isLt)
        (Nat.le_of_lt_succ K71.isLt)))
  have ports := eight_ports p72 K69.val K71.val
    (Nat.le_of_lt_succ K69.isLt) (Nat.le_of_lt_succ K71.isLt)
    image71next cover not18
  have selected : (K69.val=0 ∧ p70=17 ∧ p71=7 ∧ p72=15) ∨
      (K69.val=1 ∧ p70=18 ∧ p71=8 ∧ p72=17) := by
    rcases ports.2 with h | h
    · exact Or.inl ⟨h.1,by simpa only [h.1] using image69next,
        by simpa only [h.1] using image70next,h.2⟩
    · exact Or.inr ⟨h.1,by simpa only [h.1] using image69next,
        by simpa only [h.1] using image70next,h.2⟩
  exact ⟨p70,p71,K69,K70,K71,{
    p70value := rfl
    p71value := rfl
    p72value := pvalue
    bounds := ⟨ext70.2,ext71.2⟩
    K69cut := K69cut
    K70cut := K70cut
    K71cut := K71cut
    q69 := q69
    q70 := q70
    q71 := q71
    forward69 := out69
    forward70 := out70
    forward71 := out71
    image69 := image69next
    image70 := image70next
    image71 := image71next
    target_zero := ports.1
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
  prior : Terminal69NineSeventhFourNineExcluded.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  eighteen_columns : p72=18 →
    ∃ r72 t73 u74next v75next : Nat, ∃ J72 J73 J74 J75 : Fin 2,
      ColumnProfile width rows base r72 t73 u74next v75next C72 U74 J72 J73 J74 J75
  seventh72_ne_eighteen : p72≠18
  eight_columns : (Q rows base 69).getD 6 0=8 →
    ∃ p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
      EightProfile rows base p72 p70 p71 K69 K70 K71
  eight_high71_zero : (Q rows base 69).getD 6 0=8 → H rows base 71 7=0
  eight_source_values : (Q rows base 69).getD 6 0=8 → p72∈[15,17]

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
    (old : Terminal69NineSeventhFourNineExcluded.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have root := old.prior.prior
  have oldNext := root.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight
  have hw7 : 7≤width := by omega
  have columns : p72=18 →
      ∃ r72 t73 u74next v75next : Nat, ∃ J72 J73 J74 J75 : Fin 2,
        ColumnProfile width rows base r72 t73 u74next v75next C72 U74 J72 J73 J74 J75 := by
    intro eighteen
    exact profile_eighteen_columns width rows hc base hb hw8
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72 root.prior.prior.columns eighteen
  have not18 : p72≠18 := by
    intro eighteen
    obtain ⟨r72,t73,u74next,v75next,J72,J73,J74,J75,col⟩ := columns eighteen
    exact actual_columns_impossible width rows base r72 t73 u74next v75next
      C72 U74 J72 J73 J74 J75 col
  have eight_columns : (Q rows base 69).getD 6 0=8 →
      ∃ p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
        EightProfile rows base p72 p70 p71 K69 K70 K71 := by
    intro eight
    have col := root.prior.columns.prior
    have s9 : s69=9 := root.prior.columns.s69_nine
    have u9 : u70=9 := col.selected.2.2.1
    have v12 : v71=12 := col.selected.2.2.2.2.1
    have entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9] := by
      simpa only [s9] using col.q69
    have entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9] := by
      simpa only [u9] using col.q70
    have entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12] := by
      simpa only [v12] using col.q71
    exact profile_eight_columns width rows hc base hb hw7
      entry69 entry70 entry71 p72 root.prior.prior.columns.pvalue
      root.prior.prior.columns.predecessor_values not18 eight
  have high71 : (Q rows base 69).getD 6 0=8 → H rows base 71 7=0 := by
    intro eight
    obtain ⟨p70,p71,K69,K70,K71,col⟩ := eight_columns eight
    exact col.K71cut.symm.trans col.target_zero
  have source_values : (Q rows base 69).getD 6 0=8 → p72∈[15,17] := by
    intro eight
    obtain ⟨p70,p71,K69,K70,K71,col⟩ := eight_columns eight
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases col.selected with h | h
    · exact Or.inl h.2.2.2
    · exact Or.inr h.2.2.2
  exact ⟨old,columns,not18,eight_columns,high71,source_values⟩

theorem caps_phase57_five_seventeen_four69two_seventh72_refined_profile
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
    Terminal69NineSeventhFourNineExcluded.caps_phase57_five_seventeen_four69two_seventh69_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh72_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 72).getD 6 0≠18 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh72_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have pvalue := profile.prior.prior.prior.prior.prior.columns.pvalue
  intro eighteen
  exact profile.seventh72_ne_eighteen (pvalue.trans eighteen)

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_restricted
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (eight : (Q rows base 69).getD 6 0=8) :
    H rows base 71 7=0 ∧ (Q rows base 72).getD 6 0∈[15,17] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh72_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have pvalue := profile.prior.prior.prior.prior.prior.columns.pvalue
  exact ⟨profile.eight_high71_zero eight,
    by simpa only [pvalue] using profile.eight_source_values eight⟩

#print axioms profile_eighteen_columns
#print axioms actual_columns_impossible
#print axioms profile_eight_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh72_refined_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh72_eighteen_excluded
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_restricted
end W20ScalarT240.Terminal72EighteenSeventhExcluded
