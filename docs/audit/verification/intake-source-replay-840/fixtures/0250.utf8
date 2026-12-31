import P196.W20ScalarT240.Terminal65EightSeventhRefinedAlgebra
import P196.W20ScalarT240.Terminal65EightSeventhIncomingActual

namespace W20ScalarT240.Terminal65EightSeventhRefined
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

structure ColumnProfile (width : Nat) (rows : List (List Nat))
    (base p66 p67 r66 r67 r68 r69 r70 : Nat)
    (K66 K67 K68 J66 J67 J68 J69 J70 : Fin 2) : Prop where
  width_eight : 8≤width
  phase67_values : p67=9 ∨ p67=14
  R66value : r66=(Q rows base 66).getD 7 0
  R67value : r67=(Q rows base 67).getD 7 0
  R68value : r68=(Q rows base 68).getD 7 0
  R69value : r69=(Q rows base 69).getD 6 0
  R70value : r70=(Q rows base 70).getD 6 0
  raw_bounds : r66≤18 ∧ r67≤18 ∧ r68≤18 ∧ r69≤18 ∧ r70≤18
  old66cut : K66.val=H rows base 66 7
  old67cut : K67.val=H rows base 67 7
  old68cut : K68.val=H rows base 68 7
  J66cut : J66.val=H rows base 66 8
  J67cut : J67.val=H rows base 67 8
  J68cut : J68.val=H rows base 68 8
  J69cut : J69.val=H rows base 69 7
  J70cut : J70.val=H rows base 70 7
  high67seven : H rows base 67 7=1
  high68seven : H rows base 68 7=1
  high70six : H rows base 70 6=1
  low67seven : lowCarryAt (Q rows base 67) (leftLow (base+67) (cut (base+67))) 7=p67/10
  low68seven : lowCarryAt (Q rows base 68) (leftLow (base+68) (cut (base+68))) 7=1
  low69six : lowCarryAt (Q rows base 69) (leftLow (base+69) (cut (base+69))) 6=1
  q66 : (Q rows base 66).take 8=[11,15,4,5,9,18,p66,r66]
  q67 : (Q rows base 67).take 8=[11,8,10,9,15,8,p67,r67]
  q68 : (Q rows base 68).take 8=[3,18,1,0,11,18,9,r68]
  q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,r69]
  q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,r70]
  forward66 : (Q rows base 67).take 8=(step 66 ((Q rows base 66).take 8) J66.val).take 8
  forward67 : (Q rows base 68).take 8=(step 67 ((Q rows base 67).take 8) J67.val).take 8
  forward68 : (Q rows base 69).take 7=(step 68 ((Q rows base 68).take 8) J68.val).take 7
  forward69 : (Q rows base 70).take 7=(step 69 ((Q rows base 69).take 7) J69.val).take 7
  link66 : K66.val=(r66+J66.val)/10
  link67 : (r67+J67.val)/10=1
  link68 : (r68+J68.val)/10=1
  link70 : (r70+J70.val)/10=1
  image67 : r67=eighth67 p66 r66 K66.val
  image68 : r68=eighth68 p67 r67 J67.val
  image69 : r69=(r68+1)%10
  image70 : r70=seventh70 r69 J69.val
  nine_delay : p67=9 → (p66+K66.val)%10≤1
  fourteen_delay : p67=14 → (p66+K66.val)%10≤6
  delay_bound : (p66+K66.val)%10≤6
  source_bound : r67≤15
  delta_bound : p67/10≤1
  tail_bounds : 9≤r68 ∧ r68≤12 ∧ r69≤3 ∧ r70≤8


theorem profile_non_ten_columns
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
    (old : Terminal65EightSeventhIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) (not_ten : p67≠10) :
    ∃ r66 r67 r68 r69 r70 : Nat, ∃ J66 J67 J68 J69 J70 : Fin 2,
      ColumnProfile width rows base p66 p67 r66 r67 r68 r69 r70
        K66 K67 K68 J66 J67 J68 J69 J70 := by
  have late := old.prior.columns
  have earlier := late.prior
  have oldNext := old.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight
  have hw7 : 7≤width := by omega
  have late_port := late.selected
  have target : (p67=9 ∨ p67=14) ∧ K67.val=1 ∧ p68=9 ∧ K68.val=1 := by
    unfold Terminal67EightSeventhIncoming.IncomingPort at late_port
    rcases late_port with ten | nine | fourteen
    · exact False.elim (not_ten ten.1)
    · exact ⟨Or.inl nine.1,nine.2.1,nine.2.2.1,nine.2.2.2.1⟩
    · exact ⟨Or.inr fourteen.1,fourteen.2.1,fourteen.2.2.1,fourteen.2.2.2.1⟩
  have p68nine : p68=9 := target.2.2.1
  have K67one : K67.val=1 := target.2.1
  have K68one : K68.val=1 := target.2.2.2
  have high67 : H rows base 67 7=1 := late.acut.symm.trans K67one
  have high68 : H rows base 68 7=1 := late.bcut.symm.trans K68one
  have next_port := earlier.selected
  have u70nine : u70=9 := next_port.2.2.1
  have B70one : B70.val=1 := next_port.2.2.2.1
  have high70 : H rows base 70 6=1 := earlier.bcut.symm.trans B70one
  have entry66 : (Q rows base 66).take 7=[11,15,4,5,9,18,p66] :=
    old.columns.q66
  have entry67 : (Q rows base 67).take 7=[11,8,10,9,15,8,p67] := late.q67
  have entry68 : (Q rows base 68).take 7=[3,18,1,0,11,18,9] := by
    simpa only [p68nine] using late.q68
  have entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9] := by
    simpa only [late.s69_nine] using earlier.q69
  have entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9] := by
    simpa only [u70nine] using earlier.q70
  have low67 : lowCarryAt (Q rows base 67)
      (leftLow (base+67) (cut (base+67))) 7=p67/10 := by
    change (norm ((Q rows base 67).take 7)
      (leftLow (base+67) (cut (base+67)))).2=p67/10
    rw [entry67]
    exact low67_seven p67 _ (leftLow_le_one _ _)
  have low68 : lowCarryAt (Q rows base 68)
      (leftLow (base+68) (cut (base+68))) 7=1 := by
    change (norm ((Q rows base 68).take 7)
      (leftLow (base+68) (cut (base+68)))).2=1
    rw [entry68]
    exact low68_seven _ (leftLow_le_one _ _)
  have low69 : lowCarryAt (Q rows base 69)
      (leftLow (base+69) (cut (base+69))) 6=1 := by
    change (norm ((Q rows base 69).take 6)
      (leftLow (base+69) (cut (base+69)))).2=1
    rw [entry69]
    exact low69_six _ (leftLow_le_one _ _)
  let r66 := (Q rows base 66).getD 7 0
  let r67 := (Q rows base 67).getD 7 0
  let r68 := (Q rows base 68).getD 7 0
  let r69 := (Q rows base 69).getD 6 0
  let r70 := (Q rows base 70).getD 6 0
  have ext66 := actual_extend width rows hc base hb 66 7 (by decide) hw8
    [11,15,4,5,9,18,p66] entry66
  have ext67 := actual_extend width rows hc base hb 67 7 (by decide) hw8
    [11,8,10,9,15,8,p67] entry67
  have ext68 := actual_extend width rows hc base hb 68 7 (by decide) hw8
    [3,18,1,0,11,18,9] entry68
  have ext69 := actual_extend width rows hc base hb 69 6 (by decide) hw7
    [12,10,1,2,11,9] entry69
  have ext70 := actual_extend width rows hc base hb 70 6 (by decide) hw7
    [5,1,3,5,2,9] entry70
  have q66 : (Q rows base 66).take 8=[11,15,4,5,9,18,p66,r66] := ext66.1
  have q67 : (Q rows base 67).take 8=[11,8,10,9,15,8,p67,r67] := ext67.1
  have q68 : (Q rows base 68).take 8=[3,18,1,0,11,18,9,r68] := ext68.1
  have q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,r69] := ext69.1
  have q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,r70] := ext70.1
  obtain ⟨J66,J66cut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J67,J67cut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J68,J68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  obtain ⟨J69,J69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨J70,J70cut,_⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change J66.val=H rows base 66 8 at J66cut
  change J67.val=H rows base 67 8 at J67cut
  change J68.val=H rows base 68 8 at J68cut
  change J69.val=H rows base 69 7 at J69cut
  change J70.val=H rows base 70 7 at J70cut
  change (Q rows base 67).take 8=
    (step 66 ((Q rows base 66).take 8) J66.val).take 8 at out66
  change (Q rows base 68).take 8=
    (step 67 ((Q rows base 67).take 8) J67.val).take 8 at out67
  change (Q rows base 69).take 7=
    (step 68 ((Q rows base 68).take 8) J68.val).take 7 at out68
  change (Q rows base 70).take 7=
    (step 69 ((Q rows base 69).take 7) J69.val).take 7 at out69
  have old66cut : K66.val=H rows base 66 7 := old.columns.bcut
  have link66 := actual_link width rows hc base hb 66 7 (by decide) hw8
  change H rows base 66 7=(r66+H rows base 66 8)/10 at link66
  rw [←old66cut,←J66cut] at link66
  have link67 := actual_link width rows hc base hb 67 7 (by decide) hw8
  change H rows base 67 7=(r67+H rows base 67 8)/10 at link67
  rw [high67,←J67cut] at link67
  have gate67 : (r67+J67.val)/10=1 := link67.symm
  have link68 := actual_link width rows hc base hb 68 7 (by decide) hw8
  change H rows base 68 7=(r68+H rows base 68 8)/10 at link68
  rw [high68,←J68cut] at link68
  have gate68 : (r68+J68.val)/10=1 := link68.symm
  have link70 := actual_link width rows hc base hb 70 6 (by decide) hw7
  change H rows base 70 6=(r70+H rows base 70 7)/10 at link70
  rw [high70,←J70cut] at link70
  have gate70 : (r70+J70.val)/10=1 := link70.symm
  have image67 : r67=eighth67 p66 r66 K66.val := by
    have out := out66
    rw [q66] at out
    have image : r67=eighth67 p66 r66 ((r66+J66.val)/10) :=
      (image_value _ _ 8 7 (by decide) out).trans (image66_eighth p66 r66 J66.val)
    rw [←link66] at image
    exact image
  have image68 : r68=eighth68 p67 r67 J67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image67_eighth p67 r67 J67.val)
  have image69 : r69=(r68+1)%10 := by
    have out := out68
    rw [q68] at out
    have image : r69=seventh69 r68 ((r68+J68.val)/10) :=
      (image_value _ _ 7 6 (by decide) out).trans (image68_seventh r68 J68.val)
    rw [gate68] at image
    change r69=(r68+1)%10+0 at image
    simpa only [Nat.add_zero] using image
  have image70 : r70=seventh70 r69 J69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image69_seventh r69 J69.val)
  have nine_delay : p67=9 → (p66+K66.val)%10≤1 :=
    incoming_nine_delay p65 K65.val p66 K66.val p67
      (Nat.le_of_lt_succ K66.isLt) old.columns.selected
  have fourteen_delay : p67=14 → (p66+K66.val)%10≤6 :=
    incoming_fourteen_delay p65 K65.val p66 K66.val p67
      (Nat.le_of_lt_succ K66.isLt) old.columns.selected
  have delay : (p66+K66.val)%10≤6 :=
    incoming_delay_bound p65 K65.val p66 K66.val p67
      (Nat.le_of_lt_succ K66.isLt) old.columns.selected not_ten
  have source_bound : r67≤15 := incoming_upper p66 r66 K66.val r67 delay image67
  have pbound : p67≤18 := late.bounds.1
  have delta_bound : p67/10≤1 := by omega
  have tails := tail_bounds r67 (p67/10) J67.val J68.val J69.val r68 r69 r70
    source_bound delta_bound (Nat.le_of_lt_succ J67.isLt)
    (Nat.le_of_lt_succ J68.isLt) (Nat.le_of_lt_succ J69.isLt)
    gate67 image68 gate68 image69 image70
  exact ⟨r66,r67,r68,r69,r70,J66,J67,J68,J69,J70,{
    width_eight := hw8
    phase67_values := target.1
    R66value := rfl
    R67value := rfl
    R68value := rfl
    R69value := rfl
    R70value := rfl
    raw_bounds := ⟨ext66.2,ext67.2,ext68.2,ext69.2,ext70.2⟩
    old66cut := old66cut
    old67cut := late.acut
    old68cut := late.bcut
    J66cut := J66cut
    J67cut := J67cut
    J68cut := J68cut
    J69cut := J69cut
    J70cut := J70cut
    high67seven := high67
    high68seven := high68
    high70six := high70
    low67seven := low67
    low68seven := low68
    low69six := low69
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    q70 := q70
    forward66 := out66
    forward67 := out67
    forward68 := out68
    forward69 := out69
    link66 := link66
    link67 := gate67
    link68 := gate68
    link70 := gate70
    image67 := image67
    image68 := image68
    image69 := image69
    image70 := image70
    nine_delay := nine_delay
    fourteen_delay := fourteen_delay
    delay_bound := delay
    source_bound := source_bound
    delta_bound := delta_bound
    tail_bounds := tails }⟩

theorem profile_target_ten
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
    (old : Terminal65EightSeventhIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) : p67=10 := by
  by_cases ten : p67=10
  · exact ten
  · obtain ⟨r66,r67,r68,r69,r70,J66,J67,J68,J69,J70,columns⟩ :=
      profile_non_ten_columns width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old ten
    exact False.elim (bounded_tail_impossible r67 (p67/10)
      J67.val J68.val J69.val J70.val r68 r69 r70
      columns.source_bound columns.delta_bound
      (Nat.le_of_lt_succ J67.isLt) (Nat.le_of_lt_succ J68.isLt)
      (Nat.le_of_lt_succ J69.isLt) (Nat.le_of_lt_succ J70.isLt)
      columns.link67 columns.image68 columns.link68 columns.image69
      columns.image70 columns.link70)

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
  prior : Terminal65EightSeventhIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : p67≠10 →
    ∃ r66 r67 r68 r69 r70 : Nat, ∃ J66 J67 J68 J69 J70 : Fin 2,
      ColumnProfile width rows base p66 p67 r66 r67 r68 r69 r70
        K66 K67 K68 J66 J67 J68 J69 J70
  seventh67_ten : p67=10
  seventh67_cut_zero : K67.val=0
  seventh68_zero : p68=0
  source_ports : (p65=10 ∧ K65.val=1 ∧ p66=1) ∨
    (p65=15 ∧ K65.val=0 ∧ p66=10)

theorem profile_refined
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
    (old : Terminal65EightSeventhIncoming.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) : OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have columns := profile_non_ten_columns width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  have ten := profile_target_ten width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  have late := target_ten_ports p67 K67.val p68 K68.val s69 old.prior.columns.selected ten
  have source := remaining_ports p65 K65.val p66 K66.val p67 old.columns.selected ten
  exact ⟨old,columns,ten,late.1,late.2.1,source⟩

theorem caps_phase57_five_seventeen_four69two_seventh65_refined_profile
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
    Terminal65EightSeventhIncoming.caps_phase57_five_seventeen_four69two_seventh65_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_refined width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh65_refined_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 67).getD 6 0=10 ∧ H rows base 67 7=0 ∧
    (Q rows base 68).getD 6 0=0 ∧
    (((Q rows base 65).getD 6 0=10 ∧ H rows base 65 7=1 ∧
      (Q rows base 66).getD 6 0=1) ∨
     ((Q rows base 65).getD 6 0=15 ∧ H rows base 65 7=0 ∧
      (Q rows base 66).getD 6 0=10)) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh65_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have late := profile.prior.prior.columns
  have source := profile.prior.columns
  refine ⟨late.pvalue.symm.trans profile.seventh67_ten,
    late.acut.symm.trans profile.seventh67_cut_zero,
    late.qvalue.symm.trans profile.seventh68_zero,?_⟩
  rcases profile.source_ports with first | second
  · exact Or.inl ⟨source.pvalue.symm.trans first.1,
      source.acut.symm.trans first.2.1,source.qvalue.symm.trans first.2.2⟩
  · exact Or.inr ⟨source.pvalue.symm.trans second.1,
      source.acut.symm.trans second.2.1,source.qvalue.symm.trans second.2.2⟩

#print axioms profile_non_ten_columns
#print axioms profile_target_ten
#print axioms profile_refined
#print axioms caps_phase57_five_seventeen_four69two_seventh65_refined_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh65_refined_values
end W20ScalarT240.Terminal65EightSeventhRefined
