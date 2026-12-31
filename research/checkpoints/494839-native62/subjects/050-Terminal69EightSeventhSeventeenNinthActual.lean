import P196.W20ScalarT240.Terminal69EightSeventhSeventeenNinthAlgebra
import P196.W20ScalarT240.Terminal69EightSeventhSeventeenSourceActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal69EightSeventhSeventeenNinth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
open Terminal69EightSeventhSeventeenSource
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
private abbrev actual_edge := p196SeventySixOneNextEdge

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
  high_source67 : H rows base 67 8=1
  high69eight : H rows base 69 8=1
  q66eight : (Q rows base 66).take 8=[11,15,4,5,9,18,p66,t66]
  q66 : (Q rows base 66).take 9=[11,15,4,5,9,18,p66,t66,r66]
  q67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,3,m67]
  q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,8,n68]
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
  link67eight : (m67+B67.val)/10=1
  link68eight : H rows base 68 8=(n68+C68.val)/10
  image66_eighth : 3=eighth67 p66 t66 A66.val
  eighth66_values : t66=2 ∨ t66=11
  image66 : m67=ninth67 t66 r66 D66.val
  image67 : n68=ninth68 m67 B67.val
  image68 : (Q rows base 69).getD 7 0=eighth69_low n68 C68.val
  selected : m67=10 ∧ B67.val=1 ∧ n68=1 ∧ (Q rows base 69).getD 7 0=9
  low68_eight : H rows base 68 8=0
  earlier66 : r66=8 ∨ r66=17

theorem profile_ninth_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw9 : 9≤width) (p66 : Nat) (hp66 : p66=1 ∨ p66=10)
    (entry66 : (Q rows base 66).take 7=[11,15,4,5,9,18,p66])
    (entry67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,3])
    (entry68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,8])
    (old67 : H rows base 67 8=1)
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
  have source3 : (Q rows base 67).getD 7 0=3 := by
    have value := take_value _ _ 8 7 (by decide) entry67
    exact value
  have image66eight : 3=eighth67 p66 t66 A66.val := by
    have out := out66eight
    rw [q66eight] at out
    exact source3.symm.trans ((image_value _ _ 8 7 (by decide) out).trans
      (image66_eighth p66 t66 A66.val hp66))
  have tvalues : t66=2 ∨ t66=11 :=
    eighth66_three p66 t66 A66.val hp66 ext66eight.2
      (Nat.le_of_lt_succ A66.isLt) image66eight
  have ext66 := actual_extend width rows hc base hb 66 8 (by decide) hw9
    [11,15,4,5,9,18,p66,t66] q66eight
  have ext67 := actual_extend width rows hc base hb 67 8 (by decide) hw9
    [11,8,10,9,15,8,10,3] entry67
  have ext68 := actual_extend width rows hc base hb 68 8 (by decide) hw9
    [3,18,1,0,11,18,0,8] entry68
  have q66 : (Q rows base 66).take 9=[11,15,4,5,9,18,p66,t66,r66] := ext66.1
  have q67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,3,m67] := ext67.1
  have q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,8,n68] := ext68.1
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
      (image66_ninth_three p66 t66 r66 D66.val hp66 tvalues)
  have image67next : n68=ninth68 m67 B67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image67_ninth_three m67 B67.val)
  have image68next : (Q rows base 69).getD 7 0=eighth69_low n68 C68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image68_eighth_low n68 C68.val)
  have link66seven := actual_link width rows hc base hb 66 7 (by decide) hw8
  change H rows base 66 7=(t66+H rows base 66 8)/10 at link66seven
  rw [←A66cut] at link66seven
  have link66eight := actual_link width rows hc base hb 66 8 (by decide) hw9
  change H rows base 66 8=(r66+H rows base 66 9)/10 at link66eight
  rw [←A66cut,←D66cut] at link66eight
  have link67 := actual_link width rows hc base hb 67 8 (by decide) hw9
  change H rows base 67 8=(m67+H rows base 67 9)/10 at link67
  rw [←B67cut] at link67
  have gate67 : (m67+B67.val)/10=1 := link67.symm.trans old67
  have link68 := actual_link width rows hc base hb 68 8 (by decide) hw9
  change H rows base 68 8=(n68+H rows base 68 9)/10 at link68
  rw [←C68cut] at link68
  have mupper : m67≤12 := by
    rw [image66next]
    exact ninth67_small t66 r66 D66.val tvalues ext66.2 (Nat.le_of_lt_succ D66.isLt)
  have forced := ninth_three_forced m67 B67.val n68 C68.val
    ((Q rows base 69).getD 7 0) mupper
    (Nat.le_of_lt_succ B67.isLt) (Nat.le_of_lt_succ C68.isLt)
    gate67 image67next image68next values69
  have selected : m67=10 ∧ B67.val=1 ∧ n68=1 ∧ (Q rows base 69).getD 7 0=9 :=
    ⟨forced.1,forced.2.1,forced.2.2.1,forced.2.2.2.1⟩
  have low68 : H rows base 68 8=0 := link68.trans forced.2.2.2.2
  have earlier := earlier66_values t66 r66 D66.val tvalues ext66.2
    (Nat.le_of_lt_succ D66.isLt) (selected.1.symm.trans image66next)
  have hw10 : 10≤width := by
    by_cases enough : 10≤width
    · exact enough
    · have w9 : width=9 := by omega
      have tail66 := caps_scalar_tail width rows hc (base+66) (by omega)
      have tail67 := caps_scalar_tail width rows hc (base+67) (by omega)
      change (Q rows base 66).getD (width-1) 0=scalar (base+66) at tail66
      change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail67
      rw [w9] at tail66 tail67
      change r66=scalar (base+66) at tail66
      change m67=scalar (base+67) at tail67
      exact False.elim (scalar66_67_disjoint base r66 hb earlier tail66
        (selected.1.symm.trans tail67))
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
    high_source67 := old67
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
    low68_eight := low68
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
  q67 : (Q rows base 67).take 10=[11,8,10,9,15,8,10,3,10,z67]
  q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,8,1,p68]
  q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,8,9,x69]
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
  image67 : p68=tenth68_one z67 F67.val
  image68 : x69=ninth69_one p68 F68.val
  upper69 : x69≤11

theorem profile_tenth_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p66 t66 r66 m67 n68 : Nat) (A66 D66 B67 C68 : Fin 2)
    (old : NinthProfile width rows base p66 t66 r66 m67 n68 A66 D66 B67 C68)
    (entry69 : (Q rows base 69).take 8=[12,10,1,2,11,9,8,9]) :
    ∃ u66 z67 p68 x69 : Nat, ∃ F66 F67 F68 F69 : Fin 2,
      TenthProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69
        A66 D66 B67 C68 F66 F67 F68 F69 := by
  have hw9 : 9≤width := old.width_nine
  have hw10 : 10≤width := old.width_ten
  have entry67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,3,10] := by
    simpa only [old.selected.1] using old.q67
  have entry68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,8,1] := by
    simpa only [old.selected.2.2.1] using old.q68
  let u66 := (Q rows base 66).getD 9 0
  let z67 := (Q rows base 67).getD 9 0
  let p68 := (Q rows base 68).getD 9 0
  let x69 := (Q rows base 69).getD 8 0
  have ext66 := actual_extend width rows hc base hb 66 9 (by decide) hw10
    [11,15,4,5,9,18,p66,t66,r66] old.q66
  have ext67 := actual_extend width rows hc base hb 67 9 (by decide) hw10
    [11,8,10,9,15,8,10,3,10] entry67
  have ext68 := actual_extend width rows hc base hb 68 9 (by decide) hw10
    [3,18,1,0,11,18,0,8,1] entry68
  have ext69 := actual_extend width rows hc base hb 69 8 (by decide) hw9
    [12,10,1,2,11,9,8,9] entry69
  have q66 : (Q rows base 66).take 10=[11,15,4,5,9,18,p66,t66,r66,u66] := ext66.1
  have q67 : (Q rows base 67).take 10=[11,8,10,9,15,8,10,3,10,z67] := ext67.1
  have q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,8,1,p68] := ext68.1
  have q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,8,9,x69] := ext69.1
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
      (image66_tenth_three p66 t66 r66 u66 F66.val old.source66_values old.eighth66_values)
  have image67next : p68=tenth68_one z67 F67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 10 9 (by decide) out).trans (image67_tenth_one z67 F67.val)
  have image68next : x69=ninth69_one p68 F68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image68_ninth_one p68 F68.val)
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
  have upper69 : x69≤11 := by
    rw [image68next]
    exact ninth69_one_upper p68 F68.val ext68.2 (Nat.le_of_lt_succ F68.isLt)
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
    upper69 := upper69 }⟩

theorem sixty_six_trap_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw10 : 10≤width) (p t : Nat) (hp : p=1 ∨ p=10) (ht : t=2 ∨ t=11)
    (entry : (Q rows base 66).take 10=[11,15,4,5,9,18,p,t,8,9])
    (high66 : H rows base 66 10=1) (high67 : H rows base 67 10=1) : False := by
  have low66 : lowCarryAt (Q rows base 66)
      (leftLow (base+66) (cut (base+66))) 10=0 := by
    change (norm ((Q rows base 66).take 10) (leftLow (base+66) (cut (base+66)))).2=0
    rw [entry]
    exact low66_tenth p t _ hp ht (leftLow_le_one _ _)
  have value66 : (Q rows base 66).getD 9 0=9 := by
    have value := take_value (Q rows base 66) [11,15,4,5,9,18,p,t,8,9] 10 9
      (by decide) entry
    exact value
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  have len66 : (Q rows base 66).length=width := ports66.1
  have previous : highDigitAt (Q rows base 66) (scalarCarry (base+66)) (10-1)=0 := by
    change highDigitAt (Q rows base 66) (scalarCarry (base+66)) 9=0
    rw [highDigitAt_eq _ _ 9 (by rw [len66]; omega)]
    change ((Q rows base 66).getD 9 0+H rows base 66 10)%10=0
    rw [value66,high66]
  have before : base+66-1=base+65 := by omega
  have next65 : (base+65+1)%240=base+66 := by omega
  have next66 : (base+66+1)%240=base+67 := by omega
  have edge65 : edgeB width (base+66-1) (Q rows base 65) (Q rows base 66)=true := by
    simpa only [Q,before,next65] using actual_edge width rows hc (base+65) (by omega)
  have edge66 : edgeB width (base+66) (Q rows base 66) (Q rows base 67)=true := by
    simpa only [Q,next66] using actual_edge width rows hc (base+66) (by omega)
  exact ShiftedColumnTrap.shifted_no_trap width (base+66)
    (Q rows base 65) (Q rows base 66) (Q rows base 67) edge65 edge66
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    10 (by decide) hw10 low66 high66
    (by simpa only [H,next66] using high67) previous

structure FutureProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 : Nat)
    (A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2) : Prop where
  prior : TenthProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69 A66 D66 B67 C68 F66 F67 F68 F69
  forced : Terminal69EightSeventhSeventeenFuture.ForcedRows width rows base
  y70value : y70=(Q rows base 70).getD 8 0
  z71value : z71=(Q rows base 71).getD 8 0
  w72value : w72=(Q rows base 72).getD 8 0
  t73value : t73=(Q rows base 73).getD 7 0
  u74value : u74=(Q rows base 74).getD 7 0
  v75value : v75=(Q rows base 75).getD 7 0
  bounds : y70≤18 ∧ z71≤18 ∧ w72≤18 ∧ t73≤18 ∧ u74≤18 ∧ v75≤18
  F70cut : F70.val=H rows base 70 9
  q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,18,9,y70]
  forward70 : (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) F70.val).take 9
  link70 : (y70+F70.val)/10=0
  F71cut : F71.val=H rows base 71 9
  q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,8,8,z71]
  forward71 : (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) F71.val).take 9
  link71 : (z71+F71.val)/10=1
  F72cut : F72.val=H rows base 72 9
  q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,17,17,w72]
  forward72 : (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) F72.val).take 8
  link72 : H rows base 72 8=(w72+F72.val)/10
  F73cut : F73.val=H rows base 73 8
  q73 : (Q rows base 73).take 8=[11,12,15,13,10,12,16,t73]
  forward73 : (Q rows base 74).take 8=
    (step 73 ((Q rows base 73).take 8) F73.val).take 8
  link73 : (t73+F73.val)/10=0
  F74cut : F74.val=H rows base 74 8
  q74 : (Q rows base 74).take 8=[4,6,12,8,2,6,13,u74]
  forward74 : (Q rows base 75).take 8=
    (step 74 ((Q rows base 74).take 8) F74.val).take 8
  link74 : H rows base 74 7=(u74+F74.val)/10
  F75cut : F75.val=H rows base 75 8
  q75 : (Q rows base 75).take 8=[10,10,9,11,10,8,10,v75]
  forward75 : (Q rows base 76).take 8=
    (step 75 ((Q rows base 75).take 8) F75.val).take 8
  link75 : (v75+F75.val)/10=0
  image69 : y70=ninth70 x69 F69.val
  image70 : z71=ninth71 y70 F70.val
  image71 : w72=ninth72 z71 F71.val
  image72 : t73=eighth73 w72 F72.val
  image73 : u74=eighth74 t73 F73.val
  image74 : v75=eighth75 u74 F74.val
  selected : x69=10 ∧ F69.val=0 ∧ y70=0 ∧ z71=10 ∧ F71.val=1 ∧
    w72=1 ∧ t73=9 ∧ F73.val=0 ∧ u74=9
  preimages : (z67=14 ∧ F67.val=0 ∧ p68=9 ∧ F68.val=0) ∨
    (z67=18 ∧ F67.val=1 ∧ p68=18)
  source_final : z67=14 ∧ F67.val=0 ∧ p68=9 ∧ F68.val=0

theorem profile_future_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p66 t66 r66 m67 n68 u66 z67 p68 x69 : Nat) (A66 D66 B67 C68 F66 F67 F68 F69 : Fin 2)
    (old : TenthProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69 A66 D66 B67 C68 F66 F67 F68 F69)
    (forced : Terminal69EightSeventhSeventeenFuture.ForcedRows width rows base) :
    ∃ y70 z71 w72 t73 u74 v75 : Nat, ∃ F70 F71 F72 F73 F74 F75 : Fin 2,
      FutureProfile width rows base p66 t66 r66 m67 n68 u66 z67 p68 x69 y70 z71 w72 t73 u74 v75 A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 := by
  have hw9 : 9≤width := old.prior.width_nine
  have hw8 : 8≤width := by omega
  let y70 := (Q rows base 70).getD 8 0
  let z71 := (Q rows base 71).getD 8 0
  let w72 := (Q rows base 72).getD 8 0
  let t73 := (Q rows base 73).getD 7 0
  let u74 := (Q rows base 74).getD 7 0
  let v75 := (Q rows base 75).getD 7 0
  have ext70 := actual_extend width rows hc base hb 70 8 (by decide) hw9
    [5,1,3,5,2,9,18,9] forced.q70
  have q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,18,9,y70] := ext70.1
  have ext71 := actual_extend width rows hc base hb 71 8 (by decide) hw9
    [13,6,4,8,7,12,8,8] forced.q71
  have q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,8,8,z71] := ext71.1
  have ext72 := actual_extend width rows hc base hb 72 8 (by decide) hw9
    [7,13,8,16,15,4,17,17] forced.q72
  have q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,17,17,w72] := ext72.1
  have ext73 := actual_extend width rows hc base hb 73 7 (by decide) hw8
    [11,12,15,13,10,12,16] forced.q73
  have q73 : (Q rows base 73).take 8=[11,12,15,13,10,12,16,t73] := ext73.1
  have ext74 := actual_extend width rows hc base hb 74 7 (by decide) hw8
    [4,6,12,8,2,6,13] forced.q74
  have q74 : (Q rows base 74).take 8=[4,6,12,8,2,6,13,u74] := ext74.1
  have ext75 := actual_extend width rows hc base hb 75 7 (by decide) hw8
    [10,10,9,11,10,8,10] forced.q75
  have q75 : (Q rows base 75).take 8=[10,10,9,11,10,8,10,v75] := ext75.1
  obtain ⟨F70,F70cut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change F70.val=H rows base 70 9 at F70cut
  change (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) F70.val).take 9 at out70
  obtain ⟨F71,F71cut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change F71.val=H rows base 71 9 at F71cut
  change (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) F71.val).take 9 at out71
  obtain ⟨F72,F72cut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 9 (by decide) hw9 8 (by decide)
  change F72.val=H rows base 72 9 at F72cut
  change (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) F72.val).take 8 at out72
  obtain ⟨F73,F73cut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  change F73.val=H rows base 73 8 at F73cut
  change (Q rows base 74).take 8=
    (step 73 ((Q rows base 73).take 8) F73.val).take 8 at out73
  obtain ⟨F74,F74cut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  change F74.val=H rows base 74 8 at F74cut
  change (Q rows base 75).take 8=
    (step 74 ((Q rows base 74).take 8) F74.val).take 8 at out74
  obtain ⟨F75,F75cut,out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  change F75.val=H rows base 75 8 at F75cut
  change (Q rows base 76).take 8=
    (step 75 ((Q rows base 75).take 8) F75.val).take 8 at out75
  have image69next : y70=ninth70 x69 F69.val := by
    have out := old.forward69
    rw [old.q69] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image69_ninth x69 F69.val)
  have image70next : z71=ninth71 y70 F70.val := by
    have out := out70
    rw [q70] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image70_ninth y70 F70.val)
  have image71next : w72=ninth72 z71 F71.val := by
    have out := out71
    rw [q71] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image71_ninth z71 F71.val)
  have image72next : t73=eighth73 w72 F72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image72_eighth w72 F72.val)
  have image73next : u74=eighth74 t73 F73.val := by
    have out := out73
    rw [q73] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image73_eighth t73 F73.val)
  have image74next : v75=eighth75 u74 F74.val := by
    have out := out74
    rw [q74] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image74_eighth u74 F74.val)
  have link70 := actual_link width rows hc base hb 70 8 (by decide) hw9
  change H rows base 70 8=(y70+H rows base 70 9)/10 at link70
  rw [←F70cut] at link70
  have gate70 : (y70+F70.val)/10=0 := link70.symm.trans forced.high70_eight
  have link71 := actual_link width rows hc base hb 71 8 (by decide) hw9
  change H rows base 71 8=(z71+H rows base 71 9)/10 at link71
  rw [←F71cut] at link71
  have gate71 : (z71+F71.val)/10=1 := link71.symm.trans forced.high71_eight
  have link72 := actual_link width rows hc base hb 72 8 (by decide) hw9
  change H rows base 72 8=(w72+H rows base 72 9)/10 at link72
  rw [←F72cut] at link72
  have link73 := actual_link width rows hc base hb 73 7 (by decide) hw8
  change H rows base 73 7=(t73+H rows base 73 8)/10 at link73
  rw [←F73cut] at link73
  have gate73 : (t73+F73.val)/10=0 := link73.symm.trans forced.high73_seven
  have link74 := actual_link width rows hc base hb 74 7 (by decide) hw8
  change H rows base 74 7=(u74+H rows base 74 8)/10 at link74
  rw [←F74cut] at link74
  have link75 := actual_link width rows hc base hb 75 7 (by decide) hw8
  change H rows base 75 7=(v75+H rows base 75 8)/10 at link75
  rw [←F75cut] at link75
  have gate75 : (v75+F75.val)/10=0 := link75.symm.trans forced.high75_seven
  have selected := future_ninth_values x69 F69.val y70 F70.val z71 F71.val
    w72 F72.val t73 F73.val u74 F74.val v75 F75.val
    old.upper69 (Nat.le_of_lt_succ F69.isLt) (Nat.le_of_lt_succ F71.isLt)
    (Nat.le_of_lt_succ F72.isLt) (Nat.le_of_lt_succ F73.isLt)
    (Nat.le_of_lt_succ F74.isLt) old.link69 gate70 gate71 gate73 gate75
    image69next image70next image71next image72next image73next image74next
  have preimages := tenth_preimages z67 F67.val p68 F68.val old.bounds.2.1
    (Nat.le_of_lt_succ F67.isLt) old.bounds.2.2.1 (Nat.le_of_lt_succ F68.isLt)
    old.link67 old.image67 (selected.1.symm.trans old.image68)
  have final : z67=14 ∧ F67.val=0 ∧ p68=9 ∧ F68.val=0 := by
    rcases preimages with good | bad
    · exact good
    · have earlier := tenth18_predecessor t66 r66 D66.val u66 F66.val
        old.prior.eighth66_values old.prior.earlier66 old.bounds.1
        (Nat.le_of_lt_succ D66.isLt) (Nat.le_of_lt_succ F66.isLt)
        old.link66 (bad.1.symm.trans old.image66)
      have entry66 : (Q rows base 66).take 10=[11,15,4,5,9,18,p66,t66,8,9] := by
        simpa only [earlier.1,earlier.2.1] using old.q66
      have high66 : H rows base 66 10=1 := old.F66cut.symm.trans earlier.2.2.2
      have high67 : H rows base 67 10=1 := old.F67cut.symm.trans bad.2.1
      exact False.elim (sixty_six_trap_excluded width rows hc base hb
        old.prior.width_ten p66 t66 old.prior.source66_values
        old.prior.eighth66_values entry66 high66 high67)
  exact ⟨y70,z71,w72,t73,u74,v75,F70,F71,F72,F73,F74,F75,{
    prior := old
    forced := forced
    y70value := rfl
    z71value := rfl
    w72value := rfl
    t73value := rfl
    u74value := rfl
    v75value := rfl
    bounds := ⟨ext70.2,ext71.2,ext72.2,ext73.2,ext74.2,ext75.2⟩
    F70cut := F70cut
    q70 := q70
    forward70 := out70
    link70 := gate70
    F71cut := F71cut
    q71 := q71
    forward71 := out71
    link71 := gate71
    F72cut := F72cut
    q72 := q72
    forward72 := out72
    link72 := link72
    F73cut := F73cut
    q73 := q73
    forward73 := out73
    link73 := gate73
    F74cut := F74cut
    q74 := q74
    forward74 := out74
    link74 := link74
    F75cut := F75cut
    q75 := q75
    forward75 := out75
    link75 := gate75
    image69 := image69next
    image70 := image70next
    image71 := image71next
    image72 := image72next
    image73 := image73next
    image74 := image74next
    selected := selected
    preimages := preimages
    source_final := final }⟩

private theorem forced_rows_of_prior (width : Nat) (rows : List (List Nat)) (base : Nat)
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
    (profile : Terminal69EightSeventhSeventeenFuture.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66)
    (eight : (Q rows base 69).getD 6 0=8) :
    Terminal69EightSeventhSeventeenFuture.ForcedRows width rows base := by
  obtain ⟨u70e,v71e,w72e,t73,u74next,v75next,z76,r77next,J70,J71,J72,J73,J74,J75,J76,J77,col⟩ := profile.columns eight
  have source69 := profile.source69 eight
  have n18 : n76=18 := by
    simpa only [col.old_cuts.2.1] using col.incoming.2.2.2.2.1
  have v10 : v77=10 := by
    simpa only [col.old_cuts.2.1] using col.incoming.2.2.2.2.2
  exact {
    width_nine := profile.prior.eight_width_nine eight
    q69_eighth := source69.1
    high69_seven := profile.prior.eight_high69_one eight
    high69_eight := source69.2
    high70_seven := col.high70seven_zero
    high70_eight := col.J70cut.symm.trans col.source.2.1
    high71_seven := profile.prior.eight_high71_zero eight
    high71_eight := col.J71cut.symm.trans col.source.2.2.2
    high73_seven := col.J73cut.symm.trans col.fresh_cuts.1
    high74_six := col.prior.prior.bcut.symm.trans col.old_cuts.1
    high75_six := col.prior.prior.ccut.symm.trans col.old_cuts.2.1
    high75_seven := col.J75cut.symm.trans col.fresh_cuts.2.1
    high76_six := col.prior.prior.prior.acut.symm.trans col.old_cuts.2.2.1
    high77_five := col.prior.prior.prior.bcut.symm.trans col.old_cuts.2.2.2
    high77_six := col.J77cut.symm.trans col.fresh_cuts.2.2
    q70 := by simpa only [col.source.1] using col.q70
    q71 := by simpa only [col.source.2.2.1] using col.q71
    q72 := by simpa only [col.future.1] using col.q72
    q73 := by simpa only [col.future.2.1] using col.q73
    q74 := by simpa only [col.future.2.2.1] using col.q74
    q75 := by simpa only [col.future.2.2.2.1] using col.q75
    q76 := by simpa only [n18,col.future.2.2.2.2.1] using col.q76
    q77 := by simpa only [v10,col.future.2.2.2.2.2] using col.q77 }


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
  prior : Terminal69EightSeventhSeventeenSource.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : (Q rows base 69).getD 6 0=8 →
    ∃ t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new : Nat, ∃ A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,
      FutureProfile width rows base p66 t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75
  values : (Q rows base 69).getD 6 0=8 →
      (Q rows base 67).getD 8 0=10 ∧ H rows base 67 9=1 ∧
        (Q rows base 68).getD 8 0=1 ∧ H rows base 68 8=0 ∧
        (Q rows base 69).getD 7 0=9 ∧ (Q rows base 69).getD 8 0=10 ∧
        H rows base 69 9=0 ∧ (Q rows base 67).getD 9 0=14 ∧ H rows base 67 10=0 ∧
        (Q rows base 68).getD 9 0=9 ∧ H rows base 68 10=0 ∧
        (Q rows base 72).getD 8 0=1 ∧ (Q rows base 73).getD 7 0=9 ∧ H rows base 73 8=0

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
    (old : Terminal69EightSeventhSeventeenSource.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have future := old.prior
  have high := future.prior
  have refined := high.prior.prior.prior
  have root := refined.prior
  have pvalues : p66=1 ∨ p66=10 := refined.source_ports.elim
    (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  have columns : (Q rows base 69).getD 6 0=8 →
      ∃ t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new : Nat, ∃ A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,
        FutureProfile width rows base p66 t66 r66 m67 n68new u66 z67 p68next x69 y70new z71new w72new t73new u74new v75new A66 D66 B67 C68 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68old,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70,J71,hi⟩ :=
      high.columns eight
    have s3 : s67=3 := hi.source.svalue.trans (old.source67_three eight)
    have e8 : e68=8 := hi.source.evalue.trans (old.source68_eight eight)
    have entry67 : (Q rows base 67).take 8=[11,8,10,9,15,8,10,3] := by
      simpa only [s3] using hi.source.q67
    have entry68 : (Q rows base 68).take 8=[3,18,1,0,11,18,0,8] := by
      simpa only [e8] using hi.source.q68
    have old69 := future.source69 eight
    obtain ⟨t66,r66,m67,n68new,A66,D66,B67,C68,ninth⟩ :=
      profile_ninth_columns width rows hc base hb hi.source.width_nine p66 pvalues
        root.columns.q66 entry67 entry68 (old.source67_cut_one eight) old69.1 old69.2
    have r9 : r69=9 := hi.rvalue.trans ninth.selected.2.2.2
    have entry69 : (Q rows base 69).take 8=[12,10,1,2,11,9,8,9] := by
      simpa only [r9] using hi.q69
    obtain ⟨u66,z67,p68next,x69,F66,F67,F68,F69,tenth⟩ :=
      profile_tenth_columns width rows hc base hb p66 t66 r66 m67 n68new
        A66 D66 B67 C68 ninth entry69
    have forced := forced_rows_of_prior width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 future eight
    obtain ⟨y70new,z71new,w72new,t73new,u74new,v75new,F70,F71,F72,F73,F74,F75,joined⟩ :=
      profile_future_columns width rows hc base hb p66 t66 r66 m67 n68new
        u66 z67 p68next x69 A66 D66 B67 C68 F66 F67 F68 F69 tenth forced
    exact ⟨t66,r66,m67,n68new,u66,z67,p68next,x69,y70new,z71new,w72new,t73new,u74new,v75new,A66,D66,B67,C68,F66,F67,F68,F69,F70,F71,F72,F73,F74,F75,joined⟩
  have values : (Q rows base 69).getD 6 0=8 →
      (Q rows base 67).getD 8 0=10 ∧ H rows base 67 9=1 ∧
        (Q rows base 68).getD 8 0=1 ∧ H rows base 68 8=0 ∧
        (Q rows base 69).getD 7 0=9 ∧ (Q rows base 69).getD 8 0=10 ∧
        H rows base 69 9=0 ∧ (Q rows base 67).getD 9 0=14 ∧ H rows base 67 10=0 ∧
        (Q rows base 68).getD 9 0=9 ∧ H rows base 68 10=0 ∧
        (Q rows base 72).getD 8 0=1 ∧ (Q rows base 73).getD 7 0=9 ∧ H rows base 73 8=0 := by
    intro eight
    obtain ⟨t66,r66,m67,n68new,u66,z67,p68next,x69,y70new,z71new,w72new,t73new,u74new,v75new,A66,D66,B67,C68,F66,F67,F68,F69,F70,F71,F72,F73,F74,F75,col⟩ := columns eight
    rcases col.prior.prior.selected with ⟨m10,b1,n1,v9⟩
    rcases col.selected with ⟨x10,a0,y0,z10,c1,w1,t9,e0,u9⟩
    rcases col.source_final with ⟨z14,f0,p9,h0⟩
    exact ⟨col.prior.prior.mvalue.symm.trans m10,
      col.prior.prior.B67cut.symm.trans b1,
      col.prior.prior.nvalue.symm.trans n1,col.prior.prior.low68_eight,v9,
      col.prior.xvalue.symm.trans x10,col.prior.F69cut.symm.trans a0,
      col.prior.zvalue.symm.trans z14,col.prior.F67cut.symm.trans f0,
      col.prior.pvalue.symm.trans p9,col.prior.F68cut.symm.trans h0,
      col.w72value.symm.trans w1,col.t73value.symm.trans t9,col.F73cut.symm.trans e0⟩
  exact { prior := old, columns := columns, values := values }

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_profile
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
    Terminal69EightSeventhSeventeenSource.caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_source_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=8 →
      (Q rows base 67).getD 8 0=10 ∧ H rows base 67 9=1 ∧
        (Q rows base 68).getD 8 0=1 ∧ H rows base 68 8=0 ∧
        (Q rows base 69).getD 7 0=9 ∧ (Q rows base 69).getD 8 0=10 ∧
        H rows base 69 9=0 ∧ (Q rows base 67).getD 9 0=14 ∧ H rows base 67 10=0 ∧
        (Q rows base 68).getD 9 0=9 ∧ H rows base 68 10=0 ∧
        (Q rows base 72).getD 8 0=1 ∧ (Q rows base 73).getD 7 0=9 ∧ H rows base 73 8=0 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.values

#print axioms profile_ninth_columns
#print axioms profile_tenth_columns
#print axioms sixty_six_trap_excluded
#print axioms profile_future_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_values
end W20ScalarT240.Terminal69EightSeventhSeventeenNinth
