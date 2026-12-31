import P196.W20ScalarT240.Terminal69SixSeventhSevenNinthAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhNinthAncestryActual
import P196.W20ScalarT240.Terminal69SixSeventhFuturePortsActual

namespace W20ScalarT240.Terminal69SixSeventhSevenNinth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  Terminal69SixSeventhColumnRefined.Q rows base s
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  Terminal69SixSeventhColumnRefined.H rows base s i

private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

structure IncomingColumns (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x67 y68 r69 : Nat) (A67 B68 : Fin 2) : Prop where
  width_ten : 10≤width
  xvalue : x67=(Q rows base 67).getD 9 0
  yvalue : y68=(Q rows base 68).getD 9 0
  rvalue : r69=(Q rows base 69).getD 8 0
  bounds : x67≤18 ∧ y68≤17 ∧ r69≤10
  old67 : H rows base 67 9=1
  Acut : A67.val=H rows base 67 10
  Bcut : B68.val=H rows base 68 10
  q67 : (Q rows base 67).take 10=[11,8,10,9,15,8,10,7,5,x67]
  q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,15,11,y68]
  forward67 : (Q rows base 68).take 10=
    (step 67 ((Q rows base 67).take 10) A67.val).take 10
  forward68 : (Q rows base 69).take 9=
    (step 68 ((Q rows base 68).take 10) B68.val).take 9
  link67 : H rows base 67 9=(x67+A67.val)/10
  link68 : H rows base 68 9=(y68+B68.val)/10
  image67 : y68=tenth68 x67 A67.val
  image68 : r69=ninth69 y68 B68.val

theorem profile_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw9 : 9≤width)
    (entry67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,7,5])
    (entry68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,15,11])
    (old67 : H rows base 67 9=1) :
    ∃ x67 y68 r69 : Nat, ∃ A67 B68 : Fin 2,
      IncomingColumns width rows base x67 y68 r69 A67 B68 := by
  have hw10 : 10≤width := by
    by_cases enough : 10≤width
    · exact enough
    · have w9 : width=9 := by omega
      have value67 := take_value (Q rows base 67) _ 9 8 (by decide) entry67
      change (Q rows base 67).getD 8 0=5 at value67
      have tail := caps_scalar_tail width rows hc (base+67) (by omega)
      change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail
      rw [w9] at tail
      change (Q rows base 67).getD 8 0=scalar (base+67) at tail
      exact False.elim ((scalar67_not_five base hb) (value67.symm.trans tail))
  let x67 := (Q rows base 67).getD 9 0
  let y68 := (Q rows base 68).getD 9 0
  let r69 := (Q rows base 69).getD 8 0
  have ext67 := actual_extend width rows hc base hb 67 9 (by decide) hw10
    [11,8,10,9,15,8,10,7,5] entry67
  have ext68 := actual_extend width rows hc base hb 68 9 (by decide) hw10
    [3,18,1,0,11,18,0,15,11] entry68
  have q67 : (Q rows base 67).take 10=[11,8,10,9,15,8,10,7,5,x67] := ext67.1
  have q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,15,11,y68] := ext68.1
  obtain ⟨A67,Acut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 10 (by decide) hw10 10 (by decide)
  obtain ⟨B68,Bcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 10 (by decide) hw10 9 (by decide)
  change A67.val=H rows base 67 10 at Acut
  change B68.val=H rows base 68 10 at Bcut
  change (Q rows base 68).take 10=
    (step 67 ((Q rows base 67).take 10) A67.val).take 10 at out67
  change (Q rows base 69).take 9=
    (step 68 ((Q rows base 68).take 10) B68.val).take 9 at out68
  have link67 := actual_link width rows hc base hb 67 9 (by decide) hw10
  change H rows base 67 9=(x67+H rows base 67 10)/10 at link67
  rw [←Acut] at link67
  have link68 := actual_link width rows hc base hb 68 9 (by decide) hw10
  change H rows base 68 9=(y68+H rows base 68 10)/10 at link68
  rw [←Bcut] at link68
  have image67next : y68=tenth68 x67 A67.val := by
    have out := out67
    rw [q67] at out
    exact (image_value _ _ 10 9 (by decide) out).trans (image67_tenth x67 A67.val)
  have image68next : r69=ninth69 y68 B68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image68_ninth y68 B68.val)
  have upper := incoming_upper x67 A67.val y68 B68.val r69 ext67.2
    (Nat.le_of_lt_succ A67.isLt) (Nat.le_of_lt_succ B68.isLt)
    (link67.symm.trans old67) image67next image68next
  exact ⟨x67,y68,r69,A67,B68,{
    width_ten := hw10
    xvalue := rfl
    yvalue := rfl
    rvalue := rfl
    bounds := ⟨ext67.2,upper.1,upper.2⟩
    old67 := old67
    Acut := Acut
    Bcut := Bcut
    q67 := q67
    q68 := q68
    forward67 := out67
    forward68 := out68
    link67 := link67
    link68 := link68
    image67 := image67next
    image68 := image68next }⟩

structure TwelveColumns (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x69 y70 z71 w72 t73 : Nat) (A69 B70 C71 D72 E73 : Fin 2) : Prop where
  width_nine : 9≤width
  xvalue : x69=(Q rows base 69).getD 8 0
  yvalue : y70=(Q rows base 70).getD 8 0
  zvalue : z71=(Q rows base 71).getD 8 0
  wvalue : w72=(Q rows base 72).getD 8 0
  tvalue : t73=(Q rows base 73).getD 7 0
  bounds : x69≤18 ∧ y70≤18 ∧ z71≤18 ∧ w72≤18 ∧ t73≤18
  Acut : A69.val=H rows base 69 9
  Bcut : B70.val=H rows base 70 9
  Ccut : C71.val=H rows base 71 9
  Dcut : D72.val=H rows base 72 9
  Ecut : E73.val=H rows base 73 8
  old69 : H rows base 69 8=1
  old71 : H rows base 71 8=1
  old73 : H rows base 73 7=1
  q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,6,8,x69]
  q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,13,17,y70]
  q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,3,12,z71]
  q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,8,5,w72]
  q73 : (Q rows base 73).take 8=[11,12,15,13,10,12,13,t73]
  forward69 : (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) A69.val).take 9
  forward70 : (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) B70.val).take 9
  forward71 : (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) C71.val).take 9
  forward72 : (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) D72.val).take 8
  forward73 : (Q rows base 74).take 8=
    (step 73 ((Q rows base 73).take 8) E73.val).take 8
  link69 : H rows base 69 8=(x69+A69.val)/10
  link70 : H rows base 70 8=(y70+B70.val)/10
  link71 : H rows base 71 8=(z71+C71.val)/10
  link72 : H rows base 72 8=(w72+D72.val)/10
  link73 : H rows base 73 7=(t73+E73.val)/10
  image69 : y70=ninth70 x69 A69.val
  image70 : z71=ninth71 y70 B70.val
  image71 : w72=ninth72 z71 C71.val
  image72 : t73=eighth73 w72 D72.val

theorem profile_twelve_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,8])
    (entry70 : (Q rows base 70).take 8=[5,1,3,5,2,9,13,17])
    (entry71 : (Q rows base 71).take 8=[13,6,4,8,7,12,3,12])
    (entry72 : (Q rows base 72).take 8=[7,13,8,16,15,4,8,5])
    (entry73 : (Q rows base 73).take 7=[11,12,15,13,10,12,13])
    (old69 : H rows base 69 8=1)
    (old71 : H rows base 71 8=1)
    (old73 : H rows base 73 7=1) :
    ∃ x69 y70 z71 w72 t73 : Nat, ∃ A69 B70 C71 D72 E73 : Fin 2,
      TwelveColumns width rows base x69 y70 z71 w72 t73 A69 B70 C71 D72 E73 := by
  have hw8 : 8≤width := by omega
  let x69 := (Q rows base 69).getD 8 0
  let y70 := (Q rows base 70).getD 8 0
  let z71 := (Q rows base 71).getD 8 0
  let w72 := (Q rows base 72).getD 8 0
  let t73 := (Q rows base 73).getD 7 0
  have ext69 := actual_extend width rows hc base hb 69 8 (by decide) hw9
    [12,10,1,2,11,9,6,8] entry69
  have q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,6,8,x69] := ext69.1
  have ext70 := actual_extend width rows hc base hb 70 8 (by decide) hw9
    [5,1,3,5,2,9,13,17] entry70
  have q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,13,17,y70] := ext70.1
  have ext71 := actual_extend width rows hc base hb 71 8 (by decide) hw9
    [13,6,4,8,7,12,3,12] entry71
  have q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,3,12,z71] := ext71.1
  have ext72 := actual_extend width rows hc base hb 72 8 (by decide) hw9
    [7,13,8,16,15,4,8,5] entry72
  have q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,8,5,w72] := ext72.1
  have ext73 := actual_extend width rows hc base hb 73 7 (by decide) hw8
    [11,12,15,13,10,12,13] entry73
  have q73 : (Q rows base 73).take 8=[11,12,15,13,10,12,13,t73] := ext73.1
  obtain ⟨A69,Acut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change A69.val=H rows base 69 9 at Acut
  change (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) A69.val).take 9 at out69
  obtain ⟨B70,Bcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change B70.val=H rows base 70 9 at Bcut
  change (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) B70.val).take 9 at out70
  obtain ⟨C71,Ccut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change C71.val=H rows base 71 9 at Ccut
  change (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) C71.val).take 9 at out71
  obtain ⟨D72,Dcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 9 (by decide) hw9 8 (by decide)
  change D72.val=H rows base 72 9 at Dcut
  change (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) D72.val).take 8 at out72
  obtain ⟨E73,Ecut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  change E73.val=H rows base 73 8 at Ecut
  change (Q rows base 74).take 8=
    (step 73 ((Q rows base 73).take 8) E73.val).take 8 at out73
  have link69 := actual_link width rows hc base hb 69 8 (by decide) hw9
  change H rows base 69 8=(x69+H rows base 69 9)/10 at link69
  rw [←Acut] at link69
  have link70 := actual_link width rows hc base hb 70 8 (by decide) hw9
  change H rows base 70 8=(y70+H rows base 70 9)/10 at link70
  rw [←Bcut] at link70
  have link71 := actual_link width rows hc base hb 71 8 (by decide) hw9
  change H rows base 71 8=(z71+H rows base 71 9)/10 at link71
  rw [←Ccut] at link71
  have link72 := actual_link width rows hc base hb 72 8 (by decide) hw9
  change H rows base 72 8=(w72+H rows base 72 9)/10 at link72
  rw [←Dcut] at link72
  have link73 := actual_link width rows hc base hb 73 7 (by decide) hw8
  change H rows base 73 7=(t73+H rows base 73 8)/10 at link73
  rw [←Ecut] at link73
  have image69next : y70=ninth70 x69 A69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image69_ninth x69 A69.val)
  have image70next : z71=ninth71 y70 B70.val := by
    have out := out70
    rw [q70] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image70_ninth y70 B70.val)
  have image71next : w72=ninth72 z71 C71.val := by
    have out := out71
    rw [q71] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image71_ninth z71 C71.val)
  have image72next : t73=eighth73 w72 D72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image72_eighth w72 D72.val)
  exact ⟨x69,y70,z71,w72,t73,A69,B70,C71,D72,E73,{
    width_nine := hw9
    xvalue := rfl
    yvalue := rfl
    zvalue := rfl
    wvalue := rfl
    tvalue := rfl
    bounds := ⟨ext69.2,ext70.2,ext71.2,ext72.2,ext73.2⟩
    Acut := Acut
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    Ecut := Ecut
    old69 := old69
    old71 := old71
    old73 := old73
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    forward69 := out69
    forward70 := out70
    forward71 := out71
    forward72 := out72
    forward73 := out73
    link69 := link69
    link70 := link70
    link71 := link71
    link72 := link72
    link73 := link73
    image69 := image69next
    image70 := image70next
    image71 := image71next
    image72 := image72next }⟩

theorem twelve_columns_impossible
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x69 y70 z71 w72 t73 : Nat) (A69 B70 C71 D72 E73 : Fin 2)
    (col : TwelveColumns width rows base x69 y70 z71 w72 t73 A69 B70 C71 D72 E73)
    (upper : x69≤10) : False := by
  exact twelve_excluded x69 A69.val y70 B70.val z71 C71.val w72 D72.val t73 E73.val
    upper (Nat.le_of_lt_succ A69.isLt) (Nat.le_of_lt_succ B70.isLt)
    (Nat.le_of_lt_succ C71.isLt) (Nat.le_of_lt_succ D72.isLt)
    (Nat.le_of_lt_succ E73.isLt)
    (col.link69.symm.trans col.old69) (col.link71.symm.trans col.old71)
    (col.link73.symm.trans col.old73)
    col.image69 col.image70 col.image71 col.image72


/-- The source7/eighth8 branch keeps the new incoming column witnesses and
the conditional phase71-twelve columns on the same actual rows. -/
structure BranchProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  incoming : ∃ x67 y68 r69 : Nat, ∃ A67 B68 : Fin 2,
    IncomingColumns width rows base x67 y68 r69 A67 B68
  twelve_columns : (Q rows base 71).getD 7 0=12 →
    ∃ x69 y70 z71 w72 t73 : Nat, ∃ A69 B70 C71 D72 E73 : Fin 2,
      TwelveColumns width rows base x69 y70 z71 w72 t73 A69 B70 C71 D72 E73
  width_ten : 10≤width
  phase69_ninth_upper : (Q rows base 69).getD 8 0≤10
  phase71_not_twelve : (Q rows base 71).getD 7 0≠12
  phase69_cut8_zero : H rows base 69 8=0
  phase70_eighth_sixteen : (Q rows base 70).getD 7 0=16
  phase71_eighth_eleven : (Q rows base 71).getD 7 0=11
  phase75_seventh_values : (Q rows base 75).getD 6 0∈[7,8,9,10]

theorem profile_branch
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (future : Terminal69SixSeventhFuturePorts.FutureColumns width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      u70e v71e w72e t73 u74 v75 z76 r77
      J70 J71 J72 J73 J74 J75 J76 J77)
    (hw9 : 9≤width)
    (entry67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,7,5])
    (entry68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,15,11])
    (old67 : H rows base 67 9=1)
    (entry69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,8])
    (early : Terminal69SixSeventhColumnRefined.EarlyPort 8
      ((Q rows base 70).getD 7 0) ((Q rows base 71).getD 7 0)
      (H rows base 69 8)) : BranchProfile width rows base := by
  obtain ⟨x67,y68,r69,A67,B68,incoming⟩ := profile_incoming
    width rows hc base hb hw9 entry67 entry68 old67
  have upper : (Q rows base 69).getD 8 0≤10 := by
    rw [←incoming.rvalue]
    exact incoming.bounds.2.2
  have conditional : (Q rows base 71).getD 7 0=12 →
      ∃ x69 y70 z71 w72 t73 : Nat, ∃ A69 B70 C71 D72 E73 : Fin 2,
        TwelveColumns width rows base x69 y70 z71 w72 t73 A69 B70 C71 D72 E73 := by
    intro actual_twelve
    have v12 : v71e=12 := future.prior.v71value.trans actual_twelve
    have fields := future.twelve_port v12
    have first := early_eight_twelve ((Q rows base 70).getD 7 0)
      ((Q rows base 71).getD 7 0) (H rows base 69 8) early actual_twelve
    have u17 : u70e=17 := future.prior.u70value.trans first.1
    have q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,13,17] := by
      simpa only [u17] using future.prior.q70
    have q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,3,12] := by
      simpa only [v12] using future.prior.q71
    have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,8,5] := by
      simpa only [fields.2.2.1] using future.prior.q72
    have q73 : (Q rows base 73).take 7=[11,12,15,13,10,12,13] := by
      simpa only [fields.2.2.2.1] using future.prior.q73
    have old71 : H rows base 71 8=1 := future.prior.J71cut.symm.trans fields.1
    have old73 : H rows base 73 7=1 := future.prior.J73cut.symm.trans fields.2.1
    exact profile_twelve_columns width rows hc base hb hw9 entry69
      q70 q71 q72 q73 first.2 old71 old73
  have not_twelve : (Q rows base 71).getD 7 0≠12 := by
    intro actual_twelve
    obtain ⟨x69,y70,z71,w72,t73,A69,B70,C71,D72,E73,col⟩ := conditional actual_twelve
    have xupper : x69≤10 := by
      rw [col.xvalue]
      exact upper
    exact twelve_columns_impossible width rows base
      x69 y70 z71 w72 t73 A69 B70 C71 D72 E73 col xupper
  have refined := early_eight_refined ((Q rows base 70).getD 7 0)
    ((Q rows base 71).getD 7 0) (H rows base 69 8) early not_twelve
  have v11 : v71e=11 := future.prior.v71value.trans refined.2.1
  have last := late_eleven_values v71e J71.val J72.val J73.val
    w72e t73 u74 v75 future.selected v11
  have actual_last : (Q rows base 75).getD 6 0∈[7,8,9,10] := by
    simpa only [future.prior.v75value] using last
  exact {
    incoming := ⟨x67,y68,r69,A67,B68,incoming⟩
    twelve_columns := conditional
    width_ten := incoming.width_ten
    phase69_ninth_upper := upper
    phase71_not_twelve := not_twelve
    phase69_cut8_zero := refined.2.2
    phase70_eighth_sixteen := refined.1
    phase71_eighth_eleven := refined.2.1
    phase75_seventh_values := actual_last }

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
  prior : Terminal69SixSeventhNinthAncestry.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  future : Terminal69SixSeventhFuturePorts.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  seven_eight : (Q rows base 69).getD 6 0=6 →
    (Q rows base 67).getD 7 0=7 →
    (Q rows base 69).getD 7 0=8 → BranchProfile width rows base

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
    (old : Terminal69SixSeventhNinthAncestry.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have future := Terminal69SixSeventhFuturePorts.profile_original
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old.prior
  have seven_eight : (Q rows base 69).getD 6 0=6 →
      (Q rows base 67).getD 7 0=7 →
      (Q rows base 69).getD 7 0=8 → BranchProfile width rows base := by
    intro six seven eight
    obtain ⟨s67,e68,n68,r69,t66,r66,m67,J66,I66,J67,I67,I68,col⟩ := old.columns six
    have s7 : s67=7 := col.svalue.trans seven
    have r8 : r69=8 := col.vvalue.trans eight
    have fields := source_seven_eight s67 m67 I67.val n68 r69 col.selected s7 r8
    have q67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,7,5] := by
      simpa only [s7,fields.1] using col.q67
    have q68 := col.forward67
    rw [q67,fields.2.1,image67_nine] at q68
    change (Q rows base 68).take 9=[3,18,1,0,11,18,0,15,11] at q68
    have high67 : H rows base 67 9=1 := col.I67cut.symm.trans fields.2.1
    obtain ⟨early70,early71,early67,early68,earlyn68,early69,earlyu70,earlyv71,
      ek69,ek70,ek71,ej67,ej68,ei68,ej69,ej70,ej71,earlycol⟩ :=
      old.prior.early_columns six
    have earlyr8 : early69=8 := earlycol.rvalue.trans eight
    have q69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,8] := by
      simpa only [earlyr8] using earlycol.q69
    have early : Terminal69SixSeventhColumnRefined.EarlyPort 8
        ((Q rows base 70).getD 7 0) ((Q rows base 71).getD 7 0)
        (H rows base 69 8) := by
      simpa only [eight] using old.prior.six_early_port six
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,
      j70,j71,j72,j73,j74,j75,j76,j77,futurecol⟩ := future.future_columns six
    exact profile_branch width rows hc base hb n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72
      new70 new71 new72 new73 new74 new75 new76 new77
      j70 j71 j72 j73 j74 j75 j76 j77 futurecol col.width_nine
      q67 q68 high67 q69 early
  exact { prior := old, future := future, seven_eight := seven_eight }

theorem caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_profile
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
    Terminal69SixSeventhNinthAncestry.caps_phase57_five_seventeen_four69two_seventh69_six_ninth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_refinement
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (six : (Q rows base 69).getD 6 0=6)
    (seven : (Q rows base 67).getD 7 0=7)
    (eight : (Q rows base 69).getD 7 0=8) : BranchProfile width rows base := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.seven_eight six seven eight

#print axioms image_value
#print axioms profile_incoming
#print axioms profile_twelve_columns
#print axioms twelve_columns_impossible
#print axioms profile_branch
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_refinement
end W20ScalarT240.Terminal69SixSeventhSevenNinth
