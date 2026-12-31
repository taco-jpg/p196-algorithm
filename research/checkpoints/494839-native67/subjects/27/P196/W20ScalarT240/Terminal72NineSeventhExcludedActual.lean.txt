import P196.W20ScalarT240.Terminal72NineSeventhExcludedAlgebra
import P196.W20ScalarT240.Terminal69NineSeventhFourNineExcludedActual

namespace W20ScalarT240.Terminal72NineSeventhExcluded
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
private abbrev actual_edge := p196SeventySixOneNextEdge

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

structure NineColumnProfile (width : Nat) (rows : List (List Nat))
    (base n73 u74s v75s r72 r73 r74 r75 : Nat)
    (C72 A73 U74 V75 J72 J73 J74 J75 : Fin 2) : Prop where
  width_eight : 8≤width
  r72value : r72=(Q rows base 72).getD 7 0
  r73value : r73=(Q rows base 73).getD 6 0
  r74value : r74=(Q rows base 74).getD 6 0
  r75value : r75=(Q rows base 75).getD 6 0
  bounds : r72≤18 ∧ r73≤18 ∧ r74≤18 ∧ r75≤18
  C72cut : C72.val=H rows base 72 7
  A73cut : A73.val=H rows base 73 6
  U74cut : U74.val=H rows base 74 6
  V75cut : V75.val=H rows base 75 6
  J72cut : J72.val=H rows base 72 8
  J73cut : J73.val=H rows base 73 7
  J74cut : J74.val=H rows base 74 7
  J75cut : J75.val=H rows base 75 7
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,9,r72]
  q73 : (Q rows base 73).take 7=[11,12,15,13,10,n73,r73]
  q74 : (Q rows base 74).take 7=[4,6,12,8,2,u74s,r74]
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,v75s,r75]
  forward72 : (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7
  forward73 : (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7
  forward74 : (Q rows base 75).take 7=
    (step 74 ((Q rows base 74).take 7) J74.val).take 7
  forward75 : (Q rows base 76).take 7=
    (step 75 ((Q rows base 75).take 7) J75.val).take 7
  link72 : C72.val=(r72+J72.val)/10
  link73 : A73.val=(r73+J73.val)/10
  link74 : U74.val=(r74+J74.val)/10
  link75 : V75.val=(r75+J75.val)/10
  incoming_cuts : A73.val=C72.val
  n73_values : n73=13 ∨ n73=14
  zero_port : C72.val=0 → n73=13 ∧ u74s=7 ∧ v75s=9 ∧ V75.val=0
  image72 : r73=Terminal69NineSeventhFourNineExcluded.seventh73 r72 C72.val
  image73 : r74=seventh74 r73 J73.val
  image74_zero : C72.val=0 → r75=seventh75 r74 J74.val

theorem profile_nine_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72)
    (nine : p72=9) :
    ∃ r72 r73 r74 r75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
      NineColumnProfile width rows base n73 u74s v75s r72 r73 r74 r75
        C72 A73 U74 V75 J72 J73 J74 J75 := by
  have hw7 : 7≤width := by omega
  have ports := incoming_nine_ports n73 u74s v75s n76 v77
    A73.val V75.val A76.val C72.val (Nat.le_of_lt_succ C72.isLt)
    (by simpa only [nine] using old.image) old.selected
  have q72nine : (Q rows base 72).take 7=[7,13,8,16,15,4,9] := by
    simpa only [nine] using old.q72
  let r72 := (Q rows base 72).getD 7 0
  let r73 := (Q rows base 73).getD 6 0
  let r74 := (Q rows base 74).getD 6 0
  let r75 := (Q rows base 75).getD 6 0
  have ext72 := actual_extend width rows hc base hb 72 7 (by decide) hw8
    [7,13,8,16,15,4,9] q72nine
  have ext73 := actual_extend width rows hc base hb 73 6 (by decide) hw7
    [11,12,15,13,10,n73] old.prior.q73
  have ext74 := actual_extend width rows hc base hb 74 6 (by decide) hw7
    [4,6,12,8,2,u74s] old.prior.q74
  have ext75 := actual_extend width rows hc base hb 75 6 (by decide) hw7
    [10,10,9,11,10,v75s] old.prior.q75
  have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,9,r72] := ext72.1
  have q73 : (Q rows base 73).take 7=[11,12,15,13,10,n73,r73] := ext73.1
  have q74 : (Q rows base 74).take 7=[4,6,12,8,2,u74s,r74] := ext74.1
  have q75 : (Q rows base 75).take 7=[10,10,9,11,10,v75s,r75] := ext75.1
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
  have link72 := actual_link width rows hc base hb 72 7 (by decide) hw8
  change H rows base 72 7=(r72+H rows base 72 8)/10 at link72
  rw [←old.new_cut,←J72cut] at link72
  have link73 := actual_link width rows hc base hb 73 6 (by decide) hw7
  change H rows base 73 6=(r73+H rows base 73 7)/10 at link73
  rw [←old.prior.acut,←J73cut] at link73
  have link74 := actual_link width rows hc base hb 74 6 (by decide) hw7
  change H rows base 74 6=(r74+H rows base 74 7)/10 at link74
  rw [←old.prior.bcut,←J74cut] at link74
  have link75 := actual_link width rows hc base hb 75 6 (by decide) hw7
  change H rows base 75 6=(r75+H rows base 75 7)/10 at link75
  rw [←old.prior.ccut,←J75cut] at link75
  have image72next : r73=Terminal69NineSeventhFourNineExcluded.seventh73 r72 C72.val := by
    have out := out72
    rw [q72] at out
    have result := (image_value _ _ 7 6 (by decide) out).trans
      (Terminal69NineSeventhFourNineExcluded.image72 r72 J72.val)
    simpa only [←link72] using result
  have image73next : r74=seventh74 r73 J73.val := by
    have out := out73
    rw [q73] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image73 n73 r73 J73.val ports.1)
  have image74zero : C72.val=0 → r75=seventh75 r74 J74.val := by
    intro zero
    have u7 : u74s=7 := (ports.2.2 zero).2.1
    have out := out74
    rw [q74,u7] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image74_seven r74 J74.val ext74.2 (Nat.le_of_lt_succ J74.isLt))
  exact ⟨r72,r73,r74,r75,J72,J73,J74,J75,{
    width_eight := hw8
    r72value := rfl
    r73value := rfl
    r74value := rfl
    r75value := rfl
    bounds := ⟨ext72.2,ext73.2,ext74.2,ext75.2⟩
    C72cut := old.new_cut
    A73cut := old.prior.acut
    U74cut := old.prior.bcut
    V75cut := old.prior.ccut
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
    incoming_cuts := ports.2.1
    n73_values := ports.1
    zero_port := ports.2.2
    image72 := image72next
    image73 := image73next
    image74_zero := image74zero }⟩

theorem nine_columns_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n73 u74s v75s r72 r73 r74 r75 : Nat)
    (C72 A73 U74 V75 J72 J73 J74 J75 : Fin 2)
    (col : NineColumnProfile width rows base n73 u74s v75s r72 r73 r74 r75
      C72 A73 U74 V75 J72 J73 J74 J75) : False := by
  by_cases zero : C72.val=0
  · have zero73 : A73.val=0 := col.incoming_cuts.trans zero
    have zero75 : V75.val=0 := (col.zero_port zero).2.2.2
    exact zero_columns_impossible r72 r73 r74 r75 J72.val J73.val J74.val J75.val
      (col.link72.symm.trans zero)
      (by simpa only [zero] using col.image72)
      (col.link73.symm.trans zero73)
      col.image73 (col.image74_zero zero) (col.link75.symm.trans zero75)
  · have bound : C72.val≤1 := Nat.le_of_lt_succ C72.isLt
    have one : C72.val=1 := by omega
    have J72bound : J72.val≤1 := Nat.le_of_lt_succ J72.isLt
    have source_link := col.link72
    have positive : 1≤r72 := by omega
    have target_link : C72.val=(r73+J73.val)/10 :=
      col.incoming_cuts.symm.trans col.link73
    have trap := Terminal69NineSeventhFourNineExcluded.moving_forces_trap
      r72 r73 J72.val J73.val C72.val col.bounds.1 J72bound
      (Nat.le_of_lt_succ J73.isLt) bound positive col.link72 col.image72 target_link
    have literal72 : (Q rows base 72).take 8=[7,13,8,16,15,4,9,9] := by
      simpa only [trap.2.1] using col.q72
    have value72 : (Q rows base 72).getD 7 0=9 :=
      col.r72value.symm.trans trap.2.1
    have high72 : H rows base 72 8=1 := col.J72cut.symm.trans trap.2.2.1
    have high73 : H rows base 73 7=1 := col.J73cut.symm.trans trap.2.2.2
    have low72 : lowCarryAt (Q rows base 72)
        (leftLow (base+72) (cut (base+72))) 8=0 := by
      change (norm ((Q rows base 72).take 8) (leftLow (base+72) (cut (base+72)))).2=0
      rw [literal72]
      exact Terminal69NineSeventhFourNineExcluded.low72_eight _ (leftLow_le_one _ _)
    have ports72 := edge_ports width (base+72) _ _
      (actual_edge width rows hc (base+72) (by omega))
    have len72 : (Q rows base 72).length=width := ports72.1
    have previous : highDigitAt (Q rows base 72) (scalarCarry (base+72)) (8-1)=0 := by
      change highDigitAt (Q rows base 72) (scalarCarry (base+72)) 7=0
      rw [highDigitAt_eq _ _ 7 (by rw [len72]; have hw := col.width_eight; omega)]
      change ((Q rows base 72).getD 7 0+H rows base 72 8)%10=0
      rw [value72,high72]
    have before : base+72-1=base+71 := by omega
    have next71 : (base+71+1)%240=base+72 := by omega
    have next72 : (base+72+1)%240=base+73 := by omega
    have edge71 : edgeB width (base+72-1) (Q rows base 71) (Q rows base 72)=true := by
      simpa only [Q,before,next71] using
        actual_edge width rows hc (base+71) (by omega)
    have edge72 : edgeB width (base+72) (Q rows base 72) (Q rows base 73)=true := by
      simpa only [Q,next72] using
        actual_edge width rows hc (base+72) (by omega)
    exact MovingColumnTrap.moving_no_trap width (base+72)
      (Q rows base 71) (Q rows base 72) (Q rows base 73) edge71 edge72
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      8 (by decide) col.width_eight low72 high72
      (by simpa only [H,next72] using high73) previous

structure SixColumnProfile (width : Nat) (rows : List (List Nat))
    (base p70 p71 p72 n73 u74s v75s n76 v77 : Nat)
    (A73 V75 K69 K70 K71 : Fin 2) : Prop where
  width_seven : 7≤width
  p70value : p70=(Q rows base 70).getD 6 0
  p71value : p71=(Q rows base 71).getD 6 0
  p72value : p72=(Q rows base 72).getD 6 0
  bounds : p70≤18 ∧ p71≤18
  K69cut : K69.val=H rows base 69 7
  K70cut : K70.val=H rows base 70 7
  K71cut : K71.val=H rows base 71 7
  q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,6]
  q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,p70]
  q71 : (Q rows base 71).take 7=[13,6,4,8,7,12,p71]
  forward69 : (Q rows base 70).take 7=
    (step 69 ((Q rows base 69).take 7) K69.val).take 7
  forward70 : (Q rows base 71).take 7=
    (step 70 ((Q rows base 70).take 7) K70.val).take 7
  forward71 : (Q rows base 72).take 7=
    (step 71 ((Q rows base 71).take 7) K71.val).take 7
  image69 : p70=13+K69.val
  image70 : p71=3+K69.val
  image71 : p72=7+2*K69.val+K71.val
  predecessor_port : K69.val=0 ∧ K71.val=1 ∧ p72=8
  following_port : p70=13 ∧ p71=3 ∧ n73=12 ∧ A73.val=1 ∧
    u74s=6 ∧ v75s=8 ∧ n76=17+V75.val ∧ v77=9+V75.val

theorem profile_six_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9])
    (entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9])
    (entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12])
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72)
    (not_nine : p72≠9) (six : (Q rows base 69).getD 6 0=6) :
    ∃ p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
      SixColumnProfile width rows base p70 p71 p72 n73 u74s v75s n76 v77
        A73 V75 K69 K70 K71 := by
  let p70 := (Q rows base 70).getD 6 0
  let p71 := (Q rows base 71).getD 6 0
  have ext69 := actual_extend width rows hc base hb 69 6 (by decide) hw7
    [12,10,1,2,11,9] entry69
  have ext70 := actual_extend width rows hc base hb 70 6 (by decide) hw7
    [5,1,3,5,2,9] entry70
  have ext71 := actual_extend width rows hc base hb 71 6 (by decide) hw7
    [13,6,4,8,7,12] entry71
  have q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,6] := by
    simpa only [six] using ext69.1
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
  have image69next : p70=13+K69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image69_six K69.val (Nat.le_of_lt_succ K69.isLt))
  have image70next : p71=3+K69.val := by
    have out := out70
    rw [q70,image69next] at out
    exact (image_value _ _ 7 6 (by decide) out).trans
      (image70_six K69.val K70.val
        (Nat.le_of_lt_succ K69.isLt) (Nat.le_of_lt_succ K70.isLt))
  have image71next : p72=7+2*K69.val+K71.val := by
    have out := out71
    rw [q71,image70next] at out
    exact old.pvalue.trans ((image_value _ _ 7 6 (by decide) out).trans
      (image71_six K69.val K71.val
        (Nat.le_of_lt_succ K69.isLt) (Nat.le_of_lt_succ K71.isLt)))
  have predecessor := six_predecessor_port K69.val K71.val p72
    (Nat.le_of_lt_succ K69.isLt) (Nat.le_of_lt_succ K71.isLt)
    image71next old.predecessor_values not_nine
  have following := incoming_eight_port n73 u74s v75s n76 v77
    A73.val V75.val A76.val C72.val (Nat.le_of_lt_succ C72.isLt)
    (by simpa only [predecessor.2.2] using old.image) old.selected
  have p70thirteen : p70=13 := by omega
  have p71three : p71=3 := by omega
  exact ⟨p70,p71,K69,K70,K71,{
    width_seven := hw7
    p70value := rfl
    p71value := rfl
    p72value := old.pvalue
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
    predecessor_port := predecessor
    following_port := ⟨p70thirteen,p71three,following⟩ }⟩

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
  p72value : p72=(Q rows base 72).getD 6 0
  n73value : n73=(Q rows base 73).getD 5 0
  A73cut : A73.val=H rows base 73 6
  nine_columns : p72=9 →
    ∃ r72 r73 r74 r75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
      NineColumnProfile width rows base n73 u74s v75s r72 r73 r74 r75
        C72 A73 U74 V75 J72 J73 J74 J75
  seventh72_ne_nine : p72≠9
  sixth73_ne_fourteen : n73≠14
  predecessor_values : p72∈[6,8,15,17,18]
  source_values : n73∈[10,12,13]
  six_columns : (Q rows base 69).getD 6 0=6 →
    ∃ p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
      SixColumnProfile width rows base p70 p71 p72 n73 u74s v75s n76 v77
        A73 V75 K69 K70 K71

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
  have incoming := root.prior.prior.columns
  have col := root.prior.columns.prior
  have oldNext := root.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight
  have hw7 : 7≤width := by omega
  have nine_columns : p72=9 →
      ∃ r72 r73 r74 r75 : Nat, ∃ J72 J73 J74 J75 : Fin 2,
        NineColumnProfile width rows base n73 u74s v75s r72 r73 r74 r75
          C72 A73 U74 V75 J72 J73 J74 J75 := by
    intro nine
    exact profile_nine_columns width rows hc base hb hw8
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72 incoming nine
  have not_nine : p72≠9 := by
    intro nine
    obtain ⟨r72,r73,r74,r75,J72,J73,J74,J75,newcol⟩ := nine_columns nine
    exact nine_columns_impossible width rows hc base hb
      n73 u74s v75s r72 r73 r74 r75 C72 A73 U74 V75 J72 J73 J74 J75 newcol
  have not_fourteen : n73≠14 :=
    source_fourteen_excluded p72 C72.val n73 incoming.predecessor not_nine
  have pvalues : p72∈[6,8,15,17,18] := by
    have old_values := incoming.predecessor_values
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old_values ⊢
    omega
  have nvalues : n73∈[10,12,13] := by
    have old_values := incoming.source_values
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old_values ⊢
    omega
  have s9 : s69=9 := root.prior.columns.s69_nine
  have u9 : u70=9 := col.selected.2.2.1
  have v12 : v71=12 := col.selected.2.2.2.2.1
  have entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9] := by
    simpa only [s9] using col.q69
  have entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9] := by
    simpa only [u9] using col.q70
  have entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12] := by
    simpa only [v12] using col.q71
  have six_columns : (Q rows base 69).getD 6 0=6 →
      ∃ p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
        SixColumnProfile width rows base p70 p71 p72 n73 u74s v75s n76 v77
          A73 V75 K69 K70 K71 := by
    intro six
    exact profile_six_columns width rows hc base hb hw7 entry69 entry70 entry71
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72 incoming not_nine six
  exact {
    prior := old
    p72value := incoming.pvalue
    n73value := incoming.prior.xvalue
    A73cut := incoming.prior.acut
    nine_columns := nine_columns
    seventh72_ne_nine := not_nine
    sixth73_ne_fourteen := not_fourteen
    predecessor_values := pvalues
    source_values := nvalues
    six_columns := six_columns }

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

theorem caps_phase57_five_seventeen_four69two_late_nine_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 72).getD 6 0≠9 ∧ (Q rows base 73).getD 5 0≠14 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh72_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  constructor
  · intro nine
    exact profile.seventh72_ne_nine (profile.p72value.trans nine)
  · intro fourteen
    exact profile.sixth73_ne_fourteen (profile.n73value.trans fourteen)

theorem caps_phase57_five_seventeen_four69two_late_refined_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 72).getD 6 0∈[6,8,15,17,18] ∧
      (Q rows base 73).getD 5 0∈[10,12,13] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh72_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact ⟨by simpa only [profile.p72value] using profile.predecessor_values,
    by simpa only [profile.n73value] using profile.source_values⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_six_port
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=6 →
      (Q rows base 70).getD 6 0=13 ∧ (Q rows base 71).getD 6 0=3 ∧
      (Q rows base 72).getD 6 0=8 ∧ (Q rows base 73).getD 5 0=12 ∧
      H rows base 69 7=0 ∧ H rows base 71 7=1 ∧ H rows base 73 6=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh72_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  intro six
  obtain ⟨p70,p71,K69,K70,K71,col⟩ := profile.six_columns six
  exact ⟨col.p70value.symm.trans col.following_port.1,
    col.p71value.symm.trans col.following_port.2.1,
    col.p72value.symm.trans col.predecessor_port.2.2,
    profile.n73value.symm.trans col.following_port.2.2.1,
    col.K69cut.symm.trans col.predecessor_port.1,
    col.K71cut.symm.trans col.predecessor_port.2.1,
    profile.A73cut.symm.trans col.following_port.2.2.2.1⟩

#print axioms profile_nine_columns
#print axioms nine_columns_impossible
#print axioms profile_six_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh72_refined_profile
#print axioms caps_phase57_five_seventeen_four69two_late_nine_fourteen_excluded
#print axioms caps_phase57_five_seventeen_four69two_late_refined_values
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_port
end W20ScalarT240.Terminal72NineSeventhExcluded
