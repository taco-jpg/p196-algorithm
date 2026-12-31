import P196.W20ScalarT240.Terminal69SixSeventhSevenEighthExcludedAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhNinthAncestryActual
import P196.W20ScalarT240.Terminal69SixSeventhFuturePortsActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal69SixSeventhSevenEighthExcluded
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69SixSeventhColumnRefined.Q
abbrev H := Terminal69SixSeventhColumnRefined.H
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

theorem source_width_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw9 : 9≤width)
    (entry : (Q rows base 68).take 9=[3,18,1,0,11,18,0,6,1]) : 10≤width := by
  by_cases hw10 : 10≤width
  · exact hw10
  · have w9 : width=9 := by omega
    have value : (Q rows base 68).getD 8 0=1 := by
      calc
        (Q rows base 68).getD 8 0 =
            ([3,18,1,0,11,18,0,6,1] : List Nat).getD 8 0 :=
          take_value _ _ 9 8 (by decide) entry
        _ = 1 := by rfl
    have tail := caps_scalar_tail width rows hc (base+68) (by omega)
    rw [w9] at tail
    change (Q rows base 68).getD 8 0=scalar (base+68) at tail
    exact False.elim (scalar68_one_disjoint base hb (value.symm.trans tail))

def SevenShape (u v w t l p a b c d : Nat) : Prop :=
  (u=14 ∧ v=9 ∧ a=0 ∧ b=1 ∧ c=1 ∧ d=0 ∧
    w=9 ∧ t=18 ∧ l=17 ∧ p=14) ∨
  (u=15 ∧ v=10 ∧ a=1 ∧ b=1 ∧ d=1 ∧
    w=1 ∧ t=9 ∧ l=0 ∧ p=6)

theorem seven_shape (u v w t l p a b c d : Nat)
    (early : Terminal69SixSeventhColumnRefined.EarlyPort 7 u v a)
    (late : Terminal69SixSeventhFuturePorts.LatePort v b c d w t l p) :
    SevenShape u v w t l p a b c d := by
  unfold Terminal69SixSeventhColumnRefined.EarlyPort at early
  unfold Terminal69SixSeventhFuturePorts.LatePort at late
  unfold SevenShape
  omega

theorem early_without_seven (r u v a : Nat)
    (early : Terminal69SixSeventhColumnRefined.EarlyPort r u v a)
    (not_seven : r≠7) : r∈[8,9] := by
  unfold Terminal69SixSeventhColumnRefined.EarlyPort at early
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (e70 e71 e72 t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (x68 x69 x70 x71 x72 x73 x74 x75 : Nat)
    (F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2) : Prop where
  prior : Terminal69SixSeventhFuturePorts.FutureColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 e70 e71 e72 t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77
  early : Terminal69SixSeventhColumnRefined.EarlyPort 7 e70 e71 (H rows base 69 8)
  shape : SevenShape e70 e71 e72 t73 u74 v75
    (H rows base 69 8) J71.val J72.val J73.val
  fourteen_high : v75=14 → J75.val=1
  width_ten : 10≤width
  old68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,6,1]
  old69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,7]
  x68value : x68=(Q rows base 68).getD 9 0
  x69value : x69=(Q rows base 69).getD 8 0
  x70value : x70=(Q rows base 70).getD 8 0
  x71value : x71=(Q rows base 71).getD 8 0
  x72value : x72=(Q rows base 72).getD 8 0
  x73value : x73=(Q rows base 73).getD 7 0
  x74value : x74=(Q rows base 74).getD 7 0
  x75value : x75=(Q rows base 75).getD 7 0
  bounds : x68≤18 ∧ x69≤18 ∧ x70≤18 ∧ x71≤18 ∧
    x72≤18 ∧ x73≤18 ∧ x74≤18 ∧ x75≤18
  F68cut : F68.val=H rows base 68 10
  F69cut : F69.val=H rows base 69 9
  F70cut : F70.val=H rows base 70 9
  F71cut : F71.val=H rows base 71 9
  F72cut : F72.val=H rows base 72 9
  F73cut : F73.val=H rows base 73 8
  F74cut : F74.val=H rows base 74 8
  F75cut : F75.val=H rows base 75 8
  q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,6,1,x68]
  q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,6,7,x69]
  q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,13,e70,x70]
  q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,3,e71,x71]
  q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,8,e72,x72]
  q73 : (Q rows base 73).take 8=[11,12,15,13,10,12,t73,x73]
  q74 : (Q rows base 74).take 8=[4,6,12,8,2,6,u74,x74]
  q75 : (Q rows base 75).take 8=[10,10,9,11,10,8,v75,x75]
  forward68 : (Q rows base 69).take 9=
    (step 68 ((Q rows base 68).take 10) F68.val).take 9
  forward69 : (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) F69.val).take 9
  forward70 : (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) F70.val).take 9
  forward71 : (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) F71.val).take 9
  forward72 : (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) F72.val).take 8
  forward73 : (Q rows base 74).take 8=
    (step 73 ((Q rows base 73).take 8) F73.val).take 8
  forward74 : (Q rows base 75).take 8=
    (step 74 ((Q rows base 74).take 8) F74.val).take 8
  forward75 : (Q rows base 76).take 8=
    (step 75 ((Q rows base 75).take 8) F75.val).take 8
  link68 : H rows base 68 9=(x68+F68.val)/10
  link69 : H rows base 69 8=(x69+F69.val)/10
  link70 : J70.val=(x70+F70.val)/10
  link71 : J71.val=(x71+F71.val)/10
  link72 : J72.val=(x72+F72.val)/10
  link73 : J73.val=(x73+F73.val)/10
  link74 : J74.val=(x74+F74.val)/10
  link75 : J75.val=(x75+F75.val)/10
  image68 : x69=ninth69 x68 F68.val
  image69 : x70=next70 x69 F69.val
  image70 : x71=ninth71 e70 x70 F70.val
  image71 : x72=ninth72 e71 x71 F71.val
  image72 : x73=eighth73 e72 x72 F72.val
  image73 : x74=eighth74 x73 F73.val
  image74 : x75=eighth75 u74 x74 F74.val
  upper69 : x69≤11

theorem columns_impossible
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (e70 e71 e72 t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (x68 x69 x70 x71 x72 x73 x74 x75 : Nat)
    (F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2)
    (col : ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 e70 e71 e72 t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 x68 x69 x70 x71 x72 x73 x74 x75 F68 F69 F70 F71 F72 F73 F74 F75) : False := by
  have b69 : F69.val≤1 := Nat.le_of_lt_succ F69.isLt
  have b70 : F70.val≤1 := Nat.le_of_lt_succ F70.isLt
  have b71 : F71.val≤1 := Nat.le_of_lt_succ F71.isLt
  have b72 : F72.val≤1 := Nat.le_of_lt_succ F72.isLt
  have b73 : F73.val≤1 := Nat.le_of_lt_succ F73.isLt
  have b74 : F74.val≤1 := Nat.le_of_lt_succ F74.isLt
  have b75 : F75.val≤1 := Nat.le_of_lt_succ F75.isLt
  rcases col.bounds with ⟨hx68,hx69,hx70,hx71,hx72,hx73,hx74,hx75⟩
  rcases col.shape with nine | ten
  · rcases nine with ⟨u14,v9,a0,b1,c1,d0,w9,t18,l17,p14⟩
    exact nine_impossible x70 F70.val x71 F71.val x72 F72.val
      x73 F73.val x74 F74.val x75 F75.val
      hx70 b70 b71 b72 b73 b74 b75
      (by simpa only [u14] using col.image70)
      (col.link71.symm.trans b1)
      (by simpa only [v9] using col.image71)
      (col.link72.symm.trans c1)
      (by simpa only [w9] using col.image72)
      (col.link73.symm.trans d0)
      col.image73
      (by simpa only [l17] using col.image74)
      (col.link75.symm.trans (col.fourteen_high p14))
  · rcases ten with ⟨u15,v10,a1,b1,d1,w1,t9,l0,p6⟩
    exact ten_impossible x69 F69.val x70 F70.val x71 F71.val
      x72 F72.val J72.val x73 F73.val
      col.upper69 b69 b70 b71 b72 b73
      (col.link69.symm.trans a1) col.image69
      (by simpa only [u15] using col.image70)
      (col.link71.symm.trans b1)
      (by simpa only [v10] using col.image71)
      col.link72
      (by simpa only [w1] using col.image72)
      (col.link73.symm.trans d1)

private theorem shape_values (u v w t l p a b c d : Nat)
    (shape : SevenShape u v w t l p a b c d) :
    (u=14 ∨ u=15) ∧ (v=9 ∨ v=10) ∧ (w=9 ∨ w=1) ∧
      (t=18 ∨ t=9) ∧ (l=17 ∨ l=0) := by
  unfold SevenShape at shape
  omega

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (e70 e71 e72 t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (old : Terminal69SixSeventhFuturePorts.FutureColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 e70 e71 e72 t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77)
    (hw9 : 9≤width)
    (entry68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,6,1])
    (entry69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,7])
    (early : Terminal69SixSeventhColumnRefined.EarlyPort 7 e70 e71 (H rows base 69 8)) :
    ∃ x68 x69 x70 x71 x72 x73 x74 x75 : Nat,
    ∃ F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,
      ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 e70 e71 e72 t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 x68 x69 x70 x71 x72 x73 x74 x75 F68 F69 F70 F71 F72 F73 F74 F75 := by
  have hw10 : 10≤width := source_width_ten width rows hc base hb hw9 entry68
  have hw8 : 8≤width := by omega
  have shape := seven_shape e70 e71 e72 t73 u74 v75
    (H rows base 69 8) J71.val J72.val J73.val early old.selected
  obtain ⟨e70values,e71values,e72values,t73values,u74values⟩ :=
    shape_values e70 e71 e72 t73 u74 v75
      (H rows base 69 8) J71.val J72.val J73.val shape
  have fourteen_high : v75=14 → J75.val=1 := by
    intro p14
    have jb : J75.val≤1 := Nat.le_of_lt_succ J75.isLt
    have quotient : (v75+J75.val)/10=1 := by rw [p14]; omega
    have high := old.high_shape (old.prior.link75.trans quotient)
    rw [p14] at high
    exact fourteen_high_bit J75.val J76.val J77.val z76 r77 high
  let x68 := (Q rows base 68).getD 9 0
  let x69 := (Q rows base 69).getD 8 0
  let x70 := (Q rows base 70).getD 8 0
  let x71 := (Q rows base 71).getD 8 0
  let x72 := (Q rows base 72).getD 8 0
  let x73 := (Q rows base 73).getD 7 0
  let x74 := (Q rows base 74).getD 7 0
  let x75 := (Q rows base 75).getD 7 0
  have ext68 := actual_extend width rows hc base hb 68 9 (by decide) hw10
    [3,18,1,0,11,18,0,6,1] entry68
  have q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,6,1,x68] := ext68.1
  have ext69 := actual_extend width rows hc base hb 69 8 (by decide) hw9
    [12,10,1,2,11,9,6,7] entry69
  have q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,6,7,x69] := ext69.1
  have ext70 := actual_extend width rows hc base hb 70 8 (by decide) hw9
    [5,1,3,5,2,9,13,e70] old.prior.q70
  have q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,13,e70,x70] := ext70.1
  have ext71 := actual_extend width rows hc base hb 71 8 (by decide) hw9
    [13,6,4,8,7,12,3,e71] old.prior.q71
  have q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,3,e71,x71] := ext71.1
  have ext72 := actual_extend width rows hc base hb 72 8 (by decide) hw9
    [7,13,8,16,15,4,8,e72] old.prior.q72
  have q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,8,e72,x72] := ext72.1
  have ext73 := actual_extend width rows hc base hb 73 7 (by decide) hw8
    [11,12,15,13,10,12,t73] old.prior.q73
  have q73 : (Q rows base 73).take 8=[11,12,15,13,10,12,t73,x73] := ext73.1
  have ext74 := actual_extend width rows hc base hb 74 7 (by decide) hw8
    [4,6,12,8,2,6,u74] old.prior.q74
  have q74 : (Q rows base 74).take 8=[4,6,12,8,2,6,u74,x74] := ext74.1
  have ext75 := actual_extend width rows hc base hb 75 7 (by decide) hw8
    [10,10,9,11,10,8,v75] old.prior.q75
  have q75 : (Q rows base 75).take 8=[10,10,9,11,10,8,v75,x75] := ext75.1
  obtain ⟨F68,F68cut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 10 (by decide) hw10 9 (by decide)
  change F68.val=H rows base 68 10 at F68cut
  change (Q rows base 69).take 9=
    (step 68 ((Q rows base 68).take 10) F68.val).take 9 at out68
  obtain ⟨F69,F69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change F69.val=H rows base 69 9 at F69cut
  change (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) F69.val).take 9 at out69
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
  have link68 := actual_link width rows hc base hb 68 9 (by decide) hw10
  change H rows base 68 9=(x68+H rows base 68 10)/10 at link68
  rw [←F68cut] at link68
  have link69 := actual_link width rows hc base hb 69 8 (by decide) hw9
  change H rows base 69 8=(x69+H rows base 69 9)/10 at link69
  rw [←F69cut] at link69
  have link70 := actual_link width rows hc base hb 70 8 (by decide) hw9
  change H rows base 70 8=(x70+H rows base 70 9)/10 at link70
  rw [←old.prior.J70cut,←F70cut] at link70
  have link71 := actual_link width rows hc base hb 71 8 (by decide) hw9
  change H rows base 71 8=(x71+H rows base 71 9)/10 at link71
  rw [←old.prior.J71cut,←F71cut] at link71
  have link72 := actual_link width rows hc base hb 72 8 (by decide) hw9
  change H rows base 72 8=(x72+H rows base 72 9)/10 at link72
  rw [←old.prior.J72cut,←F72cut] at link72
  have link73 := actual_link width rows hc base hb 73 7 (by decide) hw8
  change H rows base 73 7=(x73+H rows base 73 8)/10 at link73
  rw [←old.prior.J73cut,←F73cut] at link73
  have link74 := actual_link width rows hc base hb 74 7 (by decide) hw8
  change H rows base 74 7=(x74+H rows base 74 8)/10 at link74
  rw [←old.prior.J74cut,←F74cut] at link74
  have link75 := actual_link width rows hc base hb 75 7 (by decide) hw8
  change H rows base 75 7=(x75+H rows base 75 8)/10 at link75
  rw [←old.prior.J75cut,←F75cut] at link75
  have image68next : x69=ninth69 x68 F68.val := by
    have out := out68
    rw [q68] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image68_ninth x68 F68.val)
  have image69next : x70=next70 x69 F69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image69_ninth x69 F69.val)
  have image70next : x71=ninth71 e70 x70 F70.val := by
    have out := out70
    rw [q70] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image70_ninth e70 x70 F70.val e70values)
  have image71next : x72=ninth72 e71 x71 F71.val := by
    have out := out71
    rw [q71] at out
    exact (image_value _ _ 9 8 (by decide) out).trans (image71_ninth e71 x71 F71.val e71values)
  have image72next : x73=eighth73 e72 x72 F72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image72_eighth e72 x72 F72.val e72values)
  have image73next : x74=eighth74 x73 F73.val := by
    have out := out73
    rw [q73] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image73_eighth t73 x73 F73.val t73values)
  have image74next : x75=eighth75 u74 x74 F74.val := by
    have out := out74
    rw [q74] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image74_eighth u74 x74 F74.val u74values)
  have upper69 : x69≤11 := by
    rw [image68next]
    exact ninth69_upper x68 F68.val ext68.2 (Nat.le_of_lt_succ F68.isLt)
  exact ⟨x68,x69,x70,x71,x72,x73,x74,x75,F68,F69,F70,F71,F72,F73,F74,F75,{
    prior := old
    early := early
    shape := shape
    fourteen_high := fourteen_high
    width_ten := hw10
    old68 := entry68
    old69 := entry69
    x68value := rfl
    x69value := rfl
    x70value := rfl
    x71value := rfl
    x72value := rfl
    x73value := rfl
    x74value := rfl
    x75value := rfl
    bounds := ⟨ext68.2,ext69.2,ext70.2,ext71.2,ext72.2,ext73.2,ext74.2,ext75.2⟩
    F68cut := F68cut
    F69cut := F69cut
    F70cut := F70cut
    F71cut := F71cut
    F72cut := F72cut
    F73cut := F73cut
    F74cut := F74cut
    F75cut := F75cut
    q68 := q68
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    q74 := q74
    q75 := q75
    forward68 := out68
    forward69 := out69
    forward70 := out70
    forward71 := out71
    forward72 := out72
    forward73 := out73
    forward74 := out74
    forward75 := out75
    link68 := link68
    link69 := link69
    link70 := link70
    link71 := link71
    link72 := link72
    link73 := link73
    link74 := link74
    link75 := link75
    image68 := image68next
    image69 := image69next
    image70 := image70next
    image71 := image71next
    image72 := image72next
    image73 := image73next
    image74 := image74next
    upper69 := upper69 }⟩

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
  columns : (Q rows base 69).getD 6 0=6 →
    (Q rows base 69).getD 7 0=7 →
    ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
    ∃ x68 x69 x70 x71 x72 x73 x74 x75 : Nat,
    ∃ F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,
      ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 new70 new71 new72 new73 new74 new75 new76 new77 j70 j71 j72 j73 j74 j75 j76 j77 x68 x69 x70 x71 x72 x73 x74 x75 F68 F69 F70 F71 F72 F73 F74 F75
  not_seven : (Q rows base 69).getD 6 0=6 → (Q rows base 69).getD 7 0≠7
  values : (Q rows base 69).getD 6 0=6 → (Q rows base 69).getD 7 0∈[8,9]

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
  have columns : (Q rows base 69).getD 6 0=6 →
    (Q rows base 69).getD 7 0=7 →
    ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
    ∃ x68 x69 x70 x71 x72 x73 x74 x75 : Nat,
    ∃ F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2,
      ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 new70 new71 new72 new73 new74 new75 new76 new77 j70 j71 j72 j73 j74 j75 j76 j77 x68 x69 x70 x71 x72 x73 x74 x75 F68 F69 F70 F71 F72 F73 F74 F75 := by
    intro six seven
    have chosen := Terminal69SixSeventhNinthAncestry.seven_source
      ((Q rows base 67).getD 7 0) ((Q rows base 67).getD 8 0)
      (H rows base 67 9) ((Q rows base 68).getD 8 0)
      ((Q rows base 69).getD 7 0) (old.six_ninth_port six) seven
    obtain ⟨p70c,p71c,s67c,e68c,n68c,r69c,e70c,e71c,
      K69c,K70c,K71c,J67c,J68c,I68c,J69c,J70c,J71c,earlycol⟩ :=
      old.prior.early_columns six
    have s2 : s67c=2 := earlycol.source.svalue.trans chosen.1
    have e6 : e68c=6 := by
      rcases earlycol.source.selected with h | h
      · exact h.2.2.1
      · have s7 := h.1
        omega
    have n1 : n68c=1 := earlycol.nvalue.trans chosen.2.2.2
    have r7 : r69c=7 := earlycol.rvalue.trans seven
    have entry68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,6,1] := by
      simpa only [e6,n1] using earlycol.q68
    have entry69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,7] := by
      simpa only [r7] using earlycol.q69
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,
      j70,j71,j72,j73,j74,j75,j76,j77,late⟩ := future.future_columns six
    have early : Terminal69SixSeventhColumnRefined.EarlyPort 7 new70 new71
        (H rows base 69 8) := by
      have actual := old.prior.six_early_port six
      simpa only [seven,late.prior.u70value,late.prior.v71value] using actual
    obtain ⟨x68,x69,x70,x71,x72,x73,x74,x75,
      F68,F69,F70,F71,F72,F73,F74,F75,profile⟩ :=
      profile_columns width rows hc base hb n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 new70 new71 new72 new73 new74 new75 new76 new77 j70 j71 j72 j73 j74 j75 j76 j77
        late (old.prior.six_width_nine six) entry68 entry69 early
    exact ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,x68,x69,x70,x71,x72,x73,x74,x75,F68,F69,F70,F71,F72,F73,F74,F75,profile⟩
  have not_seven : (Q rows base 69).getD 6 0=6 → (Q rows base 69).getD 7 0≠7 := by
    intro six seven
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,x68,x69,x70,x71,x72,x73,x74,x75,F68,F69,F70,F71,F72,F73,F74,F75,col⟩ := columns six seven
    exact columns_impossible width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 new70 new71 new72 new73 new74 new75 new76 new77 j70 j71 j72 j73 j74 j75 j76 j77 x68 x69 x70 x71 x72 x73 x74 x75 F68 F69 F70 F71 F72 F73 F74 F75 col
  have values : (Q rows base 69).getD 6 0=6 → (Q rows base 69).getD 7 0∈[8,9] := by
    intro six
    exact early_without_seven ((Q rows base 69).getD 7 0)
      ((Q rows base 70).getD 7 0) ((Q rows base 71).getD 7 0)
      (H rows base 69 8) (old.prior.six_early_port six) (not_seven six)
  exact { prior := old, future := future, columns := columns,
    not_seven := not_seven, values := values }

theorem caps_phase57_five_seventeen_four69two_seventh69_six_seven_eighth_excluded_profile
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

theorem caps_phase57_five_seventeen_four69two_seventh69_six_eighth_not_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=6 → (Q rows base 69).getD 7 0≠7 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_six_seven_eighth_excluded_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.not_seven

theorem caps_phase57_five_seventeen_four69two_seventh69_six_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=6 → (Q rows base 69).getD 7 0∈[8,9] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_six_seven_eighth_excluded_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.values

#print axioms image_value
#print axioms source_width_ten
#print axioms seven_shape
#print axioms early_without_seven
#print axioms columns_impossible
#print axioms profile_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_seven_eighth_excluded_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_eighth_not_seven
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_eighth_values
end W20ScalarT240.Terminal69SixSeventhSevenEighthExcluded
