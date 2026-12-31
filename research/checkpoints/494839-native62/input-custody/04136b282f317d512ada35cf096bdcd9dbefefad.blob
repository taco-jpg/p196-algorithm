import P196.W20ScalarT240.Terminal69EightSeventhSeventeenFutureAlgebra
import P196.W20ScalarT240.Terminal69EightSeventhHighCutActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal69EightSeventhSeventeenFuture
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

theorem seventy_dual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry : (Q rows base 70).take 8=[5,1,3,5,2,9,18,9])
    (high70 : H rows base 70 8=0) (high71 : H rows base 71 8=0) : False := by
  have low70 : lowCarryAt (Q rows base 70)
      (leftLow (base+70) (cut (base+70))) 8=1 := by
    change (norm ((Q rows base 70).take 8) (leftLow (base+70) (cut (base+70)))).2=1
    rw [entry]
    exact low70_eight _ (leftLow_le_one _ _)
  have value70 : (Q rows base 70).getD 7 0=9 := by
    have value := take_value (Q rows base 70) [5,1,3,5,2,9,18,9] 8 7 (by decide) entry
    exact value
  have ports70 := edge_ports width (base+70) _ _
    (actual_edge width rows hc (base+70) (by omega))
  have len70 : (Q rows base 70).length=width := ports70.1
  have previous : highDigitAt (Q rows base 70) (scalarCarry (base+70)) (8-1)=9 := by
    change highDigitAt (Q rows base 70) (scalarCarry (base+70)) 7=9
    rw [highDigitAt_eq _ _ 7 (by rw [len70]; omega)]
    change ((Q rows base 70).getD 7 0+H rows base 70 8)%10=9
    rw [value70,high70]
  have before : base+70-1=base+69 := by omega
  have next69 : (base+69+1)%240=base+70 := by omega
  have next70 : (base+70+1)%240=base+71 := by omega
  have edge69 : edgeB width (base+70-1) (Q rows base 69) (Q rows base 70)=true := by
    simpa only [Q,before,next69] using actual_edge width rows hc (base+69) (by omega)
  have edge70 : edgeB width (base+70) (Q rows base 70) (Q rows base 71)=true := by
    simpa only [Q,next70] using actual_edge width rows hc (base+70) (by omega)
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+70)
    (Q rows base 69) (Q rows base 70) (Q rows base 71) edge69 edge70
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    8 (by decide) hw8 low70 high70
    (by simpa only [H,next70] using high71) previous

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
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
  q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,18,u70e]
  q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,8,v71e]
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,17,w72e]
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
  link71 : (v71e+J71.val)/10=0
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
  no_nine : v71e≠9
  source : u70e=9 ∧ J70.val=0 ∧ v71e=8 ∧ J71.val=1
  future : w72e=17 ∧ t73=16 ∧ u74=13 ∧ v75=10 ∧ z76=0 ∧ r77=9
  fresh_cuts : J73.val=0 ∧ J75.val=0 ∧ J77.val=0
  old_cuts : U74.val=1 ∧ V75.val=1 ∧ A76.val=0 ∧ B77.val=0
  high70seven_zero : H rows base 70 7=0

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72)
    (seventeen : p72=17)
    (entry70 : (Q rows base 70).take 7=[5,1,3,5,2,9,18])
    (entry71 : (Q rows base 71).take 7=[13,6,4,8,7,12,8])
    (old71 : H rows base 71 7=0) :
    ∃ u70e v71e w72e t73 u74 v75 z76 r77 : Nat,
    ∃ J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2,
      ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 := by
  have hw7 : 7≤width := by omega
  have hw6 : 6≤width := by omega
  have incoming := incoming_seventeen n73 u74s v75s n76 v77
    A73.val V75.val A76.val C72.val (Nat.le_of_lt_succ C72.isLt)
    (by simpa only [seventeen] using old.image) old.selected
  have n12 : n73=12 := incoming.1
  have u6 : u74s=6 := incoming.2.2.1
  have v8 : v75s=8 := incoming.2.2.2.1
  have n76value : n76=17+V75.val := incoming.2.2.2.2.1
  have v77value : v77=9+V75.val := incoming.2.2.2.2.2
  have entry72 : (Q rows base 72).take 7=[7,13,8,16,15,4,17] := by
    simpa only [seventeen] using old.q72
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
    [5,1,3,5,2,9,18] entry70
  have ext71 := actual_extend width rows hc base hb 71 7 (by decide) hw8
    [13,6,4,8,7,12,8] entry71
  have ext72 := actual_extend width rows hc base hb 72 7 (by decide) hw8
    [7,13,8,16,15,4,17] entry72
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
  have q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,18,u70e] := ext70.1
  have q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,8,v71e] := ext71.1
  have q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,17,w72e] := ext72.1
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
    exact (image_value _ _ 8 7 (by decide) out).trans (image70 u70e J70.val)
  have image71next : w72e=eighth72 v71e J71.val := by
    have out := out71
    rw [q71] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image71 v71e J71.val)
  have image72next : t73=seventh73 w72e J72.val := by
    have out := out72
    rw [q72] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image72 w72e J72.val)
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
  have gate71 : (v71e+J71.val)/10=0 := link71.symm.trans old71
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
  have no9 : v71e≠9 := by
    intro nine
    have J710 : J71.val=0 := by
      have gate := gate71
      rw [nine] at gate
      have bound := J71.isLt
      omega
    have w18 : w72e=18 := by
      simpa only [nine,J710] using image71next
    have t17 : t73=17 := by
      rw [image72next,w18]
      exact target_eighteen J72.val (Nat.le_of_lt_succ J72.isLt)
    have u15 : u74=15+J73.val := by
      rw [image73next,t17]
      exact normal_seventeen J73.val (Nat.le_of_lt_succ J73.isLt)
    have v12 : v75=12+J73.val := by
      rw [image74next,u15]
      exact shifted_fifteen J73.val J74.val
        (Nat.le_of_lt_succ J73.isLt) (Nat.le_of_lt_succ J74.isLt)
    have z4 : z76=4+2*J73.val+J75.val := by
      rw [image75next,v12]
      exact normal_twelve J73.val J75.val
        (Nat.le_of_lt_succ J73.isLt) (Nat.le_of_lt_succ J75.isLt)
    have c1 : V75.val=1 := by
      rw [link75,v12]
      have d := J73.isLt
      have f := J75.isLt
      omega
    have gate77 : (r77+J77.val)/10=0 := link77.symm.trans (B77zero c1)
    rw [image76high c1,z4] at gate77
    exact nine_late_impossible J73.val J75.val J76.val J77.val
      (Nat.le_of_lt_succ J73.isLt) (Nat.le_of_lt_succ J75.isLt)
      (Nat.le_of_lt_succ J76.isLt) (Nat.le_of_lt_succ J77.isLt) gate77
  have small : u70e=9 ∧ J70.val=0 ∧ v71e=8 := by
    have ports := first_ports u70e v71e J70.val J71.val ext70.2
      (Nat.le_of_lt_succ J70.isLt) (Nat.le_of_lt_succ J71.isLt) image70next gate71
    rcases ports with first | middle | last
    · exact False.elim (no9 first.2.1)
    · exact middle
    · exact False.elim (no9 last.2.2.1)
  have J711 : J71.val=1 := by
    by_cases one : J71.val=1
    · exact one
    · have bound := J71.isLt
      have zero : J71.val=0 := by omega
      have literal70 : (Q rows base 70).take 8=[5,1,3,5,2,9,18,9] := by
        simpa only [small.1] using q70
      have high70 : H rows base 70 8=0 := J70cut.symm.trans small.2.1
      have high71 : H rows base 71 8=0 := J71cut.symm.trans zero
      exact False.elim (seventy_dual_excluded width rows hc base hb hw8 literal70 high70 high71)
  have w17 : w72e=17 := by
    simpa only [small.2.2,J711] using image71next
  have t16 : t73=16 := by
    rw [image72next,w17]
    exact target_seventeen J72.val (Nat.le_of_lt_succ J72.isLt)
  have u13 : u74=13+J73.val := by
    rw [image73next,t16]
    exact normal_sixteen J73.val (Nat.le_of_lt_succ J73.isLt)
  have v10 : v75=10+J73.val := by
    rw [image74next,u13]
    exact shifted_thirteen J73.val J74.val
      (Nat.le_of_lt_succ J73.isLt) (Nat.le_of_lt_succ J74.isLt)
  have z2 : z76=2*J73.val+J75.val := by
    rw [image75next,v10]
    exact normal_ten J73.val J75.val
      (Nat.le_of_lt_succ J73.isLt) (Nat.le_of_lt_succ J75.isLt)
  have c1 : V75.val=1 := by
    rw [link75,v10]
    have d := J73.isLt
    have f := J75.isLt
    omega
  have gate77 : (r77+J77.val)/10=0 := link77.symm.trans (B77zero c1)
  have scalar_gate := gate77
  rw [image76high c1,z2] at scalar_gate
  have zeros := sixteen_late_zero J73.val J75.val J76.val J77.val
    (Nat.le_of_lt_succ J73.isLt) (Nat.le_of_lt_succ J75.isLt)
    (Nat.le_of_lt_succ J76.isLt) (Nat.le_of_lt_succ J77.isLt) scalar_gate
  have u13exact : u74=13 := by simpa only [zeros.1,Nat.add_zero] using u13
  have v10exact : v75=10 := by simpa only [zeros.1,Nat.add_zero] using v10
  have z0exact : z76=0 := by simpa only [zeros.1,zeros.2.1] using z2
  have r9 : r77=9 := by
    rw [image76high c1,z0exact]
    exact moving_small 0 J76.val (by decide) (Nat.le_of_lt_succ J76.isLt)
  have U741 : U74.val=1 := by
    rw [link74,u13exact]
    have bound := J74.isLt
    omega
  have A760 : A76.val=0 := by
    rw [link76,z0exact]
    have bound := J76.isLt
    omega
  have link70 := actual_link width rows hc base hb 70 7 (by decide) hw8
  change H rows base 70 7=(u70e+H rows base 70 8)/10 at link70
  rw [←J70cut] at link70
  have high70zero : H rows base 70 7=0 := by
    simpa only [small.1,small.2.1] using link70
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
    no_nine := no9
    source := ⟨small.1,small.2.1,small.2.2,J711⟩
    future := ⟨w17,t16,u13exact,v10exact,z0exact,r9⟩
    fresh_cuts := zeros
    old_cuts := ⟨U741,c1,A760,B77zero c1⟩
    high70seven_zero := high70zero }⟩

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
  prior : Terminal69EightSeventhHighCut.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : (Q rows base 69).getD 6 0=8 → ∃ u70e v71e w72e t73 u74next v75next z76 r77next : Nat,
    ∃ J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2,
      ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        u70e v71e w72e t73 u74next v75next z76 r77next J70 J71 J72 J73 J74 J75 J76 J77
  source69 : (Q rows base 69).getD 6 0=8 →
    ((Q rows base 69).getD 7 0=9 ∨ (Q rows base 69).getD 7 0=14) ∧ H rows base 69 8=1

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
    (old : Terminal69EightSeventhHighCut.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have root := old.prior.prior.prior.prior
  have columns : (Q rows base 69).getD 6 0=8 → ∃ u70e v71e w72e t73 u74next v75next z76 r77next : Nat,
    ∃ J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2,
      ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        u70e v71e w72e t73 u74next v75next z76 r77next J70 J71 J72 J73 J74 J75 J76 J77 := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70old,J71old,hi⟩ := old.columns eight
    have entry70 : (Q rows base 70).take 7=[5,1,3,5,2,9,18] := by
      simpa only [hi.selected.1] using hi.prior.q70
    have entry71 : (Q rows base 71).take 7=[13,6,4,8,7,12,8] := by
      simpa only [hi.selected.2.1] using hi.prior.q71
    exact profile_columns width rows hc base hb hi.source.width_eight
      n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72
      root.prior.prior.columns (old.eight_source72 eight)
      entry70 entry71 (old.eight_high71_zero eight)
  have source69 : (Q rows base 69).getD 6 0=8 →
      ((Q rows base 69).getD 7 0=9 ∨ (Q rows base 69).getD 7 0=14) ∧ H rows base 69 8=1 := by
    intro eight
    obtain ⟨p70,p71,s67,e68,n68,r69,e70,e71,K69,K70,K71,J67,J68,I68,J69,J70old,J71old,hi⟩ := old.columns eight
    obtain ⟨u70e,v71e,w72e,t73,u74next,v75next,z76,r77next,J70,J71,J72,J73,J74,J75,J76,J77,col⟩ := columns eight
    have e70nine : e70=9 := hi.e70value.trans (col.u70value.symm.trans col.source.1)
    have gate : (r69+J69.val)/10=1 := hi.link69.symm.trans hi.high69one
    have image : 9=r69%10+(r69+J69.val)%10 := by
      calc
        9=e70 := e70nine.symm
        _=r69%10+(r69+J69.val)%10 := hi.image69
    have selected := normal_nine_inverse r69 J69.val hi.bounds.2.1
      (Nat.le_of_lt_succ J69.isLt) gate image
    have high : H rows base 69 8=1 := hi.J69cut.symm.trans selected.2
    rcases selected.1 with nine | fourteen
    · exact ⟨Or.inl (hi.rvalue.symm.trans nine),high⟩
    · exact ⟨Or.inr (hi.rvalue.symm.trans fourteen),high⟩
  exact ⟨old,columns,source69⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_future_profile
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
    Terminal69EightSeventhHighCut.caps_phase57_five_seventeen_four69two_seventh69_eight_high_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

structure ForcedRows (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  width_nine : 9≤width
  q69_eighth : (Q rows base 69).getD 7 0=9 ∨ (Q rows base 69).getD 7 0=14
  high69_seven : H rows base 69 7=1
  high69_eight : H rows base 69 8=1
  high70_seven : H rows base 70 7=0
  high70_eight : H rows base 70 8=0
  high71_seven : H rows base 71 7=0
  high71_eight : H rows base 71 8=1
  high73_seven : H rows base 73 7=0
  high74_six : H rows base 74 6=1
  high75_six : H rows base 75 6=1
  high75_seven : H rows base 75 7=0
  high76_six : H rows base 76 6=0
  high77_five : H rows base 77 5=0
  high77_six : H rows base 77 6=0
  q70 : (Q rows base 70).take 8=[5,1,3,5,2,9,18,9]
  q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,8,8]
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,17,17]
  q73 : (Q rows base 73).take 7=[11,12,15,13,10,12,16]
  q74 : (Q rows base 74).take 7=[4,6,12,8,2,6,13]
  q75 : (Q rows base 75).take 7=[10,10,9,11,10,8,10]
  q76 : (Q rows base 76).take 7=[1,2,0,4,1,18,0]
  q77 : (Q rows base 77).take 6=[3,2,4,5,10,9]

theorem caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_forced_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (eight : (Q rows base 69).getD 6 0=8) :
    ForcedRows width rows base := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_future_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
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

#print axioms seventy_dual_excluded
#print axioms profile_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_future_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_forced_rows
end W20ScalarT240.Terminal69EightSeventhSeventeenFuture
