import P196.W20ScalarT240.Terminal69NineSeventhFourNineExcludedAlgebra
import P196.W20ScalarT240.Terminal65EightSeventhRefinedActual
import P196.W20ScalarT240.Terminal69NineSeventhSevenExcludedActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal69NineSeventhFourNineExcluded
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

structure ColumnProfile (width : Nat) (rows : List (List Nat))
    (base n73 p71 r71 r72 r73 : Nat)
    (A73 C72 K70 K71 J71 J72 J73 : Fin 2) : Prop where
  width_eight : 8≤width
  p71value : p71=(Q rows base 71).getD 6 0
  r71value : r71=(Q rows base 71).getD 7 0
  r72value : r72=(Q rows base 72).getD 7 0
  r73value : r73=(Q rows base 73).getD 6 0
  bounds : p71≤18 ∧ r71≤18 ∧ r72≤18 ∧ r73≤18
  A73cut : A73.val=H rows base 73 6
  C72cut : C72.val=H rows base 72 7
  K70cut : K70.val=H rows base 70 7
  K71cut : K71.val=H rows base 71 7
  J71cut : J71.val=H rows base 71 8
  J72cut : J72.val=H rows base 72 8
  J73cut : J73.val=H rows base 73 7
  high70six : H rows base 70 6=1
  high71six : H rows base 71 6=0
  low71seven : lowCarryAt (Q rows base 71) (leftLow (base+71) (cut (base+71))) 7=1
  low72seven : lowCarryAt (Q rows base 72) (leftLow (base+72) (cut (base+72))) 7=0
  q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,9]
  q71seven : (Q rows base 71).take 7=[13,6,4,8,7,12,9]
  q72seven : (Q rows base 72).take 7=[7,13,8,16,15,4,9]
  q71 : (Q rows base 71).take 8=[13,6,4,8,7,12,9,r71]
  q72 : (Q rows base 72).take 8=[7,13,8,16,15,4,9,r72]
  q73 : (Q rows base 73).take 7=[11,12,15,13,10,n73,r73]
  forward70 : (Q rows base 71).take 7=
    (step 70 ((Q rows base 70).take 7) K70.val).take 7
  forward71seven : (Q rows base 72).take 7=
    (step 71 ((Q rows base 71).take 7) K71.val).take 7
  forward71eight : (Q rows base 72).take 8=
    (step 71 ((Q rows base 71).take 8) J71.val).take 8
  forward72 : (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7
  forward73 : (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7
  K70one : K70.val=1
  p71nine : p71=9
  K71zero : K71.val=0
  p72nine : (Q rows base 72).getD 6 0=9
  incoming_cuts : A73.val=C72.val
  link71 : (r71+J71.val)/10=0
  link72 : C72.val=(r72+J72.val)/10
  link73 : A73.val=(r73+J73.val)/10
  image71 : r72=eighth72 r71 J71.val
  image72 : r73=seventh73 r72 C72.val
  positive : 1≤r72
  trap_ports : C72.val=1 ∧ r72=9 ∧ J72.val=1 ∧ J73.val=1

theorem profile_seventy_nine_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (q70nine : (Q rows base 70).take 7=[5,1,3,5,2,9,9])
    (entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12])
    (high70 : H rows base 70 6=1) (high71 : H rows base 71 6=0)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72) :
    ∃ p71 r71 r72 r73 : Nat, ∃ K70 K71 J71 J72 J73 : Fin 2,
      ColumnProfile width rows base n73 p71 r71 r72 r73
        A73 C72 K70 K71 J71 J72 J73 := by
  have hw7 : 7≤width := by omega
  let p71 := (Q rows base 71).getD 6 0
  have ext71 := actual_extend width rows hc base hb 71 6 (by decide) hw7
    [13,6,4,8,7,12] entry71
  have q71 : (Q rows base 71).take 7=[13,6,4,8,7,12,p71] := ext71.1
  obtain ⟨K70,K70cut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨K71,K71cut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change K70.val=H rows base 70 7 at K70cut
  change K71.val=H rows base 71 7 at K71cut
  change (Q rows base 71).take 7=
    (step 70 ((Q rows base 70).take 7) K70.val).take 7 at out70
  change (Q rows base 72).take 7=
    (step 71 ((Q rows base 71).take 7) K71.val).take 7 at out71
  have value70 : (Q rows base 70).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q70nine
  have link70 := actual_link width rows hc base hb 70 6 (by decide) hw7
  change H rows base 70 6=((Q rows base 70).getD 6 0+H rows base 70 7)/10 at link70
  rw [value70,←K70cut] at link70
  have gate70 : (9+K70.val)/10=1 := link70.symm.trans high70
  have K70bound : K70.val≤1 := Nat.le_of_lt_succ K70.isLt
  have K70one : K70.val=1 := by omega
  have p71nine : p71=9 := by
    have out := out70
    rw [q70nine,K70one] at out
    exact (image_value _ _ 7 6 (by decide) out).trans image70
  have q71nine : (Q rows base 71).take 7=[13,6,4,8,7,12,9] := by
    simpa only [p71nine] using q71
  have link71six := actual_link width rows hc base hb 71 6 (by decide) hw7
  change H rows base 71 6=(p71+H rows base 71 7)/10 at link71six
  rw [←K71cut,p71nine] at link71six
  have K71zero : K71.val=0 := middle_zero K71.val
    (Nat.le_of_lt_succ K71.isLt) (link71six.symm.trans high71)
  have p72nine : p72=9 := by
    have out := out71
    rw [q71nine,K71zero] at out
    exact old.pvalue.trans ((image_value _ _ 7 6 (by decide) out).trans image71)
  have q72nine : (Q rows base 72).take 7=[7,13,8,16,15,4,9] := by
    simpa only [p72nine] using old.q72
  have incoming_cuts : A73.val=C72.val :=
    incoming_cut_nine n73 u74s v75s n76 v77 A73.val V75.val A76.val C72.val
      (Nat.le_of_lt_succ C72.isLt)
      (by simpa only [p72nine] using old.image) old.selected
  let r71 := (Q rows base 71).getD 7 0
  let r72 := (Q rows base 72).getD 7 0
  let r73 := (Q rows base 73).getD 6 0
  have ext71eight := actual_extend width rows hc base hb 71 7 (by decide) hw8
    [13,6,4,8,7,12,9] q71nine
  have ext72eight := actual_extend width rows hc base hb 72 7 (by decide) hw8
    [7,13,8,16,15,4,9] q72nine
  have ext73seven := actual_extend width rows hc base hb 73 6 (by decide) hw7
    [11,12,15,13,10,n73] old.prior.q73
  have q71eight : (Q rows base 71).take 8=[13,6,4,8,7,12,9,r71] := ext71eight.1
  have q72eight : (Q rows base 72).take 8=[7,13,8,16,15,4,9,r72] := ext72eight.1
  have q73seven : (Q rows base 73).take 7=[11,12,15,13,10,n73,r73] := ext73seven.1
  obtain ⟨J71,J71cut,out71eight⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨J72,J72cut,out72eight⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 8 (by decide) hw8 7 (by decide)
  obtain ⟨J73,J73cut,out73seven⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change J71.val=H rows base 71 8 at J71cut
  change J72.val=H rows base 72 8 at J72cut
  change J73.val=H rows base 73 7 at J73cut
  change (Q rows base 72).take 8=
    (step 71 ((Q rows base 71).take 8) J71.val).take 8 at out71eight
  change (Q rows base 73).take 7=
    (step 72 ((Q rows base 72).take 8) J72.val).take 7 at out72eight
  change (Q rows base 74).take 7=
    (step 73 ((Q rows base 73).take 7) J73.val).take 7 at out73seven
  have link71 := actual_link width rows hc base hb 71 7 (by decide) hw8
  change H rows base 71 7=(r71+H rows base 71 8)/10 at link71
  rw [←K71cut,←J71cut,K71zero] at link71
  have gate71 : (r71+J71.val)/10=0 := link71.symm
  have link72 := actual_link width rows hc base hb 72 7 (by decide) hw8
  change H rows base 72 7=(r72+H rows base 72 8)/10 at link72
  rw [←old.new_cut,←J72cut] at link72
  have link73 := actual_link width rows hc base hb 73 6 (by decide) hw7
  change H rows base 73 6=(r73+H rows base 73 7)/10 at link73
  rw [←old.prior.acut,←J73cut] at link73
  have image71next : r72=eighth72 r71 J71.val := by
    have out := out71eight
    rw [q71eight] at out
    exact (image_value _ _ 8 7 (by decide) out).trans (image71_eighth r71 J71.val)
  have image72next : r73=seventh73 r72 C72.val := by
    have out := out72eight
    rw [q72eight] at out
    have result := (image_value _ _ 7 6 (by decide) out).trans (image72 r72 J72.val)
    simpa only [←link72] using result
  have positive : 1≤r72 := by
    rw [image71next]
    exact eighth_positive r71 J71.val (Nat.le_of_lt_succ J71.isLt) gate71
  have target_link : C72.val=(r73+J73.val)/10 := incoming_cuts.symm.trans link73
  have trap := moving_forces_trap r72 r73 J72.val J73.val C72.val
    ext72eight.2 (Nat.le_of_lt_succ J72.isLt) (Nat.le_of_lt_succ J73.isLt)
    (Nat.le_of_lt_succ C72.isLt) positive link72 image72next target_link
  have low71 : lowCarryAt (Q rows base 71)
      (leftLow (base+71) (cut (base+71))) 7=1 := by
    change (norm ((Q rows base 71).take 7) (leftLow (base+71) (cut (base+71)))).2=1
    rw [q71nine]
    exact low71_seven _ (leftLow_le_one _ _)
  have low72 : lowCarryAt (Q rows base 72)
      (leftLow (base+72) (cut (base+72))) 7=0 := by
    change (norm ((Q rows base 72).take 7) (leftLow (base+72) (cut (base+72)))).2=0
    rw [q72nine]
    exact low72_seven _ (leftLow_le_one _ _)
  exact ⟨p71,r71,r72,r73,K70,K71,J71,J72,J73,{
    width_eight := hw8
    p71value := rfl
    r71value := rfl
    r72value := rfl
    r73value := rfl
    bounds := ⟨ext71.2,ext71eight.2,ext72eight.2,ext73seven.2⟩
    A73cut := old.prior.acut
    C72cut := old.new_cut
    K70cut := K70cut
    K71cut := K71cut
    J71cut := J71cut
    J72cut := J72cut
    J73cut := J73cut
    high70six := high70
    high71six := high71
    low71seven := low71
    low72seven := low72
    q70 := q70nine
    q71seven := q71nine
    q72seven := q72nine
    q71 := q71eight
    q72 := q72eight
    q73 := q73seven
    forward70 := out70
    forward71seven := out71
    forward71eight := out71eight
    forward72 := out72eight
    forward73 := out73seven
    K70one := K70one
    p71nine := p71nine
    K71zero := K71zero
    p72nine := old.pvalue.symm.trans p72nine
    incoming_cuts := incoming_cuts
    link71 := gate71
    link72 := link72
    link73 := link73
    image71 := image71next
    image72 := image72next
    positive := positive
    trap_ports := trap }⟩

theorem columns_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n73 p71 r71 r72 r73 : Nat)
    (A73 C72 K70 K71 J71 J72 J73 : Fin 2)
    (col : ColumnProfile width rows base n73 p71 r71 r72 r73
      A73 C72 K70 K71 J71 J72 J73) : False := by
  have literal72 : (Q rows base 72).take 8=[7,13,8,16,15,4,9,9] := by
    simpa only [col.trap_ports.2.1] using col.q72
  have value72 : (Q rows base 72).getD 7 0=9 :=
    col.r72value.symm.trans col.trap_ports.2.1
  have high72 : H rows base 72 8=1 := col.J72cut.symm.trans col.trap_ports.2.2.1
  have high73 : H rows base 73 7=1 := col.J73cut.symm.trans col.trap_ports.2.2.2
  have low72 : lowCarryAt (Q rows base 72)
      (leftLow (base+72) (cut (base+72))) 8=0 := by
    change (norm ((Q rows base 72).take 8) (leftLow (base+72) (cut (base+72)))).2=0
    rw [literal72]
    exact low72_eight _ (leftLow_le_one _ _)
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

theorem seventy_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry70 : (Q rows base 70).take 7=[5,1,3,5,2,9,9])
    (entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12])
    (high70 : H rows base 70 6=1) (high71 : H rows base 71 6=0)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (old : Terminal72FourSeventhPreimage.ColumnProfile width rows base
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72) : False := by
  obtain ⟨p71,r71,r72,r73,K70,K71,J71,J72,J73,col⟩ :=
    profile_seventy_nine_columns width rows hc base hb hw8 entry70 entry71 high70 high71
      n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72 old
  exact columns_impossible width rows hc base hb n73 p71 r71 r72 r73
    A73 C72 K70 K71 J71 J72 J73 col

/-- The upstream fourth/ninth alternatives are attached only through
actual69/70/71 rows and the retained actual72 seventh cover. -/
theorem source_four_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9])
    (entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9])
    (entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12])
    (high70 : H rows base 70 6=1)
    (p72 : Nat) (pvalue : p72=(Q rows base 72).getD 6 0)
    (cover : p72∈[6,8,9,15,17,18])
    (not70 : (Q rows base 70).getD 6 0≠9)
    (candidate : (Q rows base 69).getD 6 0=4 ∨ (Q rows base 69).getD 6 0=9) :
    False := by
  let p70 := (Q rows base 70).getD 6 0
  let p71 := (Q rows base 71).getD 6 0
  have ext69 := actual_extend width rows hc base hb 69 6 (by decide) hw7
    [12,10,1,2,11,9] entry69
  have ext70 := actual_extend width rows hc base hb 70 6 (by decide) hw7
    [5,1,3,5,2,9] entry70
  have ext71 := actual_extend width rows hc base hb 71 6 (by decide) hw7
    [13,6,4,8,7,12] entry71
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
  have link70 := actual_link width rows hc base hb 70 6 (by decide) hw7
  change H rows base 70 6=(p70+H rows base 70 7)/10 at link70
  rw [←K70cut] at link70
  have gate70 : (p70+K70.val)/10=1 := link70.symm.trans high70
  rcases candidate with four | nine
  · have q69four : (Q rows base 69).take 7=[12,10,1,2,11,9,4] := by
      simpa only [four] using ext69.1
    have p70image : p70=9+K69.val := by
      have out := out69
      rw [q69four] at out
      exact (image_value _ _ 7 6 (by decide) out).trans
        (image69_four K69.val (Nat.le_of_lt_succ K69.isLt))
    have p70not : p70≠9 := not70
    have K69bound : K69.val≤1 := Nat.le_of_lt_succ K69.isLt
    have K69one : K69.val=1 := by omega
    have p70ten : p70=10 := by omega
    have q70ten : (Q rows base 70).take 7=[5,1,3,5,2,9,10] := by
      simpa only [p70ten] using q70
    have p71zero : p71=0 := by
      have out := out70
      rw [q70ten] at out
      exact (image_value _ _ 7 6 (by decide) out).trans
        (image70_ten K70.val (Nat.le_of_lt_succ K70.isLt))
    have q71zero : (Q rows base 71).take 7=[13,6,4,8,7,12,0] := by
      simpa only [p71zero] using q71
    have p72image : p72=1+K71.val := by
      have out := out71
      rw [q71zero] at out
      exact pvalue.trans ((image_value _ _ 7 6 (by decide) out).trans
        (image71_zero K71.val (Nat.le_of_lt_succ K71.isLt)))
    exact predecessor_small_excluded p72 K71.val
      (Nat.le_of_lt_succ K71.isLt) p72image cover
  · have q69nine : (Q rows base 69).take 7=[12,10,1,2,11,9,9] := by
      simpa only [nine] using ext69.1
    have p70image : p70=seventh70 K69.val := by
      have out := out69
      rw [q69nine] at out
      exact (image_value _ _ 7 6 (by decide) out).trans (image69 K69.val)
    have first := first_gate p70 K69.val K70.val
      (Nat.le_of_lt_succ K69.isLt) (Nat.le_of_lt_succ K70.isLt) p70image gate70
    exact not70 first.2.1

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
  prior : Terminal65EightSeventhRefined.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  no_seven : Terminal69NineSeventhSevenExcluded.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  downstream_columns : (Q rows base 70).getD 6 0=9 →
    ∃ p71 r71 r72 r73 : Nat, ∃ K70 K71 J71 J72 J73 : Fin 2,
      ColumnProfile width rows base n73 p71 r71 r72 r73
        A73 C72 K70 K71 J71 J72 J73
  seventh70_ne_nine : (Q rows base 70).getD 6 0≠9
  seventh69_ne_four : (Q rows base 69).getD 6 0≠4
  seventh69_ne_nine : (Q rows base 69).getD 6 0≠9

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
    (old : Terminal65EightSeventhRefined.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have root := old.prior
  have col := root.prior.columns.prior
  have oldNext := root.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight
  have hw7 : 7≤width := by omega
  have s9 : s69=9 := root.prior.columns.s69_nine
  have u9 : u70=9 := col.selected.2.2.1
  have v12 : v71=12 := col.selected.2.2.2.2.1
  have B70one : B70.val=1 := col.selected.2.2.2.1
  have C71zero : C71.val=0 := col.selected.2.2.2.2.2.1
  have high70 : H rows base 70 6=1 := col.bcut.symm.trans B70one
  have high71 : H rows base 71 6=0 := col.ccut.symm.trans C71zero
  have entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9] := by
    simpa only [s9] using col.q69
  have entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9] := by
    simpa only [u9] using col.q70
  have entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12] := by
    simpa only [v12] using col.q71
  have columns : (Q rows base 70).getD 6 0=9 →
      ∃ p71 r71 r72 r73 : Nat, ∃ K70 K71 J71 J72 J73 : Fin 2,
        ColumnProfile width rows base n73 p71 r71 r72 r73
          A73 C72 K70 K71 J71 J72 J73 := by
    intro nine
    have ext70 := actual_extend width rows hc base hb 70 6 (by decide) hw7
      [5,1,3,5,2,9] entry70
    have q70nine : (Q rows base 70).take 7=[5,1,3,5,2,9,9] := by
      simpa only [nine] using ext70.1
    exact profile_seventy_nine_columns width rows hc base hb hw8
      q70nine entry71 high70 high71 n73 u74s v75s n76 v77 v78 v79 z0 p72
      A73 U74 V75 A76 B77 C78 D79 D72 C72 root.prior.prior.columns
  have not70 : (Q rows base 70).getD 6 0≠9 := by
    intro nine
    obtain ⟨p71,r71,r72,r73,K70,K71,J71,J72,J73,newcol⟩ := columns nine
    exact columns_impossible width rows hc base hb n73 p71 r71 r72 r73
      A73 C72 K70 K71 J71 J72 J73 newcol
  have source := source_four_nine_excluded width rows hc base hb hw7
    entry69 entry70 entry71 high70 p72 root.prior.prior.columns.pvalue
    root.prior.prior.columns.predecessor_values not70
  have not4 : (Q rows base 69).getD 6 0≠4 := by
    intro four
    exact source (Or.inl four)
  have not9 : (Q rows base 69).getD 6 0≠9 := by
    intro nine
    exact source (Or.inr nine)
  have no_seven := Terminal69NineSeventhSevenExcluded.profile_original
    width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 root
  exact ⟨old,no_seven,columns,not70,not4,not9⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_refined_profile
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
    Terminal65EightSeventhRefined.caps_phase57_five_seventeen_four69two_seventh65_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_four_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0≠4 ∧ (Q rows base 69).getD 6 0≠9 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact ⟨profile.seventh69_ne_four,profile.seventh69_ne_nine⟩


theorem caps_phase57_five_seventeen_four69two_seventh70_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 70).getD 6 0≠9 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.seventh70_ne_nine


#print axioms profile_seventy_nine_columns
#print axioms columns_impossible
#print axioms seventy_nine_excluded
#print axioms source_four_nine_excluded
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_refined_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_four_nine_excluded
#print axioms caps_phase57_five_seventeen_four69two_seventh70_nine_excluded
end W20ScalarT240.Terminal69NineSeventhFourNineExcluded
