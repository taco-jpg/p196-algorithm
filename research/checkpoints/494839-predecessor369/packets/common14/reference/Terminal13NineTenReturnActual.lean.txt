import P196.W20ScalarT240.Terminal13NineTenReturnAlgebra
import P196.W20ScalarT240.Terminal13ReturnNineNextActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13NineTenReturn
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤31) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm

structure FirstActualProfile (rows : List (List Nat)) (base : Nat)
    (b c d : Fin 2) : Prop where
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10
  q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,9]
  q22 : (rows.getD (base+22) []).take 10=first22
  q23 : (rows.getD (base+23) []).take 10=first23 b
  q24 : (rows.getD (base+24) []).take 10=first24 b c
  q25 : (rows.getD (base+25) []).take 9=first25 b c d
  selected : FirstProfile b.val c.val
    ((rows.getD (base+22) []).take 10) ((rows.getD (base+23) []).take 10)
    ((rows.getD (base+24) []).take 10) ((rows.getD (base+25) []).take 9)

theorem caps_first_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,9])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0) :
    ∃ b c d : Fin 2, FirstActualProfile rows base b c d := by
  obtain ⟨A,AA,out21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 10 (by decide) hw10 10 (by decide)
  have Acut : A.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10 := AA
  have same : A=(0 : Fin 2) := Fin.ext (Acut.trans cut21)
  subst A
  have q22 : (rows.getD (base+22) []).take 10=first22 := by
    change (rows.getD (base+22) []).take 10=
      (step 21 ((rows.getD (base+21) []).take 10) 0).take 10 at out21
    change (rows.getD (base+22) []).take 10=
      (step 21 [9,5,13,8,14,16,8,9,13,9] 0).take 10
    simpa only [entry21] using out21
  obtain ⟨b,bb,out22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10 := bb
  have q23 : (rows.getD (base+23) []).take 10=first23 b := by
    change (rows.getD (base+23) []).take 10=
      (step 22 ((rows.getD (base+22) []).take 10) b.val).take 10 at out22
    change (rows.getD (base+23) []).take 10=(step 22 first22 b.val).take 10
    simpa only [q22] using out22
  obtain ⟨c,cc,out23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10 := cc
  have q24 : (rows.getD (base+24) []).take 10=first24 b c := by
    change (rows.getD (base+24) []).take 10=
      (step 23 ((rows.getD (base+23) []).take 10) c.val).take 10 at out23
    change (rows.getD (base+24) []).take 10=(step 23 (first23 b) c.val).take 10
    simpa only [q23] using out23
  obtain ⟨d,dd,out24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10 := dd
  have q25 : (rows.getD (base+25) []).take 9=first25 b c d := by
    change (rows.getD (base+25) []).take 9=
      (step 24 ((rows.getD (base+24) []).take 10) d.val).take 9 at out24
    change (rows.getD (base+25) []).take 9=(step 24 (first24 b c) d.val).take 9
    simpa only [q24] using out24
  have selected : FirstProfile b.val c.val
      ((rows.getD (base+22) []).take 10) ((rows.getD (base+23) []).take 10)
      ((rows.getD (base+24) []).take 10) ((rows.getD (base+25) []).take 9) := by
    simpa only [q22,q23,q24,q25] using first_certificate b c d
  exact ⟨b,c,d,{
    cut21 := cut21
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q21 := entry21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    selected := selected }⟩

theorem caps_phase22_tenth_low_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,9])
    (q22 : (rows.getD (base+22) []).take 10=[18,11,6,18,9,13,18,9,6,9])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0)
    (cut22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=0) :
    False := by
  have edge21 := actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide))
  have edge22 := actual_edge width rows hc (base+22) (phase_lt base 22 hb (by decide))
  have next21 : (base+21+1)%240=base+22 := by omega
  have next22 : (base+22+1)%240=base+23 := by omega
  rw [next21] at edge21
  rw [next22] at edge22
  have pred22 : base+22-1=base+21 := by omega
  have edgeA : edgeB width (base+22-1) (rows.getD (base+21) [])
      (rows.getD (base+22) [])=true := by
    simpa only [pred22] using edge21
  have clockA : clock (base+22-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceA : advance (base+22-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+22)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceB : advance (base+22)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let l21 : Fin 2 := ⟨leftLow (base+21) (cut (base+21)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have actualLowA : lowCarryAt (rows.getD (base+21) [])
      (leftLow (base+21) (cut (base+21))) 10=1 := by
    unfold lowCarryAt
    rw [q21]
    exact low21 l21
  have lowA : lowCarryAt (rows.getD (base+21) [])
      (leftLow (base+22-1) (cut (base+22-1))) 10=1 := by
    simpa only [pred22] using actualLowA
  have highA : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+22-1)) 10=0 := by
    simpa only [pred22] using cut21
  let l22 : Fin 2 := ⟨leftLow (base+22) (cut (base+22)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowB : lowCarryAt (rows.getD (base+22) [])
      (leftLow (base+22) (cut (base+22))) 10=0 := by
    unfold lowCarryAt
    rw [q22]
    exact low22 l22
  have ports22 := edge_ports width (base+22) _ _ edge22
  have value22 : (rows.getD (base+22) []).getD 9 0=9 :=
    take_value _ _ 10 9 (by decide) q22
  have prev : highDigitAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9=9 := by
    have digit := highDigitAt_eq (rows.getD (base+22) []) (scalarCarry (base+22)) 9
      (by rw [ports22.1]; omega)
    rw [value22,cut22] at digit
    exact digit
  have highC : highCarryAt (rows.getD (base+23) [])
      (scalarCarry ((base+22+1)%240)) 10=0 := by
    simpa only [next22] using cut23
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+22)
    (rows.getD (base+21) []) (rows.getD (base+22) []) (rows.getD (base+23) [])
    edgeA edge22 clockA advanceA clockB advanceB 10 (by decide) hw10
    lowA highA lowB cut22 highC prev

structure LateActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 3) (a b c d e f g : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 9
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8
  gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8
  q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,7+i.val]
  q26 : (rows.getD (base+26) []).take 9=late26 i a
  q27 : (rows.getD (base+27) []).take 9=late27 i a b
  q28 : (rows.getD (base+28) []).take 9=late28 i a b c
  q29 : (rows.getD (base+29) []).take 8=late29 i a b c d
  q30 : (rows.getD (base+30) []).take 8=late30 i a b c d e
  q31 : (rows.getD (base+31) []).take 8=late31 i a b c d e f
  selected : LateProfile i.val a.val c.val d.val e.val f.val
    ((rows.getD (base+27) []).take 9) ((rows.getD (base+28) []).take 9)
    ((rows.getD (base+29) []).take 8) ((rows.getD (base+30) []).take 8)
    ((rows.getD (base+31) []).take 8)

theorem caps_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (i : Fin 3)
    (entry25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,7+i.val])
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0)
    (cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8=1)
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0)
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7=1)
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7=0) :
    ∃ a b c d e f g : Fin 2, LateActualProfile rows base i a b c d e f g := by
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  obtain ⟨a,aa,out25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9 := aa
  have q26 : (rows.getD (base+26) []).take 9=late26 i a := by
    change (rows.getD (base+26) []).take 9=
      (step 25 ((rows.getD (base+25) []).take 9) a.val).take 9 at out25
    change (rows.getD (base+26) []).take 9=(step 25 ([8,12,10,1,1,7,15,13,7+i.val]) a.val).take 9
    simpa only [entry25] using out25
  obtain ⟨b,bb,out26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 9 := bb
  have q27 : (rows.getD (base+27) []).take 9=late27 i a b := by
    change (rows.getD (base+27) []).take 9=
      (step 26 ((rows.getD (base+26) []).take 9) b.val).take 9 at out26
    change (rows.getD (base+27) []).take 9=(step 26 (late26 i a) b.val).take 9
    simpa only [q26] using out26
  obtain ⟨c,cc,out27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9 := cc
  have q28 : (rows.getD (base+28) []).take 9=late28 i a b c := by
    change (rows.getD (base+28) []).take 9=
      (step 27 ((rows.getD (base+27) []).take 9) c.val).take 9 at out27
    change (rows.getD (base+28) []).take 9=(step 27 (late27 i a b) c.val).take 9
    simpa only [q27] using out27
  obtain ⟨d,dd,out28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9 := dd
  have q29 : (rows.getD (base+29) []).take 8=late29 i a b c d := by
    change (rows.getD (base+29) []).take 8=
      (step 28 ((rows.getD (base+28) []).take 9) d.val).take 8 at out28
    change (rows.getD (base+29) []).take 8=(step 28 (late28 i a b c) d.val).take 8
    simpa only [q28] using out28
  obtain ⟨e,ee,out29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 8 (by decide) hw8 8 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8 := ee
  have q30 : (rows.getD (base+30) []).take 8=late30 i a b c d e := by
    change (rows.getD (base+30) []).take 8=
      (step 29 ((rows.getD (base+29) []).take 8) e.val).take 8 at out29
    change (rows.getD (base+30) []).take 8=(step 29 (late29 i a b c d) e.val).take 8
    simpa only [q29] using out29
  obtain ⟨f,ff,out30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 8 (by decide) hw8 8 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8 := ff
  have q31 : (rows.getD (base+31) []).take 8=late31 i a b c d e f := by
    change (rows.getD (base+31) []).take 8=
      (step 30 ((rows.getD (base+30) []).take 8) f.val).take 8 at out30
    change (rows.getD (base+31) []).take 8=(step 30 (late30 i a b c d e) f.val).take 8
    simpa only [q30] using out30
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8,
    Nat.lt_succ_of_le (ports31.2.2.2.2.1 8)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8 := rfl
  have value25 : (rows.getD (base+25) []).getD 8 0=7+i.val :=
    take_value _ _ 9 8 (by decide) entry25
  have gate25 := actual_gate width rows hc (base+25) 8
    (phase_lt base 25 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    (7+i.val) a.val 0 value25 acut.symm cut25
  have gate27 := actual_gate width rows hc (base+27) 8
    (phase_lt base 27 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    ((late27 i a b).getD 8 0) c.val 1
    (take_value _ _ 9 8 (by decide) q27) ccut.symm cut27
  have gate28 := actual_gate width rows hc (base+28) 8
    (phase_lt base 28 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    ((late28 i a b c).getD 8 0) d.val 0
    (take_value _ _ 9 8 (by decide) q28) dcut.symm cut28
  have gate29 := actual_gate width rows hc (base+29) 7
    (phase_lt base 29 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    ((late29 i a b c d).getD 7 0) e.val 1
    (take_value _ _ 8 7 (by decide) q29) ecut.symm cut29
  have gate31 := actual_gate width rows hc (base+31) 7
    (phase_lt base 31 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    ((late31 i a b c d e f).getD 7 0) g.val 0
    (take_value _ _ 8 7 (by decide) q31) gcut.symm cut31
  have chosen := late_certificate i a b c d e f g gate25 gate27 gate28 gate29 gate31
  have selected : LateProfile i.val a.val c.val d.val e.val f.val
      ((rows.getD (base+27) []).take 9) ((rows.getD (base+28) []).take 9)
      ((rows.getD (base+29) []).take 8) ((rows.getD (base+30) []).take 8)
      ((rows.getD (base+31) []).take 8) := by
    simpa only [q27,q28,q29,q30,q31] using chosen
  exact ⟨a,b,c,d,e,f,g,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    q25 := entry25
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    q30 := q30
    q31 := q31
    selected := selected }⟩

private theorem inlet_bounds (b c : Fin 2) (nz : ¬(b.val=0 ∧ c.val=0)) :
    1≤2*b.val+c.val ∧ 2*b.val+c.val≤3 := by
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem inlet_index (n : Nat) (lo : 1≤n) (hi : n≤3) : n-1<3 := by
  omega

private theorem inlet_value (b c : Nat) (lo : 1≤2*b+c) :
    7+(2*b+c-1)=6+2*b+c := by
  omega

private theorem inlet_selected (b c : Fin 2) (i : Nat)
    (link : 7+i=6+2*b.val+c.val) (zero : i=0) :
    b.val=0 ∧ c.val=1 := by
  have hb := b.isLt
  have hc := c.isLt
  omega

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13ReturnNineNext.OriginalProfile rows base k11
  first : ∃ b c d : Fin 2, FirstActualProfile rows base b c d
  late : ∃ i : Fin 3, ∃ a b c d e f g : Fin 2,
    LateActualProfile rows base i a b c d e f g
  eleventh17 : (rows.getD (base+17) []).getD 10 0=10
  cut22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10=0
  cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=1
  ninth25 : (rows.getD (base+25) []).getD 8 0=7
  cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=1
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9=1
  cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9=0
  cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1
  q27 : (rows.getD (base+27) []).take 9=[14,13,6,4,5,8,8,9,14]
  q28 : (rows.getD (base+28) []).take 9=[9,7,13,8,10,16,17,9,9]
  q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,9]
  q30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,9]
  future31 : ∃ f : Fin 2,
    f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8 ∧
      (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,6+f.val]

theorem caps_original_nine_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9)
    (eleven : (rows.getD (base+17) []).getD 10 0=10) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal13ReturnNineNext.caps_original_nine_next_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤12) hw
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤12) hw
  have seed :
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0 ∧
      (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,9] := by
    rcases prior.future21 with first | second
    · have mismatch : (9 : Nat)=10 := first.1.symm.trans eleven
      omega
    · exact ⟨second.2.2.1,second.2.2.2⟩
  obtain ⟨B22,C23,D24,first⟩ := caps_first_profile
    width rows hc base hb hw10 seed.2 seed.1
  have nonzero : ¬(B22.val=0 ∧ C23.val=0) := by
    intro zeros
    exact caps_phase22_tenth_low_dead_excluded width rows hc base hb hw10
      seed.2 first.selected.1 seed.1
      (first.bcut.symm.trans zeros.1) (first.ccut.symm.trans zeros.2)
  have bounds := inlet_bounds B22 C23 nonzero
  let i : Fin 3 := ⟨2*B22.val+C23.val-1,
    inlet_index _ bounds.1 bounds.2⟩
  have ival : 7+i.val=6+2*B22.val+C23.val :=
    inlet_value B22.val C23.val bounds.1
  have raw25 : (rows.getD (base+25) []).take 9=
      [8,12,10,1,1,7,15,13,6+2*B22.val+C23.val] :=
    first.selected.2.2.2
  have entry25 : (rows.getD (base+25) []).take 9=
      [8,12,10,1,1,7,15,13,7+i.val] := by
    rw [ival]
    exact raw25
  have eighth25 : (rows.getD (base+25) []).getD 7 0=13 :=
    take_value _ _ 9 7 (by decide) entry25
  have cut25eight : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0 := by
    rcases prior.prior.prior.source with low | high
    · exact low.2
    · have mismatch : (13 : Nat)=17 := eighth25.symm.trans high.1
      omega
  obtain ⟨a,b,c,d,e,f,g,late⟩ := caps_late_profile
    width rows hc base hb hw9 i entry25 cut25eight
    prior.prior.prior.cut27 prior.prior.prior.cut28
    prior.prior.prior.cut29 prior.prior.prior.cut31
  obtain ⟨izero,aone,cone,dzero,eone,q27,q28,q29,q30,q31⟩ := late.selected
  have source := inlet_selected B22 C23 i.val ival izero
  have ninth25 : (rows.getD (base+25) []).getD 8 0=7 := by
    have value : (rows.getD (base+25) []).getD 8 0=7+i.val :=
      take_value _ _ 9 8 (by decide) entry25
    simpa only [izero,Nat.add_zero] using value
  exact ⟨hw,{
    prior := prior
    first := ⟨B22,C23,D24,first⟩
    late := ⟨i,a,b,c,d,e,f,g,late⟩
    eleventh17 := eleven
    cut22 := first.bcut.symm.trans source.1
    cut23 := first.ccut.symm.trans source.2
    ninth25 := ninth25
    cut25 := late.acut.symm.trans aone
    cut27 := late.ccut.symm.trans cone
    cut28 := late.dcut.symm.trans dzero
    cut29 := late.ecut.symm.trans eone
    q27 := q27
    q28 := q28
    q29 := q29
    q30 := q30
    future31 := ⟨f,late.fcut,q31⟩ }⟩

theorem caps_original_nine_ten_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9)
    (eleven : (rows.getD (base+17) []).getD 10 0=10) :
    12≤width ∧
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=1 ∧
    (rows.getD (base+25) []).getD 8 0=7 ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9=1 ∧
    highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1 ∧
    (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,9] := by
  obtain ⟨hw,p⟩ := caps_original_nine_ten_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine eleven
  exact ⟨hw,p.cut22,p.cut23,p.ninth25,p.cut25,p.cut27,p.cut28,p.cut29,p.q29⟩

#print axioms caps_first_profile
#print axioms caps_phase22_tenth_low_dead_excluded
#print axioms caps_late_profile
#print axioms caps_original_nine_ten_profile
#print axioms caps_original_nine_ten_ports
end W20ScalarT240.Terminal13NineTenReturn
