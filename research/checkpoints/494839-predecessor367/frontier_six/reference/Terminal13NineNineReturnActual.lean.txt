import P196.W20ScalarT240.Terminal13NineNineReturnAlgebra
import P196.W20ScalarT240.Terminal21ThirteenTenthFiveClosedActual
import P196.W20ScalarT240.Terminal13NineTenClosedActual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13NineNineReturn
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤33) : base+t<240 := by omega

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
    (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10
  q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,6]
  q22 : (rows.getD (base+22) []).take 10=first22 a
  q23 : (rows.getD (base+23) []).take 10=first23 a b
  q24 : (rows.getD (base+24) []).take 10=first24 a b c
  q25 : (rows.getD (base+25) []).take 9=first25 a b c d
  selected : FirstProfile a.val c.val
    ((rows.getD (base+22) []).take 10) ((rows.getD (base+23) []).take 10)
    ((rows.getD (base+24) []).take 10) ((rows.getD (base+25) []).take 9)

theorem caps_phase21_tenth_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,6]) :
    ∃ a b c d : Fin 2, FirstActualProfile rows base a b c d := by
  obtain ⟨a,aa,out21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10 := aa
  have q22 : (rows.getD (base+22) []).take 10=first22 a := by
    change (rows.getD (base+22) []).take 10=
      (step 21 ((rows.getD (base+21) []).take 10) a.val).take 10 at out21
    change (rows.getD (base+22) []).take 10=
      (step 21 [9,5,13,8,14,16,8,9,13,6] a.val).take 10
    simpa only [entry21] using out21
  obtain ⟨b,bb,out22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10 := bb
  have q23 : (rows.getD (base+23) []).take 10=first23 a b := by
    change (rows.getD (base+23) []).take 10=
      (step 22 ((rows.getD (base+22) []).take 10) b.val).take 10 at out22
    change (rows.getD (base+23) []).take 10=(step 22 (first22 a) b.val).take 10
    simpa only [q22] using out22
  obtain ⟨c,cc,out23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10 := cc
  have q24 : (rows.getD (base+24) []).take 10=first24 a b c := by
    change (rows.getD (base+24) []).take 10=
      (step 23 ((rows.getD (base+23) []).take 10) c.val).take 10 at out23
    change (rows.getD (base+24) []).take 10=(step 23 (first23 a b) c.val).take 10
    simpa only [q23] using out23
  obtain ⟨d,dd,out24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10 := dd
  have q25 : (rows.getD (base+25) []).take 9=first25 a b c d := by
    change (rows.getD (base+25) []).take 9=
      (step 24 ((rows.getD (base+24) []).take 10) d.val).take 9 at out24
    change (rows.getD (base+25) []).take 9=(step 24 (first24 a b c) d.val).take 9
    simpa only [q24] using out24
  have chosen := first_certificate a b c d
  have selected : FirstProfile a.val c.val
      ((rows.getD (base+22) []).take 10) ((rows.getD (base+23) []).take 10)
      ((rows.getD (base+24) []).take 10) ((rows.getD (base+25) []).take 9) := by
    simpa only [q22,q23,q24,q25] using chosen
  exact ⟨a,b,c,d,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q21 := entry21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    selected := selected }⟩

theorem caps_phase29_eighth_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,9])
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1) :
    False := by
  obtain ⟨a,aa,out29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8 := aa
  have aone : a=(1 : Fin 2) := Fin.ext (acut.trans cut29)
  subst a
  have q30raw : (rows.getD (base+30) []).take 8=nine30 := by
    change (rows.getD (base+30) []).take 8=
      (step 29 ((rows.getD (base+29) []).take 8) 1).take 8 at out29
    change (rows.getD (base+30) []).take 8=(step 29 [17,11,12,9,8,15,7,9] 1).take 8
    simpa only [entry29] using out29
  obtain ⟨f,ff,out30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 8 (by decide) hw8 8 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8 := ff
  have q31raw : (rows.getD (base+31) []).take 8=nine31 f := by
    change (rows.getD (base+31) []).take 8=
      (step 30 ((rows.getD (base+30) []).take 8) f.val).take 8 at out30
    change (rows.getD (base+31) []).take 8=(step 30 nine30 f.val).take 8
    simpa only [q30raw] using out30
  have selected := nine_certificate f
  have q30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,9] :=
    q30raw.trans selected.1
  have q31 : (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,6+f.val] :=
    q31raw.trans selected.2
  have sum := Terminal13NineTenClosed.caps_phase30_eighth_sum
    width rows hc base hb hw8 entry29 q30 cut29
  obtain ⟨g,gg,out31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 8 (by decide) hw8 8 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8 := gg
  have q32 : (rows.getD (base+32) []).take 8=Terminal13NineTenClosed.return32 f g := by
    change (rows.getD (base+32) []).take 8=
      (step 31 ((rows.getD (base+31) []).take 8) g.val).take 8 at out31
    change (rows.getD (base+32) []).take 8=
      (step 31 [8,10,9,15,8,10,8,6+f.val] g.val).take 8
    simpa only [q31] using out31
  obtain ⟨h,hh,out32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 8 (by decide) hw8 7 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 8 := hh
  have q33 : (rows.getD (base+33) []).take 7=Terminal13NineTenClosed.return33 f g h := by
    change (rows.getD (base+33) []).take 7=
      (step 32 ((rows.getD (base+32) []).take 8) h.val).take 7 at out32
    change (rows.getD (base+33) []).take 7=
      (step 32 (Terminal13NineTenClosed.return32 f g) h.val).take 7
    simpa only [q32] using out32
  have opposite : f.val+g.val=1 := by
    rw [fcut,gcut]
    exact sum
  have future := Terminal13NineTenClosed.return_certificate f g h opposite
  have entry33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,12+f.val] :=
    q33.trans future.2
  exact Terminal13NineTenClosed.caps_phase33_seventh_twelve_thirteen_excluded
    width rows hc base hb (Nat.le_trans (by decide : 7≤8) hw8) f entry33

theorem caps_phase25_ninth_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (i : Fin 3)
    (entry25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,7+i.val])
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0)
    (cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8=1)
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0)
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7=1)
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7=0) :
    False := by
  obtain ⟨a,b,c,d,e,f,g,p⟩ := Terminal13NineTenReturn.caps_late_profile
    width rows hc base hb hw9 i entry25 cut25 cut27 cut28 cut29 cut31
  obtain ⟨_,_,_,_,eone,_,_,q29,_,_⟩ := p.selected
  have inlet29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1 :=
    p.ecut.symm.trans eone
  exact caps_phase29_eighth_nine_excluded width rows hc base hb
    (Nat.le_trans (by decide : 8≤9) hw9) q29 inlet29

structure LateActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (a b c d e f g : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 9
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8
  gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8
  q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,5+i.val]
  q26 : (rows.getD (base+26) []).take 9=late26 i a
  q27 : (rows.getD (base+27) []).take 9=late27 i a b
  q28 : (rows.getD (base+28) []).take 9=late28 i a b c
  q29 : (rows.getD (base+29) []).take 8=late29 i a b c d
  q30 : (rows.getD (base+30) []).take 8=late30 i a b c d e
  q31 : (rows.getD (base+31) []).take 8=late31 i a b c d e f
  selected : LateProfile i.val a.val c.val d.val e.val f.val g.val
    ((rows.getD (base+27) []).take 9) ((rows.getD (base+28) []).take 9)
    ((rows.getD (base+29) []).take 8) ((rows.getD (base+30) []).take 8)
    ((rows.getD (base+31) []).take 8)
  inlet25 : a.val=1
  values29 : (rows.getD (base+29) []).getD 7 0=10 ∨
    (rows.getD (base+29) []).getD 7 0=11 ∨
    (rows.getD (base+29) []).getD 7 0=14 ∨
    (rows.getD (base+29) []).getD 7 0=15

theorem caps_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (i : Fin 2)
    (entry25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,5+i.val])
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
    change (rows.getD (base+26) []).take 9=(step 25 ([8,12,10,1,1,7,15,13,5+i.val]) a.val).take 9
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
  have value25 : (rows.getD (base+25) []).getD 8 0=5+i.val :=
    take_value _ _ 9 8 (by decide) entry25
  have gate25 := actual_gate width rows hc (base+25) 8
    (phase_lt base 25 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    (5+i.val) a.val 0 value25 acut.symm cut25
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
  have selected : LateProfile i.val a.val c.val d.val e.val f.val g.val
      ((rows.getD (base+27) []).take 9) ((rows.getD (base+28) []).take 9)
      ((rows.getD (base+29) []).take 8) ((rows.getD (base+30) []).take 8)
      ((rows.getD (base+31) []).take 8) := by
    simpa only [q27,q28,q29,q30,q31] using chosen
  have no_nine :
      (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,9] → e.val=1 → False := by
    intro entryNine one
    exact caps_phase29_eighth_nine_excluded width rows hc base hb hw8
      entryNine (ecut.symm.trans one)
  have refined := late_ports i.val a.val c.val d.val e.val f.val g.val
    _ _ _ _ _ selected no_nine
  have same29 : ((rows.getD (base+29) []).take 8).getD 7 0=
      (rows.getD (base+29) []).getD 7 0 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show (7 : Nat)<8 by decide,↓reduceIte]
  have values29 :
      (rows.getD (base+29) []).getD 7 0=10 ∨
      (rows.getD (base+29) []).getD 7 0=11 ∨
      (rows.getD (base+29) []).getD 7 0=14 ∨
      (rows.getD (base+29) []).getD 7 0=15 := by
    simpa only [same29] using refined.2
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
    selected := selected
    inlet25 := refined.1
    values29 := values29 }⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  closed : Terminal13NineTenClosed.OriginalProfile rows base k11
  prior : Terminal21ThirteenTenthFiveClosed.OriginalProfile rows base k11
  first : ∃ a b c d : Fin 2, FirstActualProfile rows base a b c d
  late : ∃ i a b c d e f g : Fin 2,
    i.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10 ∧
    LateActualProfile rows base i a b c d e f g
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0
  cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=1
  ninth25 : (rows.getD (base+25) []).getD 8 0=5 ∨
    (rows.getD (base+25) []).getD 8 0=6
  values29 : (rows.getD (base+29) []).getD 7 0=10 ∨
    (rows.getD (base+29) []).getD 7 0=11 ∨
    (rows.getD (base+29) []).getD 7 0=14 ∨
    (rows.getD (base+29) []).getD 7 0=15

theorem caps_original_nine_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,closed⟩ := Terminal13NineTenClosed.caps_original_nine_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  have prior := (Terminal21ThirteenTenthFiveClosed.caps_original_nine_nine_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
      nine closed.eleventh17).2
  have old := prior.prior.prior.prior
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤12) hw
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤12) hw
  obtain ⟨A,B,C,D,first⟩ := caps_phase21_tenth_six_profile
    width rows hc base hb hw10 prior.q21
  have raw25 : (rows.getD (base+25) []).take 9=
      [8,12,10,1,1,7,15,13,5+2*A.val+C.val] :=
    first.selected.2.2.2
  have eighth25 : (rows.getD (base+25) []).getD 7 0=13 :=
    take_value _ _ 9 7 (by decide) raw25
  have cut25eight : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0 := by
    rcases old.source with low | high
    · exact low.2
    · have mismatch : (13 : Nat)=17 := eighth25.symm.trans high.1
      omega
  have Azero : A.val=0 := by
    have choices : A.val=0 ∨ A.val=1 := by
      have bound := A.isLt
      omega
    rcases choices with zero | one
    · exact zero
    · let i : Fin 3 := ⟨C.val,Nat.lt_trans C.isLt (by decide : 2<3)⟩
      have link : 7+i.val=5+2*A.val+C.val := by
        change 7+C.val=5+2*A.val+C.val
        omega
      have high25 : (rows.getD (base+25) []).take 9=
          [8,12,10,1,1,7,15,13,7+i.val] := by
        rw [link]
        exact raw25
      exact False.elim (caps_phase25_ninth_high_excluded
        width rows hc base hb hw9 i high25 cut25eight
        old.cut27 old.cut28 old.cut29 old.cut31)
  have entry25 : (rows.getD (base+25) []).take 9=
      [8,12,10,1,1,7,15,13,5+C.val] := by
    simpa only [Azero,Nat.mul_zero,Nat.add_zero] using raw25
  obtain ⟨a,b,c,d,e,f,g,late⟩ := caps_late_profile
    width rows hc base hb hw9 C entry25 cut25eight
    old.cut27 old.cut28 old.cut29 old.cut31
  have value25 : (rows.getD (base+25) []).getD 8 0=5+C.val :=
    take_value _ _ 9 8 (by decide) entry25
  have ninth25 : (rows.getD (base+25) []).getD 8 0=5 ∨
      (rows.getD (base+25) []).getD 8 0=6 := by
    have choices : C.val=0 ∨ C.val=1 := by
      have bound := C.isLt
      omega
    rcases choices with zero | one
    · exact Or.inl (by simpa only [zero,Nat.add_zero] using value25)
    · exact Or.inr (by simpa only [one] using value25)
  exact ⟨hw,{
    closed := closed
    prior := prior
    first := ⟨A,B,C,D,first⟩
    late := ⟨C,a,b,c,d,e,f,g,first.ccut,late⟩
    cut21 := first.acut.symm.trans Azero
    cut25 := late.acut.symm.trans late.inlet25
    ninth25 := ninth25
    values29 := late.values29 }⟩

theorem caps_original_nine_return_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) :
    12≤width ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0 ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=1 ∧
    ((rows.getD (base+25) []).getD 8 0=5 ∨ (rows.getD (base+25) []).getD 8 0=6) ∧
    ((rows.getD (base+29) []).getD 7 0=10 ∨
      (rows.getD (base+29) []).getD 7 0=11 ∨
      (rows.getD (base+29) []).getD 7 0=14 ∨
      (rows.getD (base+29) []).getD 7 0=15) := by
  obtain ⟨hw,p⟩ := caps_original_nine_return_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  exact ⟨hw,p.cut21,p.cut25,p.ninth25,p.values29⟩

#print axioms caps_phase21_tenth_six_profile
#print axioms caps_phase29_eighth_nine_excluded
#print axioms caps_phase25_ninth_high_excluded
#print axioms caps_late_profile
#print axioms caps_original_nine_return_profile
#print axioms caps_original_nine_return_ports
end W20ScalarT240.Terminal13NineNineReturn
