import P196.W20ScalarT240.Terminal25FifteenEighthAlgebra
import P196.W20ScalarT240.Terminal25FifteenLow31Actual
import P196.W20ScalarT240.Terminal33NineNineClosed
import P196.W20ScalarT240.Terminal13TwelveSixJoinedActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal25FifteenEighth
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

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

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
      cases n with
      | zero => rfl
      | succ n =>
          exact congrArg (fun p : List Nat => z::p)
            (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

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

private theorem early_range (x a c d e : Nat) (q27 q28 q29 : List Nat)
    (p : EarlyProfile x a c d e q27 q28 q29) (hc : c≤1) (hd : d≤1) :
    7≤q29.getD 6 0 ∧ q29.getD 6 0≤9 := by
  rcases p with low | high
  · rw [low.2.2.2.2]
    change 7≤7+d ∧ 7+d≤9
    omega
  · rw [high.2.2.2.1]
    change 7≤8+c ∧ 8+c≤9
    omega

private theorem rebase_three (v : Nat) (hl : 7≤v) (hu : v≤9) :
    v-7<3 ∧ v=7+(v-7) := by omega

private theorem bit_cases (v : Nat) (h : v≤1) : v=0 ∨ v=1 := by omega

private theorem seven_add_zero (v : Nat) (h : 7+v=7) : v=0 := by omega

private theorem eight_add_ne_seven (v : Nat) : 8+v≠7 := by omega

structure EarlyActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+25) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 8
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7
  q25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,15,x.val]
  q26 : (rows.getD (base+26) []).take 8=early26 x a
  q27 : (rows.getD (base+27) []).take 8=early27 x a b
  q28 : (rows.getD (base+28) []).take 8=early28 x a b c
  q29 : (rows.getD (base+29) []).take 7=early29 x a b c d
  selected : EarlyProfile x.val a.val c.val d.val e.val
    ((rows.getD (base+27) []).take 8) ((rows.getD (base+28) []).take 8)
    ((rows.getD (base+29) []).take 7)

theorem caps_phase25_fifteen_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry : (rows.getD (base+25) []).take 7=[8,12,10,1,1,7,15])
    (h25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1)
    (h27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7=1)
    (h29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=0) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, EarlyActualProfile rows base x a b c d e := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let x0 := (rows.getD (base+25) []).getD 7 0
  have raw25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,15,x0] := by
    rw [take_succ_getD _ 7
      (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8),entry]
    rfl
  have xb : x0≤18 := ports25.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw25]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,15,x.val] := raw25
  obtain ⟨a,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8 := aa
  have q26 : (rows.getD (base+26) []).take 8=early26 x a := by
    change (rows.getD (base+26) []).take 8=
      (step 25 ((rows.getD (base+25) []).take 8) a.val).take 8 at forward25
    change (rows.getD (base+26) []).take 8=(step 25 ([8,12,10,1,1,7,15,x.val]) a.val).take 8
    simpa only [q25] using forward25
  obtain ⟨b,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 8 (by decide) hw8 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 8 := bb
  have q27 : (rows.getD (base+27) []).take 8=early27 x a b := by
    change (rows.getD (base+27) []).take 8=
      (step 26 ((rows.getD (base+26) []).take 8) b.val).take 8 at forward26
    change (rows.getD (base+27) []).take 8=(step 26 (early26 x a) b.val).take 8
    simpa only [q26] using forward26
  obtain ⟨c,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 8 (by decide) hw8 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8 := cc
  have q28 : (rows.getD (base+28) []).take 8=early28 x a b c := by
    change (rows.getD (base+28) []).take 8=
      (step 27 ((rows.getD (base+27) []).take 8) c.val).take 8 at forward27
    change (rows.getD (base+28) []).take 8=(step 27 (early27 x a b) c.val).take 8
    simpa only [q27] using forward27
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 8 (by decide) hw8 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8 := dd
  have q29 : (rows.getD (base+29) []).take 7=early29 x a b c d := by
    change (rows.getD (base+29) []).take 7=
      (step 28 ((rows.getD (base+28) []).take 8) d.val).take 7 at forward28
    change (rows.getD (base+29) []).take 7=(step 28 (early28 x a b c) d.val).take 7
    simpa only [q28] using forward28
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7,
    Nat.lt_succ_of_le (ports29.2.2.2.2.1 7)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7 := rfl
  have gate25 := actual_gate width rows hc (base+25) 7
    (phase_lt base 25 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    x.val a.val 1 rfl acut.symm h25
  have gate27 := actual_gate width rows hc (base+27) 7
    (phase_lt base 27 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    ((early27 x a b).getD 7 0) c.val 1
    (take_value _ _ 8 7 (by decide) q27) ccut.symm h27
  have gate29 := actual_gate width rows hc (base+29) 6
    (phase_lt base 29 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
    ((early29 x a b c d).getD 6 0) e.val 0
    (take_value _ _ 7 6 (by decide) q29) ecut.symm h29
  have selected := early_certificate x a b c d e gate25 gate27 gate29
  exact ⟨x,a,b,c,d,e,{
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q25 := q25
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    selected := by simpa only [q27,q28,q29] using selected }⟩

private theorem below_five (v : Nat) (h : ¬5≤v) : v≤3 ∨ v=4 := by omega

private theorem caps_phase33_sixth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+33) []).take 5=[10,1,2,11,9]) :
    5≤(rows.getD (base+33) []).getD 5 0 ∧
    (rows.getD (base+33) []).getD 5 0≠9 := by
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have full : (rows.getD (base+33) []).take 6=
      [10,1,2,11,9,(rows.getD (base+33) []).getD 5 0] := by
    rw [take_succ_getD _ 5
      (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6),entry]
    rfl
  constructor
  · by_cases lower : 5≤(rows.getD (base+33) []).getD 5 0
    · exact lower
    · rcases below_five _ lower with small | four
      · let z : Fin 4 := ⟨(rows.getD (base+33) []).getD 5 0,
          Nat.lt_succ_of_le small⟩
        exact False.elim (Terminal17ReturnSevenFourteen.caps_phase33_small_sixth_excluded
          width rows hc base hb hw6 z full)
      · have fixed : (rows.getD (base+33) []).take 6=[10,1,2,11,9,4] := by
          simpa only [four] using full
        exact False.elim (Terminal33NineFourClosed.caps_phase33_nine_four_excluded
          width rows hc base hb hw6 fixed)
  · intro nine
    have fixed : (rows.getD (base+33) []).take 6=[10,1,2,11,9,9] := by
      simpa only [nine] using full
    exact Terminal33NineNineClosed.caps_phase33_nine_nine_excluded
      width rows hc base hb hw6 fixed

structure LateActualProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 3) (e f g h j : Fin 2) : Prop where
  yval : (rows.getD (base+29) []).getD 6 0=7+y.val
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 7
  gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7
  hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 7
  jcut : j.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6
  q29 : (rows.getD (base+29) []).take 7=[17,11,12,9,8,15,7+y.val]
  q30 : (rows.getD (base+30) []).take 7=late30 y e
  q31 : (rows.getD (base+31) []).take 7=late31 y e f
  q32 : (rows.getD (base+32) []).take 7=late32 y e f g
  q33 : (rows.getD (base+33) []).take 6=late33 y e f g h
  selected : LateProfile y.val e.val g.val
    ((rows.getD (base+30) []).take 7) ((rows.getD (base+31) []).take 7)
    ((rows.getD (base+32) []).take 7) ((rows.getD (base+33) []).take 6)

theorem caps_phase29_seven_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry29 : (rows.getD (base+29) []).take 6=[17,11,12,9,8,15])
    (lower29 : 7≤(rows.getD (base+29) []).getD 6 0)
    (upper29 : (rows.getD (base+29) []).getD 6 0≤9)
    (h29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=0)
    (h31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6=0)
    (h33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=0)
    (entry33 : (rows.getD (base+33) []).take 5=[10,1,2,11,9]) :
    ∃ y : Fin 3, ∃ e f g h j : Fin 2, LateActualProfile rows base y e f g h j := by
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have yfact := rebase_three _ lower29 upper29
  let y : Fin 3 := ⟨(rows.getD (base+29) []).getD 6 0-7,yfact.1⟩
  have yval : (rows.getD (base+29) []).getD 6 0=7+y.val := yfact.2
  have q29 : (rows.getD (base+29) []).take 7=[17,11,12,9,8,15,7+y.val] := by
    rw [take_succ_getD _ 6
      (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7),entry29,yval]
    rfl
  obtain ⟨e,ee,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 7 (by decide) hw7 7 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7 := ee
  have q30 : (rows.getD (base+30) []).take 7=late30 y e := by
    change (rows.getD (base+30) []).take 7=
      (step 29 ((rows.getD (base+29) []).take 7) e.val).take 7 at forward29
    change (rows.getD (base+30) []).take 7=(step 29 ([17,11,12,9,8,15,7+y.val]) e.val).take 7
    simpa only [q29] using forward29
  obtain ⟨f,ff,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 7 (by decide) hw7 7 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 7 := ff
  have q31 : (rows.getD (base+31) []).take 7=late31 y e f := by
    change (rows.getD (base+31) []).take 7=
      (step 30 ((rows.getD (base+30) []).take 7) f.val).take 7 at forward30
    change (rows.getD (base+31) []).take 7=(step 30 (late30 y e) f.val).take 7
    simpa only [q30] using forward30
  obtain ⟨g,gg,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 7 (by decide) hw7 7 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7 := gg
  have q32 : (rows.getD (base+32) []).take 7=late32 y e f g := by
    change (rows.getD (base+32) []).take 7=
      (step 31 ((rows.getD (base+31) []).take 7) g.val).take 7 at forward31
    change (rows.getD (base+32) []).take 7=(step 31 (late31 y e f) g.val).take 7
    simpa only [q31] using forward31
  obtain ⟨h,hh,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 7 (by decide) hw7 6 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 7 := hh
  have q33 : (rows.getD (base+33) []).take 6=late33 y e f g h := by
    change (rows.getD (base+33) []).take 6=
      (step 32 ((rows.getD (base+32) []).take 7) h.val).take 6 at forward32
    change (rows.getD (base+33) []).take 6=(step 32 (late32 y e f g) h.val).take 6
    simpa only [q32] using forward32
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let j : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 6)⟩
  have jcut : j.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6 := rfl
  have gate29 := actual_gate width rows hc (base+29) 6
    (phase_lt base 29 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    (7+y.val) e.val 0 yval ecut.symm h29
  have gate31 := actual_gate width rows hc (base+31) 6
    (phase_lt base 31 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    ((late31 y e f).getD 6 0) g.val 0
    (take_value _ _ 7 6 (by decide) q31) gcut.symm h31
  have value33 := take_value _ _ 6 5 (by decide) q33
  have gate33 := actual_gate width rows hc (base+33) 5
    (phase_lt base 33 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
    ((late33 y e f g h).getD 5 0) j.val 0 value33 jcut.symm h33
  have bounds := caps_phase33_sixth_bounds width rows hc base hb
    (Nat.le_trans (by decide : 6≤7) hw7) entry33
  rw [value33] at bounds
  have selected := late_certificate y e f g h j gate29 gate31 gate33 bounds.1 bounds.2
  exact ⟨y,e,f,g,h,j,{
    yval := yval
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    jcut := jcut
    q29 := q29
    q30 := q30
    q31 := q31
    q32 := q32
    q33 := q33
    selected := by simpa only [q30,q31,q32,q33] using selected }⟩

private theorem moving28_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+28-1=base+27 ∧ (base+27+1)%240=base+28 ∧
    (base+28+1)%240=base+29 ∧
    clock (base+28-1)=0 ∧ advance (base+28-1)≠1 ∧
    clock (base+28)=1 ∧ advance (base+28)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase28_nine_dual_forces29_high
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (q28 : (rows.getD (base+28) []).take 8=[9,7,13,8,10,16,17,9])
    (h28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0) :
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7=1 := by
  obtain ⟨prev,next27,next28,clockA,advanceA,clockB,advanceB⟩ := moving28_phases base hb
  have raw27 := actual_edge width rows hc (base+27) (phase_lt base 27 hb (by decide))
  have edgeA : edgeB width (base+28-1) (rows.getD (base+27) [])
      (rows.getD (base+28) [])=true := by
    simpa only [prev,next27] using raw27
  have raw28 := actual_edge width rows hc (base+28) (phase_lt base 28 hb (by decide))
  have edgeB' : edgeB width (base+28) (rows.getD (base+28) [])
      (rows.getD (base+29) [])=true := by
    simpa only [next28] using raw28
  have lowB : lowCarryAt (rows.getD (base+28) [])
      (leftLow (base+28) (cut (base+28))) 8=1 := by
    change (norm ((rows.getD (base+28) []).take 8)
      (leftLow (base+28) (cut (base+28)))).2=1
    rw [q28]
    exact low28_exit _ (leftLow_le_one _ _)
  have ports28 := edge_ports width (base+28) _ _ edgeB'
  have value28 : (rows.getD (base+28) []).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) q28
  have prevB : highDigitAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7=9 := by
    rw [highDigitAt_eq _ _ 7
      (by rw [ports28.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)]
    change ((rows.getD (base+28) []).getD 7 0+
      highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8)%10=9
    rw [value28,h28]
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  rcases bit_cases _ (ports29.2.2.2.2.1 7) with zero | one
  · exact False.elim (MovingColumnDualTrap.moving_no_dual_trap width (base+28)
      (rows.getD (base+27) []) (rows.getD (base+28) []) (rows.getD (base+29) [])
      edgeA edgeB' clockA advanceA clockB advanceB 8 (by decide) hw8 lowB h28
      (by simpa only [next28] using zero) prevB)
  · exact one

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  joined : Terminal13TwelveSixJoined.ActualProfile rows base k11
  prior : Terminal25FifteenLow31.OriginalProfile rows base k11
  early : ∃ x : Fin 19, ∃ a b c d e : Fin 2, EarlyActualProfile rows base x a b c d e
  late : ∃ y : Fin 3, ∃ e f g h j : Fin 2, LateActualProfile rows base y e f g h j
  source : ((rows.getD (base+25) []).getD 7 0=13 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0) ∨
    ((rows.getD (base+25) []).getD 7 0=17 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1)
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8=1
  cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0
  cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7=1
  cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7=0
  q27 : (rows.getD (base+27) []).take 8=[14,13,6,4,5,8,8,9]
  q28 : (rows.getD (base+28) []).take 8=[9,7,13,8,10,16,17,9]
  q29 : (rows.getD (base+29) []).take 7=[17,11,12,9,8,15,7]
  q30 : (rows.getD (base+30) []).take 7=[15,4,5,9,18,10,16]
  q31 : (rows.getD (base+31) []).take 7=[8,10,9,15,8,10,8]
  q32 : (rows.getD (base+32) []).take 7=[18,1,0,11,18,0,17]
  q33 : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8]

theorem caps_original_fifteen_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,joined⟩ := Terminal13TwelveSixJoined.caps_original_joined_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have seven : (rows.getD (base+25) []).getD 5 0=7 :=
    take_value _ _ 6 5 (by decide) joined.q25
  obtain ⟨_hw11,prior⟩ := Terminal25FifteenLow31.caps_original_seven_low31_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth seven
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤12) hw
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤12) hw
  obtain ⟨x,a,b,c,d,e,early⟩ := caps_phase25_fifteen_eighth_profile
    width rows hc base hb hw8 prior.q25 prior.cut25 prior.cut27 prior.cut29
  have bounds := early_range x.val a.val c.val d.val e.val _ _ _ early.selected
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
  have value29 := take_value (rows.getD (base+29) [])
    ((rows.getD (base+29) []).take 7) 7 6 (by decide) rfl
  rw [←value29] at bounds
  obtain ⟨y,E,F,G,H,J,late⟩ := caps_phase29_seven_nine_profile
    width rows hc base hb hw7 prior.q29 bounds.1 bounds.2
    prior.cut29 prior.cut31 joined.future.prior.cut33 prior.q33
  have seven29 : (rows.getD (base+29) []).getD 6 0=7 := by
    simpa only [late.selected.1,Nat.add_zero] using late.yval
  have chosen :
      ((x.val=13 ∧ a.val=0) ∨ (x.val=17 ∧ a.val=1)) ∧ c.val=1 ∧
      (rows.getD (base+27) []).take 8=[14,13,6,4,5,8,8,9] ∧
      (rows.getD (base+28) []).take 8=[9,7,13,8,10,16,17,9] ∧ d.val=0 := by
    rcases early.selected with low | high
    · have val : (rows.getD (base+29) []).getD 6 0=7+d.val :=
        take_value _ _ 7 6 (by decide) low.2.2.2.2
      have dzero : d.val=0 := seven_add_zero d.val (val.symm.trans seven29)
      exact ⟨low.1,low.2.1,low.2.2.1,low.2.2.2.1,dzero⟩
    · have val : (rows.getD (base+29) []).getD 6 0=8+c.val :=
        take_value _ _ 7 6 (by decide) high.2.2.2.1
      exact False.elim (eight_add_ne_seven c.val (val.symm.trans seven29))
  have cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0 :=
    early.dcut.symm.trans chosen.2.2.2.2
  have cut29 := caps_phase28_nine_dual_forces29_high
    width rows hc base hb hw8 chosen.2.2.2.1 cut28
  have Eone : E.val=1 := late.ecut.trans cut29
  have fixed := late.selected.2 Eone
  have q29 : (rows.getD (base+29) []).take 7=[17,11,12,9,8,15,7] := by
    simpa only [late.selected.1,Nat.add_zero] using late.q29
  have source :
      ((rows.getD (base+25) []).getD 7 0=13 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0) ∨
      ((rows.getD (base+25) []).getD 7 0=17 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1) := by
    rcases chosen.1 with first | second
    · exact Or.inl ⟨early.xval.symm.trans first.1,early.acut.symm.trans first.2⟩
    · exact Or.inr ⟨early.xval.symm.trans second.1,early.acut.symm.trans second.2⟩
  exact ⟨hw,{
    joined := joined
    prior := prior
    early := ⟨x,a,b,c,d,e,early⟩
    late := ⟨y,E,F,G,H,J,late⟩
    source := source
    cut27 := early.ccut.symm.trans chosen.2.1
    cut28 := cut28
    cut29 := cut29
    cut31 := late.gcut.symm.trans fixed.1
    q27 := chosen.2.2.1
    q28 := chosen.2.2.2.1
    q29 := q29
    q30 := fixed.2.1
    q31 := fixed.2.2.1
    q32 := fixed.2.2.2.1
    q33 := fixed.2.2.2.2 }⟩

theorem caps_original_fifteen_eighth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧
    (((rows.getD (base+25) []).getD 7 0=13 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0) ∨
     ((rows.getD (base+25) []).getD 7 0=17 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1)) ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8=1 ∧
    highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7=1 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7=0 ∧
    (rows.getD (base+33) []).take 6=[10,1,2,11,9,8] := by
  obtain ⟨hw,p⟩ := caps_original_fifteen_eighth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  exact ⟨hw,p.source,p.cut27,p.cut28,p.cut29,p.cut31,p.q33⟩

#print axioms caps_phase25_fifteen_eighth_profile
#print axioms caps_phase29_seven_nine_profile
#print axioms caps_phase28_nine_dual_forces29_high
#print axioms caps_original_fifteen_eighth_profile
#print axioms caps_original_fifteen_eighth_ports
end W20ScalarT240.Terminal25FifteenEighth
