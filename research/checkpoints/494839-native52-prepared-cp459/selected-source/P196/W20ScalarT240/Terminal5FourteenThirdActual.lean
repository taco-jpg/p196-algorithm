import Lean
import P196.W20ScalarT240.Terminal5FourteenThirdAlgebra
import P196.W20ScalarT240.Terminal5NineLargeActual
import P196.W20ScalarT240.Terminal11OneSevenOnlyActual
import P196.W20ScalarT240.WidthFour

namespace W20ScalarT240.Terminal5FourteenThird
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

elab "p196FiveFourteenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal5NineLargeActual
    `W20ScalarT240.Terminal5NineLarge.actual_edge)
elab "p196FiveFourteenTakeHead" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal5SevenSecond
    `W20ScalarT240.Terminal5SevenSecond.take_head)
elab "p196FiveFourteenTakeGetD" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal11OneSecondActual
    `W20ScalarT240.Terminal11OneSecond.take_getD)
private abbrev actual_edge := p196FiveFourteenEdge
private abbrev take_head := p196FiveFourteenTakeHead
private abbrev take_getD := p196FiveFourteenTakeGetD

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

private theorem take_value (q model : List Nat) (n i : Nat)
    (hi : i<n) (entry : q.take n=model) :
    q.getD i 0=model.getD i 0 := by
  have value : (q.take n).getD i 0=model.getD i 0 :=
    congrArg (fun p : List Nat => p.getD i 0) entry
  rw [take_getD q n i hi] at value
  exact value

private theorem actual_cut2
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 3≤width)
    (model : List Nat) (entry : (rows.getD t []).take 3=model)
    (a : Fin 2)
    (acut : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 3) :
    highCarryAt (rows.getD t []) (scalarCarry t) 2=(model.getD 2 0+a.val)/10 := by
  have len := (caps_head_data width rows hc t ht).source_length
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) 2
    (by rw [len]; omega)
  change highCarryAt (rows.getD t []) (scalarCarry t) 2=
    ((rows.getD t []).getD 2 0+highCarryAt (rows.getD t []) (scalarCarry t) 3)/10 at rec
  rw [take_value _ _ 3 2 (by decide) entry,←acut] at rec
  exact rec

structure PairProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p5 p6 p7 p8 : Fin 2) : Prop where
  width_three : 3≤width
  entry : (Q rows base 5).take 2=[7,14]
  p5cut : p5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 2
  p6cut : p6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 2
  p7cut : p7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 2
  p8cut : p8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 2
  selected : p5.val=1 ∧ p6.val=1 ∧ p7.val=0
  image5 : (Q rows base 6).take 2=(step 5 ((Q rows base 5).take 2) p5.val).take 2
  image6 : (Q rows base 7).take 2=(step 6 ((Q rows base 6).take 2) p6.val).take 2
  image7 : (Q rows base 8).take 2=(step 7 ((Q rows base 7).take 2) p7.val).take 2
  image8 : (Q rows base 9).take 1=(step 8 ((Q rows base 8).take 2) p8.val).take 1
  q6 : (Q rows base 6).take 2=[15,9]
  q7 : (Q rows base 7).take 2=[10,6]
  q8 : (Q rows base 8).take 2=[1,13]
  q9 : (Q rows base 9).take 1=[5]

theorem caps_phase5_fourteen_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 2=[7,14]) :
    ∃ p5 p6 p7 p8 : Fin 2, PairProfile width rows base p5 p6 p7 p8 := by
  have hw4 := caps_width_four width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  obtain ⟨p5,p5cut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 2 (by decide) hw2 2 (by decide)
  change p5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 2 at p5cut
  change (Q rows base 6).take 2=(step 5 ((Q rows base 5).take 2) p5.val).take 2 at out5
  have p5b : p5.val≤1 := Nat.le_of_lt_succ p5.isLt
  have q6raw : (Q rows base 6).take 2=[15,8+p5.val] := by
    simpa only [entry,image5_pair p5.val p5b] using out5
  obtain ⟨p6,p6cut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 2 (by decide) hw2 2 (by decide)
  change p6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 2 at p6cut
  change (Q rows base 7).take 2=(step 6 ((Q rows base 6).take 2) p6.val).take 2 at out6
  have p6b : p6.val≤1 := Nat.le_of_lt_succ p6.isLt
  let r := (9+p5.val)%10+5+(8+p5.val+p6.val)/10
  have rform : (8+p5.val+1)%10+5+(8+p5.val+p6.val)/10=r := by
    dsimp only [r]
    omega
  have q7raw : (Q rows base 7).take 2=[10,r] := by
    simpa only [q6raw,Terminal5SevenSecond.step6_15
      (8+p5.val) p6.val (by omega) p6b,rform] using out6
  have rb : r≤18 := by dsimp only [r]; omega
  obtain ⟨p7,p7cut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 2 (by decide) hw2 2 (by decide)
  change p7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 2 at p7cut
  change (Q rows base 8).take 2=(step 7 ((Q rows base 7).take 2) p7.val).take 2 at out7
  have p7b : p7.val≤1 := Nat.le_of_lt_succ p7.isLt
  let s := (r+1)%10+(r+p7.val)%10
  have q8raw : (Q rows base 8).take 2=[1+(r+p7.val)/10,s] := by
    simpa only [q7raw,Terminal5SevenSecond.step7_10 r p7.val rb p7b,s] using out7
  have h8 := caps_head_domain width rows hc (base+8) (by omega)
  have domain8 : headDomain (base+8)=[1] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual8 : headDigit (Q rows base 8)=1 := by
    simpa only [domain8,List.mem_singleton] using h8
  have output8 : headDigit (Q rows base 8)=1+(r+p7.val)/10 := by
    have value := congrArg headDigit q8raw
    rw [take_head _ 2 (by decide)] at value
    exact value
  have head8 : 1+(r+p7.val)/10=1 := output8.symm.trans actual8
  have q8one : (Q rows base 8).take 2=[1,s] := by
    simpa only [head8] using q8raw
  have sb : s≤18 := by dsimp only [s]; omega
  obtain ⟨p8,p8cut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 2 (by decide) hw2 1 (by decide)
  change p8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 2 at p8cut
  change (Q rows base 9).take 1=(step 8 ((Q rows base 8).take 2) p8.val).take 1 at out8
  have p8b : p8.val≤1 := Nat.le_of_lt_succ p8.isLt
  have q9raw : (Q rows base 9).take 1=[s%10+1+(s+p8.val)/10] := by
    simpa only [q8one,Terminal5SevenSecond.step8_1 s p8.val sb p8b] using out8
  have h9 := caps_head_domain width rows hc (base+9) (by omega)
  have domain9 : headDomain (base+9)=[5] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual9 : headDigit (Q rows base 9)=5 := by
    simpa only [domain9,List.mem_singleton] using h9
  have output9 : headDigit (Q rows base 9)=s%10+1+(s+p8.val)/10 := by
    have value := congrArg headDigit q9raw
    rw [take_head _ 1 (by decide)] at value
    exact value
  have head9 : s%10+1+(s+p8.val)/10=5 := output9.symm.trans actual9
  have ports := pair_ports p5.val p6.val p7.val p8.val r s
    p5b p6b p7b p8b rfl head8 rfl head9
  have q6 : (Q rows base 6).take 2=[15,9] := by
    simpa only [ports.1] using q6raw
  have q7 : (Q rows base 7).take 2=[10,6] := by
    simpa only [ports.2.2.2.1] using q7raw
  have q8 : (Q rows base 8).take 2=[1,13] := by
    simpa only [ports.2.2.2.2] using q8one
  have q9 : (Q rows base 9).take 1=[5] := by
    simpa only [head9] using q9raw
  exact ⟨p5,p6,p7,p8,⟨hw3,entry,p5cut,p6cut,p7cut,p8cut,
    ⟨ports.1,ports.2.1,ports.2.2.1⟩,out5,out6,out7,out8,q6,q7,q8,q9⟩⟩


/-- All older pair inlets and all six fresh inlets are retained separately.
The accepted phase11 profile is attached to this SAME forward chain. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (p5 p6 p7 p8 a b c d e f : Fin 2) : Prop where
  prior : PairProfile width rows base p5 p6 p7 p8
  entry : (Q rows base 5).take 3=[7,14,n]
  source_bound : n≤18
  acut : a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3
  bcut : b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 3
  ccut : c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3
  dcut : d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 3
  ecut : e.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 2
  fcut : f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 2
  link5 : (n+a.val)/10=1
  link6 : (u6 n a.val+b.val)/10=1
  link7 : (v7 (u6 n a.val)+c.val)/10=0
  link9 : (y9 (w8 (v7 (u6 n a.val)) c.val) d.val+e.val)/10=1
  image5 : (Q rows base 6).take 3=(step 5 ((Q rows base 5).take 3) a.val).take 3
  image6 : (Q rows base 7).take 3=(step 6 ((Q rows base 6).take 3) b.val).take 3
  image7 : (Q rows base 8).take 3=(step 7 ((Q rows base 7).take 3) c.val).take 3
  image8 : (Q rows base 9).take 2=(step 8 ((Q rows base 8).take 3) d.val).take 2
  image9 : (Q rows base 10).take 2=(step 9 ((Q rows base 9).take 2) e.val).take 2
  image10 : (Q rows base 11).take 2=(step 10 ((Q rows base 10).take 2) f.val).take 2
  q6 : (Q rows base 6).take 3=[15,9,u6 n a.val]
  q7 : (Q rows base 7).take 3=[10,6,v7 (u6 n a.val)]
  q8 : (Q rows base 8).take 3=[1,13,w8 (v7 (u6 n a.val)) c.val]
  q9 : (Q rows base 9).take 2=[5,y9 (w8 (v7 (u6 n a.val)) c.val) d.val]
  q10 : (Q rows base 10).take 2=
    [11,z10 (y9 (w8 (v7 (u6 n a.val)) c.val) d.val) e.val]
  q11 : (Q rows base 11).take 2=
    [1,l11 (z10 (y9 (w8 (v7 (u6 n a.val)) c.val) d.val) e.val) f.val]
  phase11_seven : l11 (z10 (y9 (w8 (v7 (u6 n a.val)) c.val) d.val) e.val) f.val=7
  phase11_cut2_zero : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 2=0
  selected : Selection n a.val c.val
  phase9_second : y9 (w8 (v7 (u6 n a.val)) c.val) d.val=12
  phase9_cut2_one : e.val=1
  third_values : n=16 ∨ n=18
  phase5_cut3_zero : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0

theorem caps_phase5_fourteen_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (Q rows base 5).take 3=[7,14,n]) :
    ∃ p5 p6 p7 p8 a b c d e f : Fin 2,
      ActualProfile width rows base n p5 p6 p7 p8 a b c d e f := by
  have pair : (Q rows base 5).take 2=[7,14] := by
    have cropped := congrArg (List.take 2) entry
    simpa only [List.take_take] using cropped
  obtain ⟨p5,p6,p7,p8,prior⟩ :=
    caps_phase5_fourteen_pair_profile width rows hc base hb pair
  have hw3 := prior.width_three
  have hw2 : 2≤width := by omega
  have ports5 := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have nb : n≤18 := ports5.2.2.1 n
    (List.mem_of_mem_take (by rw [entry]; simp))
  obtain ⟨a,acut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 3 (by decide) hw3 3 (by decide)
  change a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3 at acut
  change (Q rows base 6).take 3=(step 5 ((Q rows base 5).take 3) a.val).take 3 at out5
  have rec5 := actual_cut2 width rows hc (base+5) (by omega) hw3 _ entry a acut
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 2=(n+a.val)/10 at rec5
  rw [←prior.p5cut,prior.selected.1] at rec5
  have link5 : (n+a.val)/10=1 := rec5.symm
  have q6 : (Q rows base 6).take 3=[15,9,u6 n a.val] := by
    simpa only [entry,image5 n a.val link5] using out5
  obtain ⟨b,bcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 3 (by decide) hw3 3 (by decide)
  change b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 3 at bcut
  change (Q rows base 7).take 3=(step 6 ((Q rows base 6).take 3) b.val).take 3 at out6
  have rec6 := actual_cut2 width rows hc (base+6) (by omega) hw3 _ q6 b bcut
  change highCarryAt (Q rows base 6) (scalarCarry (base+6)) 2=(u6 n a.val+b.val)/10 at rec6
  rw [←prior.p6cut,prior.selected.2.1] at rec6
  have link6 : (u6 n a.val+b.val)/10=1 := rec6.symm
  have q7 : (Q rows base 7).take 3=[10,6,v7 (u6 n a.val)] := by
    simpa only [q6,image6 (u6 n a.val) b.val link6] using out6
  obtain ⟨c,ccut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 3 (by decide) hw3 3 (by decide)
  change c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 3 at ccut
  change (Q rows base 8).take 3=(step 7 ((Q rows base 7).take 3) c.val).take 3 at out7
  have rec7 := actual_cut2 width rows hc (base+7) (by omega) hw3 _ q7 c ccut
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 2=
    (v7 (u6 n a.val)+c.val)/10 at rec7
  rw [←prior.p7cut,prior.selected.2.2] at rec7
  have link7 : (v7 (u6 n a.val)+c.val)/10=0 := rec7.symm
  have q8 : (Q rows base 8).take 3=[1,13,w8 (v7 (u6 n a.val)) c.val] := by
    simpa only [q7,image7 (v7 (u6 n a.val)) c.val link7] using out7
  have wb : w8 (v7 (u6 n a.val)) c.val≤18 := mod_sum_bound _ _
  obtain ⟨d,dcut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 3 (by decide) hw3 2 (by decide)
  change d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 3 at dcut
  change (Q rows base 9).take 2=(step 8 ((Q rows base 8).take 3) d.val).take 2 at out8
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q9 : (Q rows base 9).take 2=[5,y9 (w8 (v7 (u6 n a.val)) c.val) d.val] := by
    simpa only [q8,image8 _ d.val wb db] using out8
  have yb : y9 (w8 (v7 (u6 n a.val)) c.val) d.val≤18 :=
    Nat.le_trans (y9_bound _ d.val wb db) (by decide)
  let y := y9 (w8 (v7 (u6 n a.val)) c.val) d.val
  obtain ⟨e,ecut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 2 (by decide) hw2 2 (by decide)
  change e.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 2 at ecut
  change (Q rows base 10).take 2=(step 9 ((Q rows base 9).take 2) e.val).take 2 at out9
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  let z := z10 y e.val
  have q10raw : (Q rows base 10).take 2=[10+(y+e.val)/10,z] := by
    simpa only [q9,image9_raw _ e.val yb eb] using out9
  have h10 := caps_head_domain width rows hc (base+10) (by omega)
  have domain10 : headDomain (base+10)=[11] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual10 : headDigit (Q rows base 10)=11 := by
    simpa only [domain10,List.mem_singleton] using h10
  have output10 : headDigit (Q rows base 10)=10+(y+e.val)/10 := by
    have value := congrArg headDigit q10raw
    rw [take_head _ 2 (by decide)] at value
    exact value
  have link9 : (y+e.val)/10=1 := by omega
  have q10 : (Q rows base 10).take 2=[11,z] := by
    simpa only [link9] using q10raw
  have zb : z≤18 := mod_sum_bound y (y+e.val)
  obtain ⟨f,fcut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 2 (by decide) hw2 2 (by decide)
  change f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 2 at fcut
  change (Q rows base 11).take 2=(step 10 ((Q rows base 10).take 2) f.val).take 2 at out10
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have q11 : (Q rows base 11).take 2=[1,l11 z f.val] := by
    simpa only [q10,image10 z f.val zb fb] using out10
  have lb : l11 z f.val≤18 :=
    Nat.le_trans (l11_bound z f.val zb fb) (by decide)
  have terminal := Terminal11OneSevenOnly.caps_phase11_one_second_seven
    width rows hc base hb hw3 (l11 z f.val) lb q11
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have chosen := selected n a.val b.val c.val d.val e.val f.val
    nb ab bb cb db eb fb link5 link6 link7 link9 terminal.1
  have values := selected_values n a.val c.val chosen.1
  have zero5 : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=0 :=
    acut.symm.trans values.2
  refine ⟨p5,p6,p7,p8,a,b,c,d,e,f,?_⟩
  exact {
    prior := prior
    entry := entry
    source_bound := nb
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    link5 := link5
    link6 := link6
    link7 := link7
    link9 := link9
    image5 := out5
    image6 := out6
    image7 := out7
    image8 := out8
    image9 := out9
    image10 := out10
    q6 := q6
    q7 := q7
    q8 := q8
    q9 := q9
    q10 := q10
    q11 := q11
    phase11_seven := terminal.1
    phase11_cut2_zero := terminal.2
    selected := chosen.1
    phase9_second := chosen.2.1
    phase9_cut2_one := chosen.2.2
    third_values := values.1
    phase5_cut3_zero := zero5 }

/-- Reusable original-caps endpoint; the width and all transport gates are
derived internally from the actual phase5 prefix. -/
theorem caps_phase5_fourteen_third_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (t : Nat) (entry : (rows.getD (base+5) []).take 3=[7,14,t]) :
    (t=16 ∨ t=18) ∧
      highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 3=0 := by
  obtain ⟨p5,p6,p7,p8,a,b,c,d,e,f,profile⟩ :=
    caps_phase5_fourteen_third_profile width rows hc base hb t entry
  exact ⟨profile.third_values,profile.phase5_cut3_zero⟩

#print axioms caps_phase5_fourteen_pair_profile
#print axioms caps_phase5_fourteen_third_profile
#print axioms caps_phase5_fourteen_third_values
end W20ScalarT240.Terminal5FourteenThird
