import P196.W20ScalarT240.Terminal5TenSixFourLowSixthAlgebra
import P196.W20ScalarT240.Terminal2ElevenFourThirteenLowSixthActual

namespace W20ScalarT240.Terminal5TenSixFourLowSixth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenFourThirteenTakeValue
private abbrev take_succ_getD := p196TwoElevenFourThirteenTakeSucc
private abbrev actual_edge := p196FiveFourteenEdge

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base x : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f : Fin 2) : Prop where
  prior : Terminal5TenSixLowFifth.ActualProfile width rows base 4
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10
  width_seven : 7≤width
  value : x=(Q rows base 5).getD 5 0
  bound : x≤18
  entry : (Q rows base 5).take 6=[7,10,6,5,4,x]
  acut : a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6
  image5 : (Q rows base 6).take 6=(step 5 ((Q rows base 5).take 6) a.val).take 6
  bcut : b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6
  image6 : (Q rows base 7).take 6=(step 6 ((Q rows base 6).take 6) b.val).take 6
  ccut : c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6
  image7 : (Q rows base 8).take 6=(step 7 ((Q rows base 7).take 6) c.val).take 6
  dcut : d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 6
  image8 : (Q rows base 9).take 5=(step 8 ((Q rows base 8).take 6) d.val).take 5
  ecut : e.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5
  image9 : (Q rows base 10).take 5=(step 9 ((Q rows base 9).take 5) e.val).take 5
  fcut : f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 5
  image10 : (Q rows base 11).take 5=(step 10 ((Q rows base 10).take 5) f.val).take 5
  gates : Gates x a.val b.val c.val d.val e.val f.val
  selected : Selection x a.val b.val c.val d.val e.val f.val
  source_port : SourcePort x a.val
  selected_cuts : c.val=0 ∧ e.val=1 ∧ l8.val=1 ∧ l10.val=1
  old6_fibers : (x=0 → l6.val=0) ∧ (x=5 → l6.val=1)
  q6 : (Q rows base 6).take 6=[15,0,13,10,8,if x=0 then 1 else 10]
  q7 : (Q rows base 7).take 6=[10,6,4,5,9,9]
  q8 : (Q rows base 8).take 6=[1,13,8,10,18,18]
  q9 : (Q rows base 9).take 5=[5,12,9,10,18]
  q10 : (Q rows base 10).take 5=[11,5,0,2,18]
  q11 : (Q rows base 11).take 5=[1,7,5,2,11]
  good11 : ∃ j : Fin 3, ∃ r : Fin 19, ∃ a11 b12 c13 d14 : Fin 2,
    Terminal5TenSixLowFifth.Good11Profile rows base j r a11 b12 c13 d14 ∧
    j.val=1 ∧ r.val=11 ∧ a11.val=1

theorem profile_four_low_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 : Fin 2)
    (old : Terminal5TenSixLowFifth.ActualProfile width rows base 4
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10) :
    ∃ x : Nat, ∃ a b c d e f : Fin 2,
      ActualProfile width rows base x p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f := by
  have hw6 : 6≤width :=
    Terminal2ElevenFourThirteenLowSixth.profile_low_width_six
      width rows hc base hb 4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 old
  have hw5 : 5≤width := by omega
  have old5 : l5.val=0 := by
    have h := old.source_port
    unfold Terminal5TenSixLowFifth.SourcePort at h
    omega
  have ports5 := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have len5 : (Q rows base 5).length=width := ports5.1
  let x := (Q rows base 5).getD 5 0
  have entry : (Q rows base 5).take 6=[7,10,6,5,4,x] := by
    calc
      _ = (Q rows base 5).take 5++[x] :=
        take_succ_getD _ 5 (by rw [len5]; omega)
      _ = [7,10,6,5,4,x] := by rw [old.entry]; rfl
  have xb : x≤18 := ports5.2.2.1 x
    (List.mem_of_mem_take (by rw [entry]; simp))
  obtain ⟨a,acut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 6 (by decide) hw6 6 (by decide)
  change a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6 at acut
  change (Q rows base 6).take 6=(step 5 ((Q rows base 5).take 6) a.val).take 6 at out5
  have q6 : (Q rows base 6).take 6=row6 x a.val := by
    simpa only [entry,row6] using out5
  obtain ⟨b,bcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 6 (by decide) hw6 6 (by decide)
  change b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6 at bcut
  change (Q rows base 7).take 6=(step 6 ((Q rows base 6).take 6) b.val).take 6 at out6
  have q7 : (Q rows base 7).take 6=row7 x a.val b.val := by
    simpa only [q6,row7] using out6
  obtain ⟨c,ccut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 6 (by decide) hw6 6 (by decide)
  change c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6 at ccut
  change (Q rows base 8).take 6=(step 7 ((Q rows base 7).take 6) c.val).take 6 at out7
  have q8 : (Q rows base 8).take 6=row8 x a.val b.val c.val := by
    simpa only [q7,row8] using out7
  obtain ⟨d,dcut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 6 (by decide) hw6 5 (by decide)
  change d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 6 at dcut
  change (Q rows base 9).take 5=(step 8 ((Q rows base 8).take 6) d.val).take 5 at out8
  have q9 : (Q rows base 9).take 5=row9 x a.val b.val c.val d.val := by
    simpa only [q8,row9] using out8
  obtain ⟨e,ecut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 5 (by decide) hw5 5 (by decide)
  change e.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5 at ecut
  change (Q rows base 10).take 5=(step 9 ((Q rows base 9).take 5) e.val).take 5 at out9
  have q10 : (Q rows base 10).take 5=row10 x a.val b.val c.val d.val e.val := by
    simpa only [q9,row10] using out9
  obtain ⟨f,fcut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 5 (by decide) hw5 5 (by decide)
  change f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 5 at fcut
  change (Q rows base 11).take 5=(step 10 ((Q rows base 10).take 5) f.val).take 5 at out10
  have q11 : (Q rows base 11).take 5=row11 x a.val b.val c.val d.val e.val f.val := by
    simpa only [q10,row11] using out10
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 5
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5=
    (x+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6)/10 at rec5
  rw [←old.acut,←acut] at rec5
  have gate5 : (x+a.val)/10=0 := rec5.symm.trans old5
  have len7 : (Q rows base 7).length=width :=
    (caps_head_data width rows hc (base+7) (by omega)).source_length
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 5
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 5=
    ((Q rows base 7).getD 5 0+highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6)/10 at rec7
  rw [take_value _ _ 6 5 (by decide) q7,←old.ccut,←ccut] at rec7
  have gate7 : ((row7 x a.val b.val).getD 5 0+c.val)/10=0 :=
    rec7.symm.trans old.selected_cuts.1
  have len9 : (Q rows base 9).length=width :=
    (caps_head_data width rows hc (base+9) (by omega)).source_length
  have rec9 := highCarryAt_eq (Q rows base 9) (scalarCarry (base+9)) 4
    (by rw [len9]; omega)
  change highCarryAt (Q rows base 9) (scalarCarry (base+9)) 4=
    ((Q rows base 9).getD 4 0+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5)/10 at rec9
  rw [take_value _ _ 5 4 (by decide) q9,←old.ecut,←ecut] at rec9
  have gate9 : ((row9 x a.val b.val c.val d.val).getD 4 0+e.val)/10=1 :=
    rec9.symm.trans old.selected_cuts.2.1
  obtain ⟨j,r,a11,b12,c13,d14,good,jone,rvalues⟩ := old.good11
  have join : (row11 x a.val b.val c.val d.val e.val f.val).getD 4 0=r.val :=
    (take_value _ _ 5 4 (by decide) q11).symm.trans good.value.symm
  have terminal : (row11 x a.val b.val c.val d.val e.val f.val).getD 4 0=11 ∨
      (row11 x a.val b.val c.val d.val e.val f.val).getD 4 0=16 := by
    rw [join]
    rcases rvalues with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have gates : Gates x a.val b.val c.val d.val e.val f.val :=
    ⟨gate5,gate7,gate9,terminal⟩
  have picked := selected x xb a b c d e f gates
  obtain ⟨port,c0,e1,R6,R7,R8,R9,R10,R11⟩ := picked
  have literal11 : (Q rows base 11).take 5=[1,7,5,2,11] := q11.trans R11
  have r11 : r.val=11 := good.value.trans (take_value _ _ 5 4 (by decide) literal11)
  have a11one : a11.val=1 := by rcases rvalues with h | h <;> omega
  have hw7 : 7≤width := by
    by_cases wide : 7≤width
    · exact wide
    · have six : width=6 := by omega
      have tail := caps_scalar_tail width rows hc (base+5) (by omega)
      have boundary : x=scalar (base+5) := by
        simpa only [tailDigit,six] using tail
      exact False.elim (source_width_six_impossible base x a.val hb port boundary)
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have rec6 := highCarryAt_eq (Q rows base 6) (scalarCarry (base+6)) 5
    (by rw [len6]; omega)
  change highCarryAt (Q rows base 6) (scalarCarry (base+6)) 5=
    ((Q rows base 6).getD 5 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6)/10 at rec6
  rw [take_value _ _ 6 5 (by decide) q6,←old.bcut,←bcut,R6] at rec6
  change l6.val=((if x=0 then 1 else 10)+b.val)/10 at rec6
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have old6 : (x=0 → l6.val=0) ∧ (x=5 → l6.val=1) := by
    constructor
    · intro h
      have eqn := rec6
      simp only [h,↓reduceIte] at eqn
      omega
    · intro h
      have eqn := rec6
      rw [h, if_neg (by decide : (5 : Nat) ≠ 0)] at eqn
      omega
  have len8 : (Q rows base 8).length=width :=
    (caps_head_data width rows hc (base+8) (by omega)).source_length
  have rec8 := highCarryAt_eq (Q rows base 8) (scalarCarry (base+8)) 5
    (by rw [len8]; omega)
  change highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5=
    ((Q rows base 8).getD 5 0+highCarryAt (Q rows base 8) (scalarCarry (base+8)) 6)/10 at rec8
  rw [take_value _ _ 6 5 (by decide) q8,←old.dcut,←dcut,R8] at rec8
  change l8.val=(18+d.val)/10 at rec8
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have old8 : l8.val=1 := by omega
  have len10 : (Q rows base 10).length=width :=
    (caps_head_data width rows hc (base+10) (by omega)).source_length
  have rec10 := highCarryAt_eq (Q rows base 10) (scalarCarry (base+10)) 4
    (by rw [len10]; omega)
  change highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4=
    ((Q rows base 10).getD 4 0+highCarryAt (Q rows base 10) (scalarCarry (base+10)) 5)/10 at rec10
  rw [take_value _ _ 5 4 (by decide) q10,←old.fcut,←fcut,R10] at rec10
  change l10.val=(18+f.val)/10 at rec10
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have old10 : l10.val=1 := by omega
  refine ⟨x,a,b,c,d,e,f,?_⟩
  exact {
    prior := old
    width_seven := hw7
    value := rfl
    bound := xb
    entry := entry
    acut := acut
    image5 := out5
    bcut := bcut
    image6 := out6
    ccut := ccut
    image7 := out7
    dcut := dcut
    image8 := out8
    ecut := ecut
    image9 := out9
    fcut := fcut
    image10 := out10
    gates := gates
    selected := ⟨port,c0,e1,R6,R7,R8,R9,R10,R11⟩
    source_port := port
    selected_cuts := ⟨c0,e1,old8,old10⟩
    old6_fibers := old6
    q6 := q6.trans R6
    q7 := q7.trans R7
    q8 := q8.trans R8
    q9 := q9.trans R9
    q10 := q10.trans R10
    q11 := literal11
    good11 := ⟨j,r,a11,b12,c13,d14,good,jone,r11,a11one⟩ }

theorem caps_phase5_four_low_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,4])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ x : Nat, ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f : Fin 2,
      ActualProfile width rows base x p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 a b c d e f := by
  have entry4 : (Q rows base 5).take 4=[7,10,6,5] := by
    have h := congrArg (fun q : List Nat => q.take 4) entry
    simpa only [List.take_take] using h
  obtain ⟨_w5,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,old⟩ :=
    Terminal5TenSixLowFifth.caps_phase5_ten_six_low_fifth_profile
      width rows hc base hb 5 (Or.inl rfl) entry4 five
  have y4 : (Q rows base 5).getD 4 0=4 :=
    take_value _ _ 5 4 (by decide) entry
  have narrowed : Terminal5TenSixLowFifth.ActualProfile width rows base 4
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 := by
    simpa only [y4] using old
  obtain ⟨x,a,b,c,d,e,f,p⟩ :=
    profile_four_low_sixth width rows hc base hb p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 narrowed
  exact ⟨x,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,p⟩

theorem caps_phase5_four_low_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,4])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    7≤width ∧
    SourcePort ((Q rows base 5).getD 5 0)
      (highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6) ∧
    highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6=0 ∧
    highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5=1 ∧
    (Q rows base 11).take 5=[1,7,5,2,11] ∧
    highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5=1 := by
  obtain ⟨x,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,p⟩ :=
    caps_phase5_four_low_sixth_profile width rows hc base hb entry five
  obtain ⟨j,r,a11,b12,c13,d14,good,_j1,_r11,a11one⟩ := p.good11
  refine ⟨p.width_seven,?_,p.ccut.symm.trans p.selected_cuts.1,
    p.ecut.symm.trans p.selected_cuts.2.1,p.q11,good.acut.symm.trans a11one⟩
  simpa only [p.value,p.acut] using p.source_port

#print axioms profile_four_low_sixth
#print axioms caps_phase5_four_low_sixth_profile
#print axioms caps_phase5_four_low_sixth_values
end W20ScalarT240.Terminal5TenSixFourLowSixth
