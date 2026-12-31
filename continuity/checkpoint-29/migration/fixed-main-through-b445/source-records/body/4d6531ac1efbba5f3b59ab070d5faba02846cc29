import P196.W20ScalarT240.Terminal5TenSixEightSeventhAlgebra
import P196.W20ScalarT240.Terminal5TenSixEightWidthActual
import P196.W20ScalarT240.Terminal7FourHigh9DeadEndActual
import P196.W20ScalarT240.Terminal11LowSixthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal5TenSixEightSeventh
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenFourThirteenTakeValue
private abbrev take_succ_getD := p196TwoElevenFourThirteenTakeSucc
private abbrev take_getD := p196FiveFourteenTakeGetD
private abbrev actual_edge := p196FiveFourteenEdge

theorem caps_phase6_ten_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 7≤width)
    (entry : (Q rows base 6).take 7=[15,0,13,10,17,10,9])
    (high6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=0)
    (high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=0) :
    False := by
  have low6 : lowCarryAt (Q rows base 6) (leftLow (base+6) (cut (base+6))) 7=1 := by
    change (norm ((Q rows base 6).take 7) (leftLow (base+6) (cut (base+6)))).2=1
    rw [entry]
    exact source6_low_exit _ (leftLow_le_one _ _)
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have value6 : (Q rows base 6).getD 6 0=9 := take_value _ _ 7 6 (by decide) entry
  have previous : highDigitAt (Q rows base 6) (scalarCarry (base+6)) (7-1)=9 := by
    have digit := highDigitAt_eq (Q rows base 6) (scalarCarry (base+6)) 6
      (by rw [len6]; omega)
    change highDigitAt (Q rows base 6) (scalarCarry (base+6)) 6=
      ((Q rows base 6).getD 6 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7)%10 at digit
    simpa only [value6,high6] using digit
  have prev : base+6-1=base+5 := by omega
  have next5 : (base+5+1)%240=base+6 := by omega
  have next6 : (base+6+1)%240=base+7 := by omega
  have edge5 : edgeB width (base+6-1) (Q rows base 5) (Q rows base 6)=true := by
    simpa only [Q,prev,next5] using actual_edge width rows hc (base+5) (by omega)
  have edge6 : edgeB width (base+6) (Q rows base 6) (Q rows base 7)=true := by
    simpa only [Q,next6] using actual_edge width rows hc (base+6) (by omega)
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+6)
    (Q rows base 5) (Q rows base 6) (Q rows base 7) edge5 edge6
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    7 (by decide) hw low6 high6 (by simpa only [next6] using high7) previous

/-- The full accepted conditional phase11→13 profile is retained. -/
def HighHistory (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ n : Fin 4, ∃ r : Fin 19, ∃ a11 b12 c13 : Fin 2,
    (Q rows base 11).take 6=Terminal11LowSixth.prefix11 1 n.val++[r.val] ∧
    r.val=(Q rows base 11).getD 5 0 ∧
    a11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6 ∧
    b12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6 ∧
    c13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5 ∧
    Terminal11LowSixth.HighProfile 1 n.val r.val a11.val b12.val c13.val
      ((Q rows base 12).take 6) ((Q rows base 13).take 5)

private theorem template_index_zero (n : Fin 4)
    (fifth : (Terminal11LowSixth.prefix11 1 n.val).getD 4 0=11) :
    n.val=0 := by
  have cases : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 := by omega
  rcases cases with h0 | h1 | h2 | h3
  · exact h0
  · simp [Terminal11LowSixth.prefix11,h1] at fifth
  · simp [Terminal11LowSixth.prefix11,h2] at fifth
  · simp [Terminal11LowSixth.prefix11,h3] at fifth

/-- All28 old R8 witnesses remain; a/b/c/d and i/j/k are seven distinct
actual cut7/cut6 witnesses. No width or additional carry premise is supplied. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base q s u v w x y z : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E F G H I J a b c d i j k : Fin 2) : Prop where
  prior : Terminal5TenSixEightSixth.ActualProfile width rows base q
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 E F G H I J
  width_seven : 7≤width
  sval : s=(Q rows base 5).getD 6 0
  s_bound : s≤18
  entry : (Q rows base 5).take 7=[7,10,6,5,8,q,s]
  acut : a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7
  bcut : b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7
  ccut : c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7
  dcut : d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7
  icut : i.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6
  jcut : j.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6
  kcut : k.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6
  link5 : E.val=(s+a.val)/10
  link6 : F.val=(u+b.val)/10
  link7 : G.val=(v+c.val)/10
  link8 : H.val=(w+d.val)/10
  link9 : I.val=(x+i.val)/10
  link10 : J.val=(y+j.val)/10
  gate11 : (z+k.val)/10=1
  uimage : u=seventh6 q s a.val
  vimage : v=seventh7 (Terminal5TenSixEightSixth.u6 q E.val) u b.val
  wimage : w=seventh8 v c.val
  ximage : x=sixth9 w d.val
  yimage : y=sixth10 x i.val
  zimage : z=sixth11 y j.val
  image5 : (Q rows base 6).take 7=(step 5 ((Q rows base 5).take 7) a.val).take 7
  image6 : (Q rows base 7).take 7=(step 6 ((Q rows base 6).take 7) b.val).take 7
  image7 : (Q rows base 8).take 7=(step 7 ((Q rows base 7).take 7) c.val).take 7
  image8 : (Q rows base 9).take 6=(step 8 ((Q rows base 8).take 7) d.val).take 6
  image9 : (Q rows base 10).take 6=(step 9 ((Q rows base 9).take 6) i.val).take 6
  image10 : (Q rows base 11).take 6=(step 10 ((Q rows base 10).take 6) j.val).take 6
  q6 : (Q rows base 6).take 7=[15,0,13,10,17,Terminal5TenSixEightSixth.u6 q E.val,u]
  q7 : (Q rows base 7).take 7=[10,6,4,5,9,9,v]
  q8 : (Q rows base 8).take 7=[1,13,8,10,18,18,w]
  q9 : (Q rows base 9).take 6=[5,12,9,10,18,x]
  q10 : (Q rows base 10).take 6=[11,5,0,2,18,y]
  q11 : (Q rows base 11).take 6=[1,7,5,2,11,z]
  v_bound : v≤9
  w_linear : w=2*v+c.val
  zero_port : v=0 → c.val=1
  four_port : v=4 → c.val=0
  high_history : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
    HighHistory rows base
  high_source : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
    (z=14 ∧ k.val=0) ∨ (z=18 ∧ k.val=1)
  high_port : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
    HighPort v c.val i.val k.val z
  high_source_values : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
    (q=10 ∧ s ∈ [9,10,12,13,15,16,17,18]) ∨
    (q=15 ∧ s ∈ [0,2,3,4,5,6,7,8,9])

theorem profile_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (q : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J : Fin 2)
    (old : Terminal5TenSixEightSixth.ActualProfile width rows base q
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J) :
    ∃ s u v w x y z : Nat, ∃ a b c d i j k : Fin 2,
      ActualProfile width rows base q s u v w x y z
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J a b c d i j k := by
  have hw7 := Terminal5TenSixEightWidth.profile_width_seven
    width rows hc base hb q p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J old
  have hw6 : 6≤width := by omega
  obtain ⟨source,gzero,ione,vnine,weighteen,xeighteen,yeighteen,zeleven⟩ := old.selected
  have old7 : (Q rows base 7).take 6=[10,6,4,5,9,9] := by
    simpa only [vnine] using old.q7
  have old8 : (Q rows base 8).take 6=[1,13,8,10,18,18] := by
    simpa only [weighteen] using old.q8
  have old9 : (Q rows base 9).take 5=[5,12,9,10,18] := by
    simpa only [xeighteen] using old.q9
  have old10 : (Q rows base 10).take 5=[11,5,0,2,18] := by
    simpa only [yeighteen] using old.q10
  have old11 : (Q rows base 11).take 5=[1,7,5,2,11] := by
    simpa only [zeleven] using old.q11
  have ports5 := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have len5 : (Q rows base 5).length=width := ports5.1
  let s := (Q rows base 5).getD 6 0
  have entry : (Q rows base 5).take 7=[7,10,6,5,8,q,s] := by
    calc
      _ = (Q rows base 5).take 6++[s] :=
        take_succ_getD _ 6 (by rw [len5]; omega)
      _ = [7,10,6,5,8,q,s] := by rw [old.entry]; rfl
  have sb : s≤18 := ports5.2.2.1 s
    (List.mem_of_mem_take (by rw [entry]; simp))
  obtain ⟨a,acut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 7 (by decide) hw7 7 (by decide)
  change a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7 at acut
  change (Q rows base 6).take 7=(step 5 ((Q rows base 5).take 7) a.val).take 7 at out5
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  let u := seventh6 q s a.val
  have value6 : (Q rows base 6).getD 6 0=u := by
    have value : ((Q rows base 6).take 7).getD 6 0=
        ((step 5 ((Q rows base 5).take 7) a.val).take 7).getD 6 0 :=
      congrArg (fun t : List Nat => t.getD 6 0) out5
    rw [take_getD (Q rows base 6) 7 6 (by decide),
      take_getD (step 5 ((Q rows base 5).take 7) a.val) 7 6 (by decide)] at value
    simpa only [entry,image5_last,u] using value
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have q6 : (Q rows base 6).take 7=[15,0,13,10,17,Terminal5TenSixEightSixth.u6 q E.val,u] := by
    calc
      _ = (Q rows base 6).take 6++[(Q rows base 6).getD 6 0] :=
        take_succ_getD _ 6 (by rw [len6]; omega)
      _ = [15,0,13,10,17,Terminal5TenSixEightSixth.u6 q E.val,u] := by rw [old.q6,value6]; rfl
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 6
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6=
    ((Q rows base 5).getD 6 0+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7)/10 at rec5
  rw [take_value _ _ 7 6 (by decide) entry,←acut,←old.Ecut] at rec5
  have link5 : E.val=(s+a.val)/10 := rec5
  obtain ⟨b,bcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 7 (by decide) hw7 7 (by decide)
  change b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7 at bcut
  change (Q rows base 7).take 7=(step 6 ((Q rows base 6).take 7) b.val).take 7 at out6
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  let v := seventh7 (Terminal5TenSixEightSixth.u6 q E.val) u b.val
  have value7 : (Q rows base 7).getD 6 0=v := by
    have value : ((Q rows base 7).take 7).getD 6 0=
        ((step 6 ((Q rows base 6).take 7) b.val).take 7).getD 6 0 :=
      congrArg (fun t : List Nat => t.getD 6 0) out6
    rw [take_getD (Q rows base 7) 7 6 (by decide),
      take_getD (step 6 ((Q rows base 6).take 7) b.val) 7 6 (by decide)] at value
    simpa only [q6,image6_last,v] using value
  have len7 : (Q rows base 7).length=width :=
    (caps_head_data width rows hc (base+7) (by omega)).source_length
  have q7 : (Q rows base 7).take 7=[10,6,4,5,9,9,v] := by
    calc
      _ = (Q rows base 7).take 6++[(Q rows base 7).getD 6 0] :=
        take_succ_getD _ 6 (by rw [len7]; omega)
      _ = [10,6,4,5,9,9,v] := by rw [old7,value7]; rfl
  have rec6 := highCarryAt_eq (Q rows base 6) (scalarCarry (base+6)) 6
    (by rw [len6]; omega)
  change highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6=
    ((Q rows base 6).getD 6 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7)/10 at rec6
  rw [value6,←bcut,←old.Fcut] at rec6
  have link6 : F.val=(u+b.val)/10 := rec6
  obtain ⟨c,ccut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 7 (by decide) hw7 7 (by decide)
  change c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7 at ccut
  change (Q rows base 8).take 7=(step 7 ((Q rows base 7).take 7) c.val).take 7 at out7
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  let w := seventh8 v c.val
  have value8 : (Q rows base 8).getD 6 0=w := by
    have value : ((Q rows base 8).take 7).getD 6 0=
        ((step 7 ((Q rows base 7).take 7) c.val).take 7).getD 6 0 :=
      congrArg (fun t : List Nat => t.getD 6 0) out7
    rw [take_getD (Q rows base 8) 7 6 (by decide),
      take_getD (step 7 ((Q rows base 7).take 7) c.val) 7 6 (by decide)] at value
    simpa only [q7,image7_last,w] using value
  have len8 : (Q rows base 8).length=width :=
    (caps_head_data width rows hc (base+8) (by omega)).source_length
  have q8 : (Q rows base 8).take 7=[1,13,8,10,18,18,w] := by
    calc
      _ = (Q rows base 8).take 6++[(Q rows base 8).getD 6 0] :=
        take_succ_getD _ 6 (by rw [len8]; omega)
      _ = [1,13,8,10,18,18,w] := by rw [old8,value8]; rfl
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 6
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6=
    ((Q rows base 7).getD 6 0+highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7)/10 at rec7
  rw [value7,←ccut,←old.Gcut] at rec7
  have link7 : G.val=(v+c.val)/10 := rec7
  obtain ⟨d,dcut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 7 (by decide) hw7 6 (by decide)
  change d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7 at dcut
  change (Q rows base 9).take 6=(step 8 ((Q rows base 8).take 7) d.val).take 6 at out8
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  let x := sixth9 w d.val
  have value9 : (Q rows base 9).getD 5 0=x := by
    have value : ((Q rows base 9).take 6).getD 5 0=
        ((step 8 ((Q rows base 8).take 7) d.val).take 6).getD 5 0 :=
      congrArg (fun t : List Nat => t.getD 5 0) out8
    rw [take_getD (Q rows base 9) 6 5 (by decide),
      take_getD (step 8 ((Q rows base 8).take 7) d.val) 6 5 (by decide)] at value
    simpa only [q8,image8_last,x] using value
  have len9 : (Q rows base 9).length=width :=
    (caps_head_data width rows hc (base+9) (by omega)).source_length
  have q9 : (Q rows base 9).take 6=[5,12,9,10,18,x] := by
    calc
      _ = (Q rows base 9).take 5++[(Q rows base 9).getD 5 0] :=
        take_succ_getD _ 5 (by rw [len9]; omega)
      _ = [5,12,9,10,18,x] := by rw [old9,value9]; rfl
  have rec8 := highCarryAt_eq (Q rows base 8) (scalarCarry (base+8)) 6
    (by rw [len8]; omega)
  change highCarryAt (Q rows base 8) (scalarCarry (base+8)) 6=
    ((Q rows base 8).getD 6 0+highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7)/10 at rec8
  rw [value8,←dcut,←old.Hcut] at rec8
  have link8 : H.val=(w+d.val)/10 := rec8
  obtain ⟨i,icut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 6 (by decide) hw6 6 (by decide)
  change i.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6 at icut
  change (Q rows base 10).take 6=(step 9 ((Q rows base 9).take 6) i.val).take 6 at out9
  have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
  let y := sixth10 x i.val
  have value10 : (Q rows base 10).getD 5 0=y := by
    have value : ((Q rows base 10).take 6).getD 5 0=
        ((step 9 ((Q rows base 9).take 6) i.val).take 6).getD 5 0 :=
      congrArg (fun t : List Nat => t.getD 5 0) out9
    rw [take_getD (Q rows base 10) 6 5 (by decide),
      take_getD (step 9 ((Q rows base 9).take 6) i.val) 6 5 (by decide)] at value
    simpa only [q9,image9_last,y] using value
  have len10 : (Q rows base 10).length=width :=
    (caps_head_data width rows hc (base+10) (by omega)).source_length
  have q10 : (Q rows base 10).take 6=[11,5,0,2,18,y] := by
    calc
      _ = (Q rows base 10).take 5++[(Q rows base 10).getD 5 0] :=
        take_succ_getD _ 5 (by rw [len10]; omega)
      _ = [11,5,0,2,18,y] := by rw [old10,value10]; rfl
  have rec9 := highCarryAt_eq (Q rows base 9) (scalarCarry (base+9)) 5
    (by rw [len9]; omega)
  change highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5=
    ((Q rows base 9).getD 5 0+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6)/10 at rec9
  rw [value9,←icut,←old.Icut] at rec9
  have link9 : I.val=(x+i.val)/10 := rec9
  obtain ⟨j,jcut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 6 (by decide) hw6 6 (by decide)
  change j.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6 at jcut
  change (Q rows base 11).take 6=(step 10 ((Q rows base 10).take 6) j.val).take 6 at out10
  have jb : j.val≤1 := Nat.le_of_lt_succ j.isLt
  let z := sixth11 y j.val
  have value11 : (Q rows base 11).getD 5 0=z := by
    have value : ((Q rows base 11).take 6).getD 5 0=
        ((step 10 ((Q rows base 10).take 6) j.val).take 6).getD 5 0 :=
      congrArg (fun t : List Nat => t.getD 5 0) out10
    rw [take_getD (Q rows base 11) 6 5 (by decide),
      take_getD (step 10 ((Q rows base 10).take 6) j.val) 6 5 (by decide)] at value
    simpa only [q10,image10_last,z] using value
  have len11 : (Q rows base 11).length=width :=
    (caps_head_data width rows hc (base+11) (by omega)).source_length
  have q11 : (Q rows base 11).take 6=[1,7,5,2,11,z] := by
    calc
      _ = (Q rows base 11).take 5++[(Q rows base 11).getD 5 0] :=
        take_succ_getD _ 5 (by rw [len11]; omega)
      _ = [1,7,5,2,11,z] := by rw [old11,value11]; rfl
  have rec10 := highCarryAt_eq (Q rows base 10) (scalarCarry (base+10)) 5
    (by rw [len10]; omega)
  change highCarryAt (Q rows base 10) (scalarCarry (base+10)) 5=
    ((Q rows base 10).getD 5 0+highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6)/10 at rec10
  rw [value10,←jcut,←old.Jcut] at rec10
  have link10 : J.val=(y+j.val)/10 := rec10
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  let k0 := highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6
  have kb0 : k0≤1 := ports11.2.2.2.2.1 6
  let k : Fin 2 := ⟨k0,by omega⟩
  have kcut : k.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6 := rfl
  obtain ⟨goodj,goodr,gooda,goodb,goodc,goodd,good,_gj,_gr,goodaone⟩ := old.good11
  have high11 : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5=1 :=
    good.acut.symm.trans goodaone
  have rec11 := highCarryAt_eq (Q rows base 11) (scalarCarry (base+11)) 5
    (by rw [len11]; omega)
  change highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5=
    ((Q rows base 11).getD 5 0+highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6)/10 at rec11
  rw [high11,value11,←kcut] at rec11
  have gate11 : (z+k.val)/10=1 := rec11.symm
  have gate7 : (v+c.val)/10=0 := link7.symm.trans gzero
  have gate9 : (x+i.val)/10=1 := link9.symm.trans ione
  have vl : v≤9 ∧ w=2*v+c.val := seventh8_linear v c.val gate7
  have ub : u≤18 := by unfold u seventh6; omega
  have rvalues : Terminal5TenSixEightSixth.u6 q E.val=1 ∨
      Terminal5TenSixEightSixth.u6 q E.val=10 := by
    rcases source with ⟨q10,eone⟩ | ⟨q15,ezero⟩
    · exact Or.inl (by simp only [Terminal5TenSixEightSixth.u6,q10,eone])
    · exact Or.inr (by simp only [Terminal5TenSixEightSixth.u6,q15,ezero])
  have zero_port : v=0 → c.val=1 := by
    intro vzero
    have zi : Terminal5TenSixEightSixth.u6 q E.val=10 ∧ u=9 ∧ b.val=0 :=
      zero_seventh_inverse _ u b.val rvalues ub bb vzero
    by_cases cone : c.val=1
    · exact cone
    · have czero : c.val=0 := by omega
      have six : (Q rows base 6).take 7=[15,0,13,10,17,10,9] := by
        simpa only [zi.1,zi.2.1] using q6
      exact False.elim (caps_phase6_ten_nine_excluded width rows hc base hb hw7 six
        (bcut.symm.trans zi.2.2) (ccut.symm.trans czero))
  have four_port : v=4 → c.val=0 := by
    intro vfour
    have seven : (Q rows base 7).take 7=[10,6,4,5,9,9,4] := by
      simpa only [vfour] using q7
    have low7 := Terminal7FourHigh9DeadEnd.caps_phase7_four_high9_forces_low7
      width rows hc base hb seven (old.Icut.symm.trans ione)
    exact ccut.trans low7
  have high_history :
      highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
      HighHistory rows base := by
    intro h13
    have entry3 : (Q rows base 11).take 3=[1,7,5] := by
      have cut3 : ((Q rows base 11).take 5).take 3=([1,7,5,2,11] : List Nat).take 3 :=
        congrArg (fun t : List Nat => t.take 3) old11
      simpa only [List.take_take] using cut3
    exact Terminal11LowSixth.caps_low11_sixth_high_profile
      width rows hc base hb hw6 (1 : Fin 2) entry3 h13
  have high_source :
      highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
      (z=14 ∧ k.val=0) ∨ (z=18 ∧ k.val=1) := by
    intro h13
    obtain ⟨n,r,a11,b12,c13,qhigh,rvalue,acut11,_bcut12,_ccut13,full⟩ := high_history h13
    have fifth : (Q rows base 11).getD 4 0=(Terminal11LowSixth.prefix11 1 n.val).getD 4 0 := by
      calc
        (Q rows base 11).getD 4 0 =
            (Terminal11LowSixth.prefix11 1 n.val++[r.val]).getD 4 0 :=
          take_value _ _ 6 4 (by decide) qhigh
        _ = (Terminal11LowSixth.prefix11 1 n.val).getD 4 0 := by rfl
    have nzero := template_index_zero n
      (fifth.symm.trans (take_value _ _ 5 4 (by decide) old11))
    have rz : r.val=z := rvalue.trans value11
    have ak : a11.val=k.val := acut11.trans kcut.symm
    have cover := full.1
    unfold Terminal11LowSixth.HighSourceCover at cover
    rw [nzero] at cover
    omega
  have high_port :
      highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
      HighPort v c.val i.val k.val z := by
    intro h13
    exact high_tail_inverse v c.val d.val i.val j.val k.val w x y z
      cb db ib jb gate7 rfl rfl rfl rfl gate9 (high_source h13)
  have high_values :
      highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
      (q=10 ∧ s ∈ [9,10,12,13,15,16,17,18]) ∨
      (q=15 ∧ s ∈ [0,2,3,4,5,6,7,8,9]) := by
    intro h13
    exact high_source_values q E.val s a.val b.val v c.val i.val k.val z
      source sb ab bb link5.symm rfl (high_port h13)
  exact ⟨s,u,v,w,x,y,z,a,b,c,d,i,j,k,{
    prior := old
    width_seven := hw7
    sval := rfl
    s_bound := sb
    entry := entry
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    icut := icut
    jcut := jcut
    kcut := kcut
    link5 := link5
    link6 := link6
    link7 := link7
    link8 := link8
    link9 := link9
    link10 := link10
    gate11 := gate11
    uimage := rfl
    vimage := rfl
    wimage := rfl
    ximage := rfl
    yimage := rfl
    zimage := rfl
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
    v_bound := vl.1
    w_linear := vl.2
    zero_port := zero_port
    four_port := four_port
    high_history := high_history
    high_source := high_source
    high_port := high_port
    high_source_values := high_values
  }⟩

theorem caps_phase5_ten_six_eight_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,8])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ q s u v w x y z : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J a b c d i j k : Fin 2,
      ActualProfile width rows base q s u v w x y z
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J a b c d i j k := by
  obtain ⟨q,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,old⟩ :=
    Terminal5TenSixEightSixth.caps_phase5_ten_six_eight_sixth_profile
      width rows hc base hb entry five
  obtain ⟨s,u,v,w,x,y,z,a,b,c,d,i,j,k,p⟩ :=
    profile_seventh width rows hc base hb q p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J old
  exact ⟨q,s,u,v,w,x,y,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,a,b,c,d,i,j,k,p⟩

theorem caps_phase5_ten_six_eight_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,8])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    7≤width ∧
    ((Q rows base 7).getD 6 0=0 →
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1) ∧
    ((Q rows base 7).getD 6 0=4 →
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=0) ∧
    (highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1 →
      HighPort ((Q rows base 7).getD 6 0)
        (highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7)
        (highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6)
        (highCarryAt (Q rows base 11) (scalarCarry (base+11)) 6)
        ((Q rows base 11).getD 5 0)) := by
  obtain ⟨q,s,u,v,w,x,y,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,a,b,c,d,i,j,k,p⟩ :=
    caps_phase5_ten_six_eight_seventh_profile width rows hc base hb entry five
  have vvalue : (Q rows base 7).getD 6 0=v := take_value _ _ 7 6 (by decide) p.q7
  have zvalue : (Q rows base 11).getD 5 0=z := take_value _ _ 6 5 (by decide) p.q11
  refine ⟨p.width_seven,?_,?_,?_⟩
  · intro zero
    exact p.ccut.symm.trans (p.zero_port (vvalue.symm.trans zero))
  · intro four
    exact p.ccut.symm.trans (p.four_port (vvalue.symm.trans four))
  · intro high
    simpa only [vvalue,zvalue,p.ccut,p.icut,p.kcut] using p.high_port high

#print axioms caps_phase6_ten_nine_excluded
#print axioms profile_seventh
#print axioms caps_phase5_ten_six_eight_seventh_profile
#print axioms caps_phase5_ten_six_eight_seventh_values
end W20ScalarT240.Terminal5TenSixEightSeventh
