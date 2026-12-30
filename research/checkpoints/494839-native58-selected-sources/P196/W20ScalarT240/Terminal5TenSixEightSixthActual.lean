import P196.W20ScalarT240.Terminal5TenSixEightSixthAlgebra
import P196.W20ScalarT240.Terminal2ElevenFourThirteenLowSixthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal5TenSixEightSixth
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

theorem caps_phase6_seventeen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width)
    (entry : (Q rows base 6).take 6=[15,0,13,10,17,9])
    (high6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6=0)
    (high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6=0) :
    False := by
  have low6 : lowCarryAt (Q rows base 6) (leftLow (base+6) (cut (base+6))) 6=1 := by
    change (norm ((Q rows base 6).take 6) (leftLow (base+6) (cut (base+6)))).2=1
    rw [entry]
    exact bad_six_low_exit _ (leftLow_le_one _ _)
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have value6 : (Q rows base 6).getD 5 0=9 := take_value _ _ 6 5 (by decide) entry
  have previous : highDigitAt (Q rows base 6) (scalarCarry (base+6)) (6-1)=9 := by
    have digit := highDigitAt_eq (Q rows base 6) (scalarCarry (base+6)) 5
      (by rw [len6]; omega)
    change highDigitAt (Q rows base 6) (scalarCarry (base+6)) 5=
      ((Q rows base 6).getD 5 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6)%10 at digit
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
    6 (by decide) hw low6 high6
    (by simpa only [next6] using high7) previous

/-- The complete LowFifth history remains. E..H are actual cut6 witnesses;
I/J are separate phase9/10 cut5 witnesses. Physical width6 is internal. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base t : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J : Fin 2) : Prop where
  prior : Terminal5TenSixLowFifth.ActualProfile width rows base 8
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10
  width_six : 6≤width
  tval : t=(Q rows base 5).getD 5 0
  t_bound : t≤18
  entry : (Q rows base 5).take 6=[7,10,6,5,8,t]
  Ecut : E.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6
  Fcut : F.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6
  Gcut : G.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6
  Hcut : H.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 6
  Icut : I.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5
  Jcut : J.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 5
  link5 : l5.val=(t+E.val)/10
  link6 : l6.val=(u6 t E.val+F.val)/10
  link7 : l7.val=(v7 (u6 t E.val) F.val+G.val)/10
  link8 : l8.val=(w8 (v7 (u6 t E.val) F.val) G.val+H.val)/10
  link9 : l9.val=(y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val+I.val)/10
  link10 : l10.val=(z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val+J.val)/10
  image5 : (Q rows base 6).take 6=(step 5 ((Q rows base 5).take 6) E.val).take 6
  image6 : (Q rows base 7).take 6=(step 6 ((Q rows base 6).take 6) F.val).take 6
  image7 : (Q rows base 8).take 6=(step 7 ((Q rows base 7).take 6) G.val).take 6
  image8 : (Q rows base 9).take 5=(step 8 ((Q rows base 8).take 6) H.val).take 5
  image9 : (Q rows base 10).take 5=(step 9 ((Q rows base 9).take 5) I.val).take 5
  image10 : (Q rows base 11).take 5=(step 10 ((Q rows base 10).take 5) J.val).take 5
  q6 : (Q rows base 6).take 6=[15,0,13,10,17,u6 t E.val]
  q7 : (Q rows base 7).take 6=[10,6,4,5,9,v7 (u6 t E.val) F.val]
  q8 : (Q rows base 8).take 6=[1,13,8,10,18,w8 (v7 (u6 t E.val) F.val) G.val]
  q9 : (Q rows base 9).take 5=[5,12,9,10,y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val]
  q10 : (Q rows base 10).take 5=[11,5,0,2,z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val]
  q11 : (Q rows base 11).take 5=[1,7,5,2,r11 (z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val) J.val]
  selected : GoodPort t E.val F.val G.val H.val I.val J.val
  old_cuts : l5.val=1 ∧ l7.val=0 ∧ l8.val=1 ∧ l9.val=1 ∧ l10.val=1
  source_correlations : (t=10 → l6.val=0) ∧ (t=15 → l6.val=1)
  good11 : ∃ j : Fin 3, ∃ r : Fin 19, ∃ a11 b12 c13 d14 : Fin 2,
    Terminal5TenSixLowFifth.Good11Profile rows base j r a11 b12 c13 d14 ∧
    j.val=1 ∧ r.val=11 ∧ a11.val=1

theorem profile_eight_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 : Fin 2)
    (old : Terminal5TenSixLowFifth.ActualProfile width rows base 8
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10) :
    ∃ t : Nat, ∃ E F G H I J : Fin 2,
      ActualProfile width rows base t
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J := by
  have hw6 : 6≤width :=
    Terminal2ElevenFourThirteenLowSixth.profile_low_width_six width rows hc base hb 8
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 old
  have hw5 : 5≤width := by omega
  have l5one : l5.val=1 := by
    rcases old.source_port with h4 | h8 <;> omega
  have ports5 := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have len5 : (Q rows base 5).length=width := ports5.1
  let t := (Q rows base 5).getD 5 0
  have entry : (Q rows base 5).take 6=[7,10,6,5,8,t] := by
    calc
      _ = (Q rows base 5).take 5++[t] :=
        take_succ_getD _ 5 (by rw [len5]; omega)
      _ = [7,10,6,5,8,t] := by rw [old.entry]; rfl
  have tb : t≤18 := ports5.2.2.1 t
    (List.mem_of_mem_take (by rw [entry]; simp))
  obtain ⟨E,Ecut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 6 (by decide) hw6 6 (by decide)
  change E.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6 at Ecut
  change (Q rows base 6).take 6=(step 5 ((Q rows base 5).take 6) E.val).take 6 at out5
  have Eb : E.val≤1 := Nat.le_of_lt_succ E.isLt
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 5
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5=
    ((Q rows base 5).getD 5 0+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6)/10 at rec5
  rw [take_value _ _ 6 5 (by decide) entry,←Ecut,←old.acut] at rec5
  have link5 : l5.val=(t+E.val)/10 := rec5
  have gate5 : (t+E.val)/10=1 := link5.symm.trans l5one
  have ub : u6 t E.val≤18 := by unfold u6; omega
  have q6 : (Q rows base 6).take 6=[15,0,13,10,17,u6 t E.val] := by
    simpa only [entry,image5 t E.val gate5] using out5
  obtain ⟨F,Fcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 6 (by decide) hw6 6 (by decide)
  change F.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6 at Fcut
  change (Q rows base 7).take 6=(step 6 ((Q rows base 6).take 6) F.val).take 6 at out6
  have Fb : F.val≤1 := Nat.le_of_lt_succ F.isLt
  have q7 : (Q rows base 7).take 6=[10,6,4,5,9,v7 (u6 t E.val) F.val] := by
    simpa only [q6,image6 _ F.val ub Fb] using out6
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have rec6 := highCarryAt_eq (Q rows base 6) (scalarCarry (base+6)) 5
    (by rw [len6]; omega)
  change highCarryAt (Q rows base 6) (scalarCarry (base+6)) 5=
    ((Q rows base 6).getD 5 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 6)/10 at rec6
  rw [take_value _ _ 6 5 (by decide) q6,←Fcut,←old.bcut] at rec6
  have link6 : l6.val=(u6 t E.val+F.val)/10 := rec6
  obtain ⟨G,Gcut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 6 (by decide) hw6 6 (by decide)
  change G.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6 at Gcut
  change (Q rows base 8).take 6=(step 7 ((Q rows base 7).take 6) G.val).take 6 at out7
  have Gb : G.val≤1 := Nat.le_of_lt_succ G.isLt
  have len7 : (Q rows base 7).length=width :=
    (caps_head_data width rows hc (base+7) (by omega)).source_length
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 5
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 5=
    ((Q rows base 7).getD 5 0+highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6)/10 at rec7
  rw [take_value _ _ 6 5 (by decide) q7,←Gcut,←old.ccut] at rec7
  have link7 : l7.val=(v7 (u6 t E.val) F.val+G.val)/10 := rec7
  have gate7 : (v7 (u6 t E.val) F.val+G.val)/10=0 := link7.symm.trans old.selected_cuts.1
  have vb : v7 (u6 t E.val) F.val≤9 := by omega
  have wb : w8 (v7 (u6 t E.val) F.val) G.val≤18 := by unfold w8; omega
  have q8 : (Q rows base 8).take 6=[1,13,8,10,18,w8 (v7 (u6 t E.val) F.val) G.val] := by
    simpa only [q7,image7 _ G.val gate7] using out7
  obtain ⟨H,Hcut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 6 (by decide) hw6 5 (by decide)
  change H.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 6 at Hcut
  change (Q rows base 9).take 5=(step 8 ((Q rows base 8).take 6) H.val).take 5 at out8
  have Hb : H.val≤1 := Nat.le_of_lt_succ H.isLt
  have q9 : (Q rows base 9).take 5=[5,12,9,10,y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val] := by
    simpa only [q8,image8 _ H.val wb Hb] using out8
  have len8 : (Q rows base 8).length=width :=
    (caps_head_data width rows hc (base+8) (by omega)).source_length
  have rec8 := highCarryAt_eq (Q rows base 8) (scalarCarry (base+8)) 5
    (by rw [len8]; omega)
  change highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5=
    ((Q rows base 8).getD 5 0+highCarryAt (Q rows base 8) (scalarCarry (base+8)) 6)/10 at rec8
  rw [take_value _ _ 6 5 (by decide) q8,←Hcut,←old.dcut] at rec8
  have link8 : l8.val=(w8 (v7 (u6 t E.val) F.val) G.val+H.val)/10 := rec8
  obtain ⟨I,Icut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 5 (by decide) hw5 5 (by decide)
  change I.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5 at Icut
  change (Q rows base 10).take 5=(step 9 ((Q rows base 9).take 5) I.val).take 5 at out9
  have Ib : I.val≤1 := Nat.le_of_lt_succ I.isLt
  have len9 : (Q rows base 9).length=width :=
    (caps_head_data width rows hc (base+9) (by omega)).source_length
  have rec9 := highCarryAt_eq (Q rows base 9) (scalarCarry (base+9)) 4
    (by rw [len9]; omega)
  change highCarryAt (Q rows base 9) (scalarCarry (base+9)) 4=
    ((Q rows base 9).getD 4 0+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5)/10 at rec9
  rw [take_value _ _ 5 4 (by decide) q9,←Icut,←old.ecut] at rec9
  have link9 : l9.val=(y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val+I.val)/10 := rec9
  have gate9 : (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val+I.val)/10=1 :=
    link9.symm.trans old.selected_cuts.2.1
  have q10 : (Q rows base 10).take 5=[11,5,0,2,z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val] := by
    simpa only [q9,image9 _ I.val gate9] using out9
  have zb : z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val≤18 := by
    unfold z10
    omega
  obtain ⟨J,Jcut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 5 (by decide) hw5 5 (by decide)
  change J.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 5 at Jcut
  change (Q rows base 11).take 5=(step 10 ((Q rows base 10).take 5) J.val).take 5 at out10
  have Jb : J.val≤1 := Nat.le_of_lt_succ J.isLt
  have q11 : (Q rows base 11).take 5=[1,7,5,2,r11 (z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val) J.val] := by
    simpa only [q10,image10 _ J.val zb Jb] using out10
  have len10 : (Q rows base 10).length=width :=
    (caps_head_data width rows hc (base+10) (by omega)).source_length
  have rec10 := highCarryAt_eq (Q rows base 10) (scalarCarry (base+10)) 4
    (by rw [len10]; omega)
  change highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4=
    ((Q rows base 10).getD 4 0+highCarryAt (Q rows base 10) (scalarCarry (base+10)) 5)/10 at rec10
  rw [take_value _ _ 5 4 (by decide) q10,←Jcut,←old.fcut] at rec10
  have link10 : l10.val=(z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val+J.val)/10 := rec10
  obtain ⟨j,r,a11,b12,c13,d14,good,jone,goodPort⟩ := old.good11
  have actualValue : (Q rows base 11).getD 4 0=
      r11 (z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val) J.val :=
    take_value _ _ 5 4 (by decide) q11
  have join : r11 (z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val) J.val=r.val :=
    actualValue.symm.trans good.value.symm
  have terminal : r11 (z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val) J.val=11 ∨
      r11 (z10 (y9 (w8 (v7 (u6 t E.val) F.val) G.val) H.val) I.val) J.val=16 := by
    rcases goodPort with h11 | h16
    · exact Or.inl (join.trans h11.1)
    · exact Or.inr (join.trans h16.1)
  have allPorts := selected t E.val F.val G.val H.val I.val J.val
    tb Eb Fb Gb Hb Ib Jb gate5 gate7 gate9 terminal
  have picked : GoodPort t E.val F.val G.val H.val I.val J.val := by
    rcases allPorts with bad | goodSelected
    · rcases bad with ⟨_tt,_ee,ff,gg,_ii,_jj,uu,_vv,_ww,_yy,_zz⟩
      have bad6 : (Q rows base 6).take 6=[15,0,13,10,17,9] := by
        simpa only [uu] using q6
      exact False.elim (caps_phase6_seventeen_nine_excluded width rows hc base hb hw6
        bad6 (Fcut.symm.trans ff) (Gcut.symm.trans gg))
    · exact goodSelected
  obtain ⟨te,gzero,ione,vnine,weighteen,yeighteen,zeighteen,releven⟩ := picked
  have l8one : l8.val=1 := by rw [link8,weighteen]; omega
  have l10one : l10.val=1 := by rw [link10,zeighteen]; omega
  have correlations : (t=10 → l6.val=0) ∧ (t=15 → l6.val=1) := by
    constructor
    · intro t10
      have e1 : E.val=1 := by rcases te with h10 | h15 <;> omega
      have h := link6
      simp only [t10,e1,u6] at h
      omega
    · intro t15
      have e0 : E.val=0 := by rcases te with h10 | h15 <;> omega
      have h := link6
      simp only [t15,e0,u6] at h
      omega
  have rvalue : r.val=11 := join.symm.trans releven
  have a11one : a11.val=1 := by
    rcases goodPort with h11 | h16 <;> omega
  exact ⟨t,E,F,G,H,I,J,{
    prior := old
    width_six := hw6
    tval := rfl
    t_bound := tb
    entry := entry
    Ecut := Ecut
    Fcut := Fcut
    Gcut := Gcut
    Hcut := Hcut
    Icut := Icut
    Jcut := Jcut
    link5 := link5
    link6 := link6
    link7 := link7
    link8 := link8
    link9 := link9
    link10 := link10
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
    selected := ⟨te,gzero,ione,vnine,weighteen,yeighteen,zeighteen,releven⟩
    old_cuts := ⟨l5one,old.selected_cuts.1,l8one,old.selected_cuts.2.1,l10one⟩
    source_correlations := correlations
    good11 := ⟨j,r,a11,b12,c13,d14,good,jone,rvalue,a11one⟩
  }⟩

theorem caps_phase5_ten_six_eight_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,8])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ t : Nat, ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J : Fin 2,
      ActualProfile width rows base t
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J := by
  have entry4 : (Q rows base 5).take 4=[7,10,6,5] := by
    have cut : ((Q rows base 5).take 5).take 4=([7,10,6,5,8] : List Nat).take 4 :=
      congrArg (fun q : List Nat => q.take 4) entry
    simpa only [List.take_take] using cut
  obtain ⟨_w5,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,old0⟩ :=
    Terminal5TenSixLowFifth.caps_phase5_ten_six_low_fifth_profile
      width rows hc base hb 5 (Or.inl rfl) entry4 five
  have y8 : (Q rows base 5).getD 4 0=8 := take_value _ _ 5 4 (by decide) entry
  have old : Terminal5TenSixLowFifth.ActualProfile width rows base 8
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 := by
    simpa only [y8] using old0
  obtain ⟨t,E,F,G,H,I,J,p⟩ := profile_eight_sixth width rows hc base hb
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 old
  exact ⟨t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,p⟩

theorem caps_phase5_ten_six_eight_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,8])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    6≤width ∧
    SourcePort ((Q rows base 5).getD 5 0)
      (highCarryAt (Q rows base 5) (scalarCarry (base+5)) 6) ∧
    highCarryAt (Q rows base 7) (scalarCarry (base+7)) 6=0 ∧
    highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5=1 ∧
    highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5=1 ∧
    highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4=1 ∧
    (Q rows base 11).take 5=[1,7,5,2,11] ∧
    highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5=1 := by
  obtain ⟨t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,p⟩ :=
    caps_phase5_ten_six_eight_sixth_profile width rows hc base hb entry five
  obtain ⟨source,gzero,ione,_v,_w,_y,_z,releven⟩ := p.selected
  obtain ⟨j,r,a11,b12,c13,d14,good,_jone,_rvalue,a11one⟩ := p.good11
  refine ⟨p.width_six,?_,p.Gcut.symm.trans gzero,
    p.prior.dcut.symm.trans p.old_cuts.2.2.1,
    p.Icut.symm.trans ione,p.prior.fcut.symm.trans p.old_cuts.2.2.2.2,?_,
    good.acut.symm.trans a11one⟩
  · simpa only [p.tval,p.Ecut] using source
  · simpa only [releven] using p.q11

#print axioms caps_phase6_seventeen_nine_excluded
#print axioms profile_eight_sixth
#print axioms caps_phase5_ten_six_eight_sixth_profile
#print axioms caps_phase5_ten_six_eight_sixth_values
end W20ScalarT240.Terminal5TenSixEightSixth
