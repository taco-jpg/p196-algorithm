import P196.W20ScalarT240.Terminal0SixTenFiveAlgebra
import P196.W20ScalarT240.Terminal5TenFourExcludedActual
import P196.W20ScalarT240.Terminal76FifthThreeFiveSixActual

/-! The actual return-five arm has phase3 cut4 zero and excludes sixth17. -/
namespace W20ScalarT240.Terminal0SixTenFive
open ColumnNormalization ExceptionalPrefix ActualPrefixForward Terminal76Boundary
open PrefixNextBaseTransport Terminal76FifthThreeFiveSix Terminal76FifthThreeSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem phase3_lt (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+3<240 := by omega

private theorem drop_seventeen (y : Nat)
    (h : y=9 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18) (hn : y≠17) :
    y=9 ∨ y=15 ∨ y=16 ∨ y=18 := by omega

theorem caps_base_1736105_phase3_cut4_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD base []).take 5=[17,3,6,10,5])
    (h1 : highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 4=1) :
    highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 4=0 := by
  obtain ⟨d,d_actual,e3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have dEq : d.val=highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 4 := d_actual
  rcases bit_cases d.val db with dz | one
  · exact dEq.symm.trans dz
  · exfalso
    obtain ⟨a,_aa,e0⟩ := caps_forward_prefix width rows hc base hb
      0 (by decide) 5 (by decide) hw 4 (by decide)
    have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
    have q1 : (rows.getD (base+1) []).take 4=[11,9,7,6] := by
      change (rows.getD (base+1) []).take 4=
        (step 0 ((rows.getD base []).take 5) a.val).take 4 at e0
      rw [hentry,five_step0 a.val ab] at e0
      exact e0
    obtain ⟨b,b_actual,e1⟩ := caps_forward_prefix width rows hc base hb
      1 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
    have bEq : b.val=highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 4 := b_actual
    have bo : b.val=1 := bEq.trans h1
    have q2 : (rows.getD (base+2) []).take 4=[3,9,15,13] := by
      change (rows.getD (base+2) []).take 4=
        (step 1 ((rows.getD (base+1) []).take 4) b.val).take 4 at e1
      rw [q1,bo,five_step1_one] at e1
      exact e1
    obtain ⟨c,_ca,e2⟩ := caps_forward_prefix width rows hc base hb
      2 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
    have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
    have q3 : (rows.getD (base+3) []).take 4=[9,13,5,10] := by
      change (rows.getD (base+3) []).take 4=
        (step 2 ((rows.getD (base+2) []).take 4) c.val).take 4 at e2
      rw [q2,five_step2 c.val cb] at e2
      exact e2
    have q4 : (rows.getD (base+4) []).take 4=[0,7,12,1] := by
      change (rows.getD (base+4) []).take 4=
        (step 3 ((rows.getD (base+3) []).take 4) d.val).take 4 at e3
      rw [q3,one,five_step3_one] at e3
      exact e3
    obtain ⟨e,_ea,e4⟩ := caps_forward_prefix width rows hc base hb
      4 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 3 (by decide)
    have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
    have q5 : (rows.getD (base+5) []).take 3=[7,10,4] := by
      change (rows.getD (base+5) []).take 3=
        (step 4 ((rows.getD (base+4) []).take 4) e.val).take 3 at e4
      rw [q4,five_step4_one e.val eb] at e4
      exact e4
    exact Terminal5TenFourExcluded.caps_phase5_7104_excluded
      width rows hc base hb (Nat.le_trans (by decide : 3≤5) hw) q5

#print axioms caps_base_1736105_phase3_cut4_zero

theorem caps_base_173610517_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD base []).take 6=[17,3,6,10,5,17]) : False := by
  have prefix5 : (rows.getD base []).take 5=[17,3,6,10,5] := by
    have h := congrArg (fun q : List Nat => q.take 5) hentry
    simpa only [List.take_take] using h
  have inlet1 := caps_base_1736105_high_sixth_inlet
    width rows hc base hb hw 17 (by decide) hentry
  have zero := caps_base_1736105_phase3_cut4_zero width rows hc base hb
    (Nat.le_trans (by decide : 5≤6) hw) prefix5 inlet1
  obtain ⟨a,_aa,e0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 6 (by decide) hw 5 (by decide)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have q1 : (rows.getD (base+1) []).take 5=[11,9,7,6,13] := by
    change (rows.getD (base+1) []).take 5=
      (step 0 ((rows.getD base []).take 6) a.val).take 5 at e0
    rw [hentry,five_seventeen_step0 a.val ab] at e0
    exact e0
  obtain ⟨b,_ba,e1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw) 5 (by decide)
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q2 : (rows.getD (base+2) []).take 5=[3,9,15,13,6+b.val] := by
    change (rows.getD (base+2) []).take 5=
      (step 1 ((rows.getD (base+1) []).take 5) b.val).take 5 at e1
    rw [q1,five_seventeen_step1 b.val bb] at e1
    exact e1
  obtain ⟨c,_ca,e2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw) 5 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q3 : (rows.getD (base+3) []).take 5=[9,13,5,10,10+b.val] := by
    change (rows.getD (base+3) []).take 5=
      (step 2 ((rows.getD (base+2) []).take 5) c.val).take 5 at e2
    rw [q2,five_seventeen_step2 b.val c.val bb cb] at e2
    exact e2
  obtain ⟨d,d_actual,_e3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw) 5 (by decide)
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have dEq : d.val=highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 5 := d_actual
  have value : (rows.getD (base+3) []).getD 4 0=10+b.val := by
    have h : ((rows.getD (base+3) []).take 5).getD 4 0=10+b.val :=
      congrArg (fun q : List Nat => q.getD 4 0) q3
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len := (caps_head_data width rows hc (base+3) (phase3_lt base hb)).source_length
  have ilt : 4<(rows.getD (base+3) []).length := by
    rw [len]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw
  have cut := highCarryAt_eq (rows.getD (base+3) []) (scalarCarry (base+3)) 4 ilt
  change highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 4=
    ((rows.getD (base+3) []).getD 4 0+
      highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 5)/10 at cut
  rw [value,←dEq] at cut
  have one := cut.trans (tail_ten_cut_one b.val d.val bb db)
  exact (by decide : (0:Nat)≠1) (zero.symm.trans one)

#print axioms caps_base_173610517_excluded

theorem caps_phase76_12043_next_five_tighter
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hfive : (rows.getD ((base+80)%240) []).getD 4 0=5) :
    ((rows.getD ((base+80)%240) []).getD 5 0=9 ∨
     (rows.getD ((base+80)%240) []).getD 5 0=15 ∨
     (rows.getD ((base+80)%240) []).getD 5 0=16 ∨
     (rows.getD ((base+80)%240) []).getD 5 0=18) ∧
    highCarryAt (rows.getD (nextBase base+3) [])
      (scalarCarry (nextBase base+3)) 4=0 := by
  obtain ⟨_w9,_zc,oldcover,_c76,_c77,_c79,h1⟩ :=
    caps_phase76_12043_next_five_refined width rows hc base hb hw w z hentry hfive
  obtain ⟨a,b,c,e,t,r,u,s,v,k,x,y,_ea,_eb,_ec,_ee,_cutA,_cutB,_cutC,_cutE,
    _hp,_q77,_q78,_q79,qnext⟩ :=
    caps_phase76_12043_seventh_profile width rows hc base hb hw w z hentry
  have valueX : (rows.getD ((base+80)%240) []).getD 4 0=x := by
    have h : ((rows.getD ((base+80)%240) []).take 6).getD 4 0=x :=
      congrArg (fun q : List Nat => q.getD 4 0) qnext
    rw [take_getD _ 6 4 (by decide)] at h
    exact h
  have valueY : (rows.getD ((base+80)%240) []).getD 5 0=y := by
    have h : ((rows.getD ((base+80)%240) []).take 6).getD 5 0=y :=
      congrArg (fun q : List Nat => q.getD 5 0) qnext
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have x5 : x=5 := valueX.symm.trans hfive
  have qnb6 : (rows.getD (nextBase base) []).take 6=[17,3,6,10,5,y] := by
    simpa only [x5] using qnext
  have qnb5 : (rows.getD (nextBase base) []).take 5=[17,3,6,10,5] := by
    have h := congrArg (fun q : List Nat => q.take 5) qnb6
    simpa only [List.take_take] using h
  have cut3 := caps_base_1736105_phase3_cut4_zero width rows hc
    (nextBase base) (nextBase_allowed base hb)
    (Nat.le_trans (by decide : 5≤7) hw) qnb5 h1
  have yn : y≠17 := by
    intro he
    have bad : (rows.getD (nextBase base) []).take 6=[17,3,6,10,5,17] := by
      simpa only [he] using qnb6
    exact caps_base_173610517_excluded width rows hc
      (nextBase base) (nextBase_allowed base hb)
      (Nat.le_trans (by decide : 6≤7) hw) bad
  have cover : y=9 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 := by
    simpa only [valueY] using oldcover
  rw [valueY]
  exact ⟨drop_seventeen y cover yn,cut3⟩

#print axioms caps_phase76_12043_next_five_tighter
end W20ScalarT240.Terminal0SixTenFive
