import P196.W20ScalarT240.Terminal21EightTenTailActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds
import P196.W20ScalarT240.Terminal21NineSmallActual

namespace W20ScalarT240.Terminal21TenNine
open ExceptionalPrefix ColumnNormalization Terminal21EightTenTail
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+22)-1=base+21 ∧ (base+21+1)%240=base+22 ∧
    (base+22+1)%240=base+23 ∧ base+21<240 ∧ base+22<240 ∧
    clock ((base+22)-1)=0 ∧ advance ((base+22)-1)≠1 ∧
    clock (base+22)=1 ∧ advance (base+22)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem low_source (l : Nat) (hl : l≤1) :
    (norm [9,5,13,8,10,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem low_middle (l : Nat) (hl : l≤1) :
    (norm [18,11,6,18,0,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem quotient_zero_ne_nine (z a : Nat)
    (h : (z+a)/10=0) (hne : z≠9) : z≤8 := by omega

theorem caps_phase21_ten_sixth_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    («prefix» : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=9) : False := by
  obtain ⟨z,a,b,c,d,q,A,B,C,D,p,_next,selected⟩ :=
    caps_phase21_ten_tail_profile width rows hc base hb hw «prefix» cut21 cut23 cut24
  have zz : z.val=9 := p.zval.trans hz
  have lower : 6≤z.val := by rw [zz]; decide
  obtain ⟨aa,bb,cc,_dd,_qq⟩ :=
    nine_carry_zero z.val a.val b.val c.val d.val q.val (selected lower) zz
  have z9 : z=(9 : Fin 19) := Fin.ext zz
  have a0 : a=(0 : Fin 2) := Fin.ext aa
  have q21 : (rows.getD (base+21) []).take 6=[9,5,13,8,10,9] := by
    simpa only [zz] using p.q21
  have q22 : (rows.getD (base+22) []).take 6=[18,11,6,18,0,9] := by
    have h := p.q22
    rw [z9,a0] at h
    exact h.trans (by rfl)
  have cutA : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0 :=
    p.acut.symm.trans aa
  have cutB : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6=0 :=
    p.bcut.symm.trans bb
  have cutC : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0 :=
    p.ccut.symm.trans cc
  obtain ⟨prev,nextA,nextB,ltA,ltB,clockA,advanceA,clockB,advanceB⟩ := phases base hb
  have edgeA0 := actual_edge width rows hc (base+21) ltA
  have edgeB0 := actual_edge width rows hc (base+22) ltB
  have ports22 := edge_ports width (base+22) _ _ edgeB0
  have edgeA : edgeB width ((base+22)-1) (rows.getD (base+21) [])
      (rows.getD (base+22) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB' : edgeB width (base+22) (rows.getD (base+22) [])
      (rows.getD (base+23) [])=true := by
    simpa only [nextB] using edgeB0
  have loA : lowCarryAt (rows.getD (base+21) [])
      (leftLow ((base+22)-1) (cut ((base+22)-1))) 6=1 := by
    change (norm ((rows.getD (base+21) []).take 6)
      (leftLow ((base+22)-1) (cut ((base+22)-1)))).2=1
    rw [q21]
    exact low_source _ (leftLow_le_one _ _)
  have hiA : highCarryAt (rows.getD (base+21) [])
      (scalarCarry ((base+22)-1)) 6=0 := by
    simpa only [prev] using cutA
  have loB : lowCarryAt (rows.getD (base+22) [])
      (leftLow (base+22) (cut (base+22))) 6=0 := by
    change (norm ((rows.getD (base+22) []).take 6)
      (leftLow (base+22) (cut (base+22)))).2=0
    rw [q22]
    exact low_middle _ (leftLow_le_one _ _)
  have value22 : (rows.getD (base+22) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q22
  have digitB : highDigitAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5=9 := by
    rw [highDigitAt_eq _ _ 5
      (by rw [ports22.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)]
    change ((rows.getD (base+22) []).getD 5 0+
      highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6)%10=9
    rw [value22,cutB]
  have hiC : highCarryAt (rows.getD (base+23) [])
      (scalarCarry ((base+22+1)%240)) 6=0 := by
    simpa only [nextB] using cutC
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+22)
    (rows.getD (base+21) []) (rows.getD (base+22) []) (rows.getD (base+23) [])
    edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw
    loA hiA loB cutB hiC digitB

theorem caps_low11_high13_eleven_phase21_sixth_ne_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+21) []).getD 5 0≠9 := by
  obtain ⟨«prefix»,cut21,cut23,cut24⟩ :=
    Terminal21NineSmall.caps_low11_high13_eleven_phase21_ten
      width rows hc base hb k11 hentry h13one hv
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  exact fun hz => caps_phase21_ten_sixth_nine_excluded width rows hc base hb
    (Nat.le_trans (by decide : 6≤7) hw7) «prefix» cut21 cut23 cut24 hz

theorem caps_low11_high13_eleven_phase21_sixth_le_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+21) []).getD 5 0≤8 := by
  obtain ⟨_prefix,cut21,_cut23,_cut24⟩ :=
    Terminal21NineSmall.caps_low11_high13_eleven_phase21_ten
      width rows hc base hb k11 hentry h13one hv
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have lt21 := (phases base hb).2.2.2.1
  have ports21 := edge_ports width (base+21) _ _ (actual_edge width rows hc _ lt21)
  have recurrence := highCarryAt_eq (rows.getD (base+21) [])
    (scalarCarry (base+21)) 5
    (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
  exact quotient_zero_ne_nine _ _ (recurrence.symm.trans cut21)
    (caps_low11_high13_eleven_phase21_sixth_ne_nine width rows hc base hb k11 hentry h13one hv)

#print axioms caps_phase21_ten_sixth_nine_excluded
#print axioms caps_low11_high13_eleven_phase21_sixth_ne_nine
#print axioms caps_low11_high13_eleven_phase21_sixth_le_eight
end W20ScalarT240.Terminal21TenNine
