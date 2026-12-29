import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.Terminal29TripleFutureActual
import P196.W20ScalarT240.Terminal25TenElevenFourthActual

namespace W20ScalarT240.Terminal28NineDual
open ColumnNormalization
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
    (base+28)-1=base+27 ∧ (base+27+1)%240=base+28 ∧
    (base+28+1)%240=base+29 ∧ base+27<240 ∧ base+28<240 ∧
    clock ((base+28)-1)=0 ∧ advance ((base+28)-1)≠1 ∧
    clock (base+28)=1 ∧ advance (base+28)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem width_lt (width : Nat) (hw : 4≤width) : 3<width := by omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem low_exit_one (l : Nat) (hl : l≤1) :
    (norm [9,7,18,9] l).2=1 := by
  have cases_l : l=0 ∨ l=1 := by omega
  rcases cases_l with rfl | rfl <;> rfl

private theorem third_eight_inlet_zero
    (h r a c : Nat) (q30 q31 q32 q33 : List Nat)
    (p : Terminal29TripleFuture.RowsProfile h r a c q30 q31 q32 q33)
    (hr : r=8) : a=0 := by
  rcases p.2.2 with p | p | p | p
  all_goals rcases p.1 with p | p <;> omega

theorem caps_phase29_third_eight_cut3_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hr : (rows.getD (base+29) []).getD 2 0=8) :
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 3=0 := by
  obtain ⟨h,r,a,_b,c,_d,_u,_v,_ha,rr,aa,_ba,_ca,_da,_ua,_va,
    _q29,p,_q33⟩ := Terminal29TripleFuture.caps_phase29_triple_profile
      width rows hc base hb
  exact aa.symm.trans
    (third_eight_inlet_zero h.val r.val a.val c.val _ _ _ _ p (rr.trans hr))

theorem caps_phase28_97189_zero_cuts_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q28 : (rows.getD (base+28) []).take 4=[9,7,18,9])
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4=0)
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 3=0) :
    False := by
  obtain ⟨prev,next27,next28,lt27,lt28,clockA,advanceA,clockB,advanceB⟩ :=
    phases base hb
  have edgeA0 := actual_edge width rows hc (base+27) lt27
  have edgeA : edgeB width ((base+28)-1) (rows.getD (base+27) [])
      (rows.getD (base+28) [])=true := by
    simpa only [prev,next27] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+28) lt28
  have edgeB' : edgeB width (base+28) (rows.getD (base+28) [])
      (rows.getD (base+29) [])=true := by
    simpa only [next28] using edgeB0
  have lo : lowCarryAt (rows.getD (base+28) [])
      (leftLow (base+28) (cut (base+28))) 4=1 := by
    change (norm ((rows.getD (base+28) []).take 4)
      (leftLow (base+28) (cut (base+28)))).2=1
    rw [q28]
    exact low_exit_one _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+28) (rows.getD (base+28) [])
    (rows.getD (base+29) []) edgeB'
  have value28 : (rows.getD (base+28) []).getD 3 0=9 := by
    exact take_value _ _ 4 3 (by decide) q28
  have prevB : highDigitAt (rows.getD (base+28) [])
      (scalarCarry (base+28)) 3=9 := by
    rw [highDigitAt_eq _ _ 3 (by rw [ports.1]; exact width_lt width hw)]
    change ((rows.getD (base+28) []).getD 3 0+
      highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4)%10=9
    rw [value28,cut28]
  have nextCut : highCarryAt (rows.getD (base+29) [])
      (scalarCarry ((base+28+1)%240)) (4-1)=0 := by
    simpa only [next28] using cut29
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+28)
    (rows.getD (base+27) []) (rows.getD (base+28) []) (rows.getD (base+29) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    4 (by decide) hw lo cut28 nextCut prevB

theorem caps_phase28_97189_return_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q28 : (rows.getD (base+28) []).take 4=[9,7,18,9])
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4=0)
    (q29 : (rows.getD (base+29) []).take 3=[17,16,8]) : False := by
  have third29 : (rows.getD (base+29) []).getD 2 0=8 :=
    take_value _ _ 3 2 (by decide) q29
  have cut29 := caps_phase29_third_eight_cut3_zero width rows hc base hb third29
  exact caps_phase28_97189_zero_cuts_excluded width rows hc base hb hw q28 cut28 cut29

theorem caps_phase25_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q25 : (rows.getD (base+25) []).take 3=[8,12,11]) : False := by
  have p := Terminal25TenElevenFourth.caps_phase25_eleven_fourth_profile
    width rows hc base hb hw q25
  obtain ⟨_branches,_cut27,cut28,_cut29,_q27,q28,q29⟩ := p
  exact caps_phase28_97189_return_eight_excluded width rows hc base hb hw q28 cut28 q29

#print axioms caps_phase29_third_eight_cut3_zero
#print axioms caps_phase28_97189_zero_cuts_excluded
#print axioms caps_phase28_97189_return_eight_excluded
#print axioms caps_phase25_eleven_excluded
end W20ScalarT240.Terminal28NineDual
