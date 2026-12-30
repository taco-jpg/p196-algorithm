import P196.W20ScalarT240.Terminal65ThirdActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal65ThirteenNine
open ExceptionalPrefix ColumnNormalization Terminal65Third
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
    (base+66)-1=base+65 ∧ (base+65+1)%240=base+66 ∧
    (base+66+1)%240=base+67 ∧ base+65<240 ∧ base+66<240 ∧
    clock ((base+66)-1)=0 ∧ advance ((base+66)-1)≠1 ∧
    clock (base+66)=1 ∧ advance (base+66)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

/-- This is a projection of the accepted65 classifier, with every inlet
remaining attached to its original row. -/
private theorem selected_nine (y z a b c v : Nat)
    (hs : Terminal65Third.Selection y z a b c v) (hy : y=13) (hz : z=9) :
    a=0 ∧ b=0 ∧ c=0 := by
  subst y
  subst z
  have h : a=0 ∧ b=0 ∧ c=0 ∧ v=10 := by
    simpa [Terminal65Third.Selection] using hs
  exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem low_source (l : Nat) (hl : l≤1) :
    (norm [5,13,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem low_middle (l : Nat) (hl : l≤1) :
    (norm [11,6,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

/-- The accepted actual65 history supplies the three zero cuts. Its actual
65→66→67 edges then meet the shifted low-dead endpoint at the same cut3. -/
theorem caps_phase65_thirteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,9]) : False := by
  have hw : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  obtain ⟨y,z,a,b,c,d,p⟩ := Terminal65Third.caps_phase65_third_profile
    width rows hc base hb
  have yy : y.val=13 := p.second65_eq.trans (take_value _ _ 3 1 (by decide) hentry)
  have zz : z.val=9 := p.third65_eq.trans (take_value _ _ 3 2 (by decide) hentry)
  obtain ⟨aa,bb,cc⟩ := selected_nine _ _ _ _ _ _ p.selection yy zz
  have z9 : z=(9 : Fin 19) := Fin.ext zz
  have a0 : a=(0 : Fin 2) := Fin.ext aa
  have q66 : (rows.getD (base+66) []).take 3=[11,6,9] := by
    have h := p.prefix66
    rw [yy,z9,a0] at h
    exact h.trans (by rfl)
  have cutA : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3=0 :=
    p.carry65_eq.symm.trans aa
  have cutB : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 3=0 :=
    p.carry66_eq.symm.trans bb
  have cutC : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 3=0 :=
    p.carry67_eq.symm.trans cc
  obtain ⟨prev,nextA,nextB,ltA,ltB,clockA,advanceA,clockB,advanceB⟩ := phases base hb
  have edgeA0 := actual_edge width rows hc (base+65) ltA
  have edgeB0 := actual_edge width rows hc (base+66) ltB
  have ports66 := edge_ports width (base+66) _ _ edgeB0
  have edgeA : edgeB width ((base+66)-1) (rows.getD (base+65) [])
      (rows.getD (base+66) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB' : edgeB width (base+66) (rows.getD (base+66) [])
      (rows.getD (base+67) [])=true := by
    simpa only [nextB] using edgeB0
  have loA : lowCarryAt (rows.getD (base+65) [])
      (leftLow ((base+66)-1) (cut ((base+66)-1))) 3=1 := by
    change (norm ((rows.getD (base+65) []).take 3)
      (leftLow ((base+66)-1) (cut ((base+66)-1)))).2=1
    rw [hentry]
    exact low_source _ (leftLow_le_one _ _)
  have hiA : highCarryAt (rows.getD (base+65) [])
      (scalarCarry ((base+66)-1)) 3=0 := by
    simpa only [prev] using cutA
  have loB : lowCarryAt (rows.getD (base+66) [])
      (leftLow (base+66) (cut (base+66))) 3=0 := by
    change (norm ((rows.getD (base+66) []).take 3)
      (leftLow (base+66) (cut (base+66)))).2=0
    rw [q66]
    exact low_middle _ (leftLow_le_one _ _)
  have value66 : (rows.getD (base+66) []).getD 2 0=9 :=
    take_value _ _ 3 2 (by decide) q66
  have digitB : highDigitAt (rows.getD (base+66) []) (scalarCarry (base+66)) 2=9 := by
    rw [highDigitAt_eq _ _ 2
      (by rw [ports66.1]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)]
    change ((rows.getD (base+66) []).getD 2 0+
      highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 3)%10=9
    rw [value66,cutB]
  have hiC : highCarryAt (rows.getD (base+67) [])
      (scalarCarry ((base+66+1)%240)) 3=0 := by
    simpa only [nextB] using cutC
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+66)
    (rows.getD (base+65) []) (rows.getD (base+66) []) (rows.getD (base+67) [])
    edgeA edgeB' clockA advanceA clockB advanceB 3 (by decide) hw
    loA hiA loB cutB hiC digitB

theorem caps_phase65_thirteen_third_ne_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hy : (rows.getD (base+65) []).getD 1 0=13) :
    (rows.getD (base+65) []).getD 2 0≠9 := by
  intro hz
  obtain ⟨y,z,a,b,c,d,p⟩ := Terminal65Third.caps_phase65_third_profile
    width rows hc base hb
  have yy := p.second65_eq.trans hy
  have zz := p.third65_eq.trans hz
  have entry : (rows.getD (base+65) []).take 3=[5,13,9] := by
    simpa only [yy,zz] using p.prefix65
  exact caps_phase65_thirteen_nine_excluded width rows hc base hb entry

#print axioms selected_nine
#print axioms caps_phase65_thirteen_nine_excluded
#print axioms caps_phase65_thirteen_third_ne_nine
end W20ScalarT240.Terminal65ThirteenNine
