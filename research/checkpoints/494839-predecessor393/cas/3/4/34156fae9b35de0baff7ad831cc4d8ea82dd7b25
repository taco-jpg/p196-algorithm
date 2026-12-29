import P196.W20ScalarT240.Terminal21ThirteenLowFourthReduced
import P196.W20ScalarT240.Terminal21ThirteenHighActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds

/-! Actual phase21 fourth9 reaches a nonadvancing low dead end at phase22. -/
namespace W20ScalarT240.Terminal21ThirteenNine
open ExceptionalPrefix ColumnNormalization Terminal21ThirteenLowFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by omega

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+22)-1=base+21 ∧ (base+21+1)%240=base+22 ∧
    (base+22+1)%240=base+23 ∧ base+21<240 ∧ base+22<240 ∧
    clock ((base+22)-1)=0 ∧ advance ((base+22)-1)≠1 ∧
    clock (base+22)=1 ∧ advance (base+22)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_source (l : Nat) (hl : l≤1) :
    (norm [9,5,13,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem low_middle (l : Nat) (hl : l≤1) :
    (norm [18,11,6,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem nine_profile (a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : ReducedProfile 9 a b c d q22 q23 q24 q25) :
    a=0 ∧ b=0 ∧ c=0 ∧ q22=[18,11,6,9] := by
  rcases p.2.2.2 with p | p | p
  · rcases p.1 with s | s
    · cases s.1
    · cases s.1
  · rcases p.1 with s | s
    · cases s.1
    · cases s.1
  · rcases p.1 with s | s | s
    · cases s.1
    · exact ⟨s.2.1,s.2.2.1,p.2.1,s.2.2.2⟩
    · cases s.1

theorem caps_phase21_95139_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q21 : (rows.getD (base+21) []).take 4=[9,5,13,9]) : False := by
  obtain ⟨prev,nextA,nextB,ltA,ltB,clockA,advanceA,clockB,advanceB⟩ := phases base hb
  have edgeA0 := actual_edge width rows hc (base+21) ltA
  have edgeB0 := actual_edge width rows hc (base+22) ltB
  have ports21 := edge_ports width (base+21) _ _ edgeA0
  have ports22 := edge_ports width (base+22) _ _ edgeB0
  have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have h : ((rows.getD (base+21) []).take 4).take 3=[9,5,13] :=
      congrArg (List.take 3) q21
    simpa only [List.take_take] using h
  have cut3 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    bit_zero _ (ports21.2.2.2.2.1 3)
      (fun h => Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
        width rows hc base hb hw triple h)
  have prior := caps_phase21_thirteen_low_fourth_profile width rows hc base hb hw triple cut3
  have values := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have selected := profile_reduce _ _ _ _ _ _ _ _ _ prior.1
    (by simpa only [take_getD _ 3 2 (by decide)] using values)
  have value21 : (rows.getD (base+21) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) q21
  rw [value21] at selected
  obtain ⟨cutA,cutB,cutC,q22⟩ := nine_profile _ _ _ _ _ _ _ _ selected
  have edgeA : edgeB width ((base+22)-1) (rows.getD (base+21) [])
      (rows.getD (base+22) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB' : edgeB width (base+22) (rows.getD (base+22) [])
      (rows.getD (base+23) [])=true := by
    simpa only [nextB] using edgeB0
  have loA : lowCarryAt (rows.getD (base+21) [])
      (leftLow ((base+22)-1) (cut ((base+22)-1))) 4=1 := by
    change (norm ((rows.getD (base+21) []).take 4)
      (leftLow ((base+22)-1) (cut ((base+22)-1)))).2=1
    rw [q21]
    exact low_source _ (leftLow_le_one _ _)
  have hiA : highCarryAt (rows.getD (base+21) [])
      (scalarCarry ((base+22)-1)) 4=0 := by
    simpa only [prev] using cutA
  have loB : lowCarryAt (rows.getD (base+22) [])
      (leftLow (base+22) (cut (base+22))) 4=0 := by
    change (norm ((rows.getD (base+22) []).take 4)
      (leftLow (base+22) (cut (base+22)))).2=0
    rw [q22]
    exact low_middle _ (leftLow_le_one _ _)
  have value22 : (rows.getD (base+22) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) q22
  have digitB : highDigitAt (rows.getD (base+22) []) (scalarCarry (base+22)) 3=9 := by
    rw [highDigitAt_eq _ _ 3
      (by rw [ports22.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+22) []).getD 3 0+
      highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)%10=9
    rw [value22,cutB]
  have hiC : highCarryAt (rows.getD (base+23) [])
      (scalarCarry ((base+22+1)%240)) 4=0 := by
    simpa only [nextB] using cutC
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+22)
    (rows.getD (base+21) []) (rows.getD (base+22) []) (rows.getD (base+23) [])
    edgeA edgeB' clockA advanceA clockB advanceB 4 (by decide) hw
    loA hiA loB cutB hiC digitB

#print axioms caps_phase21_95139_excluded
end W20ScalarT240.Terminal21ThirteenNine
